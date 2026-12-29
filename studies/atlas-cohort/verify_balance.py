"""Verify the exact frame theorems. Add --layouts to rebuild the measured proof layouts."""
import argparse
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from benchmark_balance import SMALL, LARGE, HERE, WORD, modules, replay
from benchmark_repack import run, setup, toolchain
from verify_repack import attach, bridge
from audit import check_axioms


EXAMPLES = '''open TurmiteInterop TurmiteInterop.SparseReplay
open AtlasFrontier AtlasFrontier.Balance

-- A partial eastern tile, a short last strip and a head outside the frame.
def sample : State := ⟨(14,7), .east, fun z => if z = (13,7) then 15 else 0⟩
def frame : Replay.Frame := ⟨-3,5,17,3,4⟩
example : (SparseReplay.decode frame (Balance.encode frame sample)).symbols (13,7) = 15 := by decide +kernel
example : SparseReplay.decode frame (Balance.encode frame sample) = sample := by
  apply Balance.decode_encode
  constructor
  · intro z hz
    have eq : z = (13,7) := by
      by_cases h : z = (13,7)
      · exact h
      · exact False.elim (hz (by simp [sample,h]))
    rw [eq]
    decide
  · intro z
    simp only [sample,frame]
    split <;> decide
example : ¬ ∃ a, sample = SparseReplay.decode {frame with bits := 3} a := by
  rw [encodable_iff]
  intro h
  have bad := h.2 (13,7)
  revert bad
  decide
example : ¬ ∃ a, sample = SparseReplay.decode {frame with width := 16} a := by
  rw [encodable_iff]
  intro h
  have bad := h.1 (13,7) (by decide)
  revert bad
  decide
example : ∃ a, blank = SparseReplay.decode ⟨0,0,0,0,0⟩ a := ⟨initial, (start _).symm⟩
example : ¬ ∃ a, Mega8.finish = SparseReplay.decode {Eight.box with south := -109} a := by
  rw [Eight.possible]
  decide
example : ¬ ∃ a, Mega4.finish = SparseReplay.decode {Four.box with bits := 3} a := by
  rw [Four.possible]
  decide
'''


def audit(fresh=False):
    for path in [HERE/'Balance.lean',HERE/'Balance'/'Encode.lean']:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     path.read_text()):
            raise ValueError('Unexpected dependency in '+str(path))
    names = 'pruned decode_encode fits_decode encodable_iff bit_width'.split()
    for prefix in ('Four','Eight'):
        names.extend(prefix+'.'+key for key in ('witness','possible','minimum'))
    run(HERE,'lake','build','Balance')
    check_axioms(HERE,['Balance'],['AtlasFrontier.Balance.'+n for n in names],EXAMPLES)
    run(HERE,'lake','env','leanchecker','--verbose',
        *(['--fresh','Balance'] if fresh else ['Balance','Balance.Encode']))
    print('Checked',len(names),'theorems and seven examples.')


def proof(clock):
    if clock==SMALL:
        return bridge()
    if clock!=LARGE:
        raise ValueError('Unexpected control')
    return f'''import Transfer
import Population
import Balance
open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier
open AtlasFrontier.Mega8.{WORD}
open TurmiteLean.Highways.Frontier.{WORD} (band)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem benchmark_inputs :
    Control.src = grid ∧ Control.before = at8388608 ∧ Control.dst = Balance.Eight.box :=
  ⟨rfl,by decide +kernel,rfl⟩

theorem benchmark_endpoint :
    walk (ant band) blank 8388608 = decode Control.dst Control.after := by
  rw [← Control.same,benchmark_inputs.1,benchmark_inputs.2.1]
  exact endpoint

theorem benchmark_population :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 46183 ∧
      ∀ z, z ∈ cells ↔ (walk (ant band) blank 8388608).symbols z ≠ 0 := by
  rw [benchmark_endpoint]
  refine ⟨SnapshotCells.enumerate Control.dst Control.after,
    SnapshotCells.distinct _ _,?_,SnapshotCells.mem _ _⟩
  rw [SnapshotCells.length,List.range_eq_range']
  exact Control.count

#print axioms benchmark_inputs
#print axioms benchmark_endpoint
#print axioms benchmark_population
'''


TERMS = '''import Lean
import Transfer
import Population
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for m in [`Transfer,`Population] do
    let some i := env.getModuleIdx? m | throwError "missing module"
    let cs := env.header.moduleData[i.toNat]!.constants
    if cs.isEmpty then throwError "missing declarations"
    for c in cs do
      let .thmInfo d := c | throwError "unexpected constant {c.name}"
      IO.println ("theorem " ++ d.name.toString)
      IO.println (repr (d.levelParams,d.type,d.value))
'''


def compiled_terms(folder,env,root,clock):
    """Inspect the segmented proofs outside timing, including generated auxiliaries."""
    proc = subprocess.run([root/'bin/lean','--stdin'],input=TERMS,text=True,
                          cwd=folder,env=env,stdout=subprocess.PIPE,check=True)
    before,*blocks = re.split(r'^theorem ',proc.stdout,flags=re.MULTILINE)
    if before or len(blocks)!={SMALL:58,LARGE:68}[clock]:
        raise ValueError('Unexpected segmented declarations')
    # Module serialization order need not be the same in different processes.
    return sorted(blocks)


def check_layouts(clock,methods):
    root,search = toolchain()
    inputs,counts = replay(clock)
    strips = {}
    for method in methods:
        with TemporaryDirectory(prefix='verify-balance-') as tmp:
            folder = Path(tmp)
            env = setup(folder,inputs,root,search)
            for name,source in modules(clock,counts,method).items():
                (folder/(name+'.lean')).write_text(source)
                subprocess.run([root/'bin/lean','-o',name+'.olean',name+'.lean'],
                               cwd=folder,env=env,check=True)
                subprocess.run([root/'bin/leanchecker','--verbose',name],
                               cwd=folder,env=env,check=True)
            attach(folder,env,root,proof=proof(clock))
            if method in 'BC':
                strips[method] = compiled_terms(folder,env,root,clock)
            print('Checked',clock,method,flush=True)
    if len(strips)==2:
        if strips['B']!=strips['C']:
            raise ValueError('Compiled row proofs differ')
        print('Matching B/C theorem expressions:',len(strips['B']),flush=True)


if __name__=='__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--fresh',action='store_true',help='replay the complete Balance import closure')
    cli.add_argument('--clock',type=int,choices=(SMALL,LARGE),help='limit layout checks to one clock')
    cli.add_argument('--layouts',choices=('A','B','C','all'),
                     help='also build and kernel-replay these benchmark layouts')
    args = cli.parse_args()
    if args.clock and not args.layouts:
        cli.error('--clock requires --layouts')
    audit(args.fresh)
    if args.layouts:
        for clock in ([args.clock] if args.clock else (SMALL,LARGE)):
            check_layouts(clock,'ABC' if args.layouts=='all' else args.layouts)
