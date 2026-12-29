"""Attach the three repacking proofs and support counts to the complete Mega4 blank walk."""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from benchmark_repack import CLOCK, HERE, WORD, modules, replay, run, setup, toolchain
from audit import ALLOWED


NEGATIVE = '''import Repack
open AtlasFrontier TurmiteInterop TurmiteInterop.SparseReplay
namespace Negative
def frame : Replay.Frame := ⟨0,0,1,32,4⟩
def changed : Snapshot := {initial with board := initial.board.write 1 1}
theorem late :
    Repack.equalRows frame initial frame changed 0 16 = true ∧
    Repack.equalRows frame initial frame changed 16 16 = false ∧
    Octa.Repack.check frame initial frame changed = false := by decide +kernel
theorem shifted :
    Repack.equalRows frame initial frame {initial with cell := (0,1)} 0 32 = true ∧
    Octa.Repack.check frame initial frame {initial with cell := (0,1)} = false ∧
    Octa.Repack.check frame initial frame {initial with heading := .south} = false ∧
    Octa.Repack.check frame initial {frame with south := 1} initial = false := by decide +kernel
theorem first : Repack.countRows frame changed 0 16 = 0 := by decide +kernel
theorem overlap : Repack.countRows frame changed 15 16 = 1 := by decide +kernel
theorem last : Repack.countRows frame changed 16 16 = 1 := by decide +kernel
attribute [local irreducible] Repack.countRows
theorem changed_support : Repack.countRows frame changed 0 32 = 1 := by
  fail_if_success exact Repack.joinCount first overlap
  exact Repack.joinCount first last
end Negative
'''


def bridge():
    """The timed modules import no prior endpoint proofs. Link only after replay."""
    return f'''import Transfer
import Population
import Mega4
open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier
open AtlasFrontier.Mega4.{WORD}
open TurmiteLean.Highways.Frontier.{WORD} (band)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem benchmark_inputs :
    Control.src = grid ∧ Control.before = at{CLOCK} ∧
    Control.dst = tight ∧ Control.after = reduced :=
  ⟨rfl,by decide +kernel,rfl,by decide +kernel⟩

theorem benchmark_endpoint :
    walk (ant band) blank {CLOCK} = decode Control.dst Control.after := by
  rw [← Control.same,benchmark_inputs.1,benchmark_inputs.2.1]
  exact endpoint

theorem benchmark_population :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 29966 ∧
      ∀ z, z ∈ cells ↔ (walk (ant band) blank {CLOCK}).symbols z ≠ 0 := by
  rw [benchmark_endpoint]
  refine ⟨SnapshotCells.enumerate Control.dst Control.after,
    SnapshotCells.distinct _ _,?_,SnapshotCells.mem _ _⟩
  rw [SnapshotCells.length,List.range_eq_range']
  exact Control.count

#print axioms benchmark_inputs
#print axioms benchmark_endpoint
#print axioms benchmark_population
'''


def attach(folder,env,root,*,proof=None):
    proc = subprocess.run([root/'bin/lean','--stdin'],cwd=folder,env=env,
                          input=bridge() if proof is None else proof,
                          text=True,stdout=subprocess.PIPE)
    print(proc.stdout.strip(),flush=True)
    proc.check_returncode()
    for name in ('benchmark_inputs','benchmark_endpoint','benchmark_population'):
        m = re.search(r"^'"+name+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$",
                      proc.stdout,re.MULTILINE)
        if not m or not {x.strip() for x in (m[1] or '').split(',') if x}<=ALLOWED:
            raise ValueError('Unexpected proof dependencies for '+name)


def verify():
    root,search = toolchain()
    run(HERE,'lake','build','Repack','Mega4')
    run(HERE,'lake','env','lean','--stdin',input=NEGATIVE)
    inputs,counts = replay()
    for method in 'ABC':
        with TemporaryDirectory(prefix='verify-repack-') as tmp:
            folder = Path(tmp)
            env = setup(folder,inputs,root,search)
            for name,source in modules(counts,method).items():
                (folder/(name+'.lean')).write_text(source)
                subprocess.run([root/'bin/lean','-o',name+'.olean',name+'.lean'],
                               cwd=folder,env=env,check=True)
                subprocess.run([root/'bin/leanchecker','--verbose',name],
                               cwd=folder,env=env,check=True)
            attach(folder,env,root)
    print('All three variants prove the repacked endpoint and its exact support count.')


if __name__=='__main__':
    verify()
