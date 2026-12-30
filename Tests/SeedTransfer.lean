module

public import TurmiteInterop.SeedTransfer

/-! Two laps of a unit square use just the first two phases. On the
ninth move, the rules first disagree and the source phase wraps. -/
@[expose] public section
namespace TurmiteInterop.Tests.SeedTransfer
set_option autoImplicit false
open TurmiteInterop.SeedTransfer

def source : Word := ⟨[.left,.left,.right],by decide⟩
def target : Word := ⟨[.left,.left,.left],by decide⟩
def frame : Replay.Frame := ⟨-1,-1,2,2,2⟩
def sites : List Cell := [(-1,-1),(0,-1),(-1,0),(0,0)]
def eight : Replay.Snapshot := ⟨(0,0),.north,0xaa⟩
def nine : Replay.Snapshot := ⟨(1,0),.east,0x2a⟩

theorem original : frame.Segment source Replay.initial eight 8 :=
  frame.certify (by decide +kernel)

theorem reused : frame.Segment target Replay.initial eight 8 :=
  certify (k := 2) (sites := sites) original (by decide +kernel)

theorem full_prefix (t : Nat) (le : t ≤ 8) : walk target blank t = walk source blank t :=
  sound (k := 2) (sites := sites) original (by decide +kernel) le

/-- The same sum can be forged by counting one site twice and omitting
another. Reject this list, as well as a plain omission. -/
theorem reject_sites :
    let repeated := [(-1,-1),(-1,-1),(-1,0),(0,0)]
    total (frame.decode eight) repeated = 8 ∧
    check frame source target eight 8 2 repeated = false ∧
    check frame source target eight 8 2 sites.tail = false :=
  by decide +kernel

theorem reject_words :
    let changed : Word := ⟨[.left,.right,.left],by decide⟩
    let shorter : Word := ⟨[.left,.left],by decide⟩
    check frame source changed eight 8 2 sites = false ∧
    check frame source shorter eight 8 2 sites = false ∧
    check frame source target eight 8 1 sites = false ∧
    check frame source target eight 8 3 sites = false :=
  by decide +kernel

/-- The source still fits the frame at all nine departures. A wrap
loses three units in the total, and the ninth landings now differ. -/
theorem reject_wrap :
    frame.check source Replay.initial 9 nine = true ∧
    total (frame.decode nine) sites = 6 ∧
    check frame source target nine 9 2 sites = false ∧
    check frame source source nine 9 3 sites = false ∧
    pos source blank 9 = (1,0) ∧ pos target blank 9 = (-1,0) :=
  by decide +kernel

theorem zero : frame.Segment target Replay.initial Replay.initial 0 :=
  certify (w := source) (k := 0) (sites := [])
    (frame.certify (by decide +kernel)) (by decide +kernel)

end TurmiteInterop.Tests.SeedTransfer
