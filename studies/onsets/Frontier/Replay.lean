module

public import Frontier.Entrance
public import Frontier.Classification
public import TurmiteInterop.SegmentedReplay

@[expose] public section


/-! Discharge an Atlas entrance with verified segments from blank. -/
namespace AtlasFrontier
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Replay
set_option autoImplicit false

namespace Window

def frame (r : Window) (bits : Nat) : Frame :=
  ⟨r.box.west,r.box.south,r.box.width,r.box.height,bits⟩

/-- Query only the cells needed for the entrance, on the exact final board. -/
def matchesPanel (r : Window) (bits : Nat) (b : Zone) (a : Packed) (last : Snapshot) : Bool :=
  decide (last.cell = a.cell) && decide (last.heading = PowerTransfer.side a.face) &&
    (r.targets b).all fun z => decide ((r.frame bits).read last.board z = (b.expand a).symbols z)

private theorem side_inj {x y : TurmiteLean.Side}
    (e : PowerTransfer.side x = PowerTransfer.side y) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

private theorem orbit_eq (b : Zone) (i : Nat) :
    walk (ant b) blank i = PowerTransfer.state (TurmiteLean.Highways.orbit b.word i) := by
  rw [← TurmiteLean.Highways.Memory.walk_blank]
  exact PowerTransfer.walk_eq b.word TurmiteLean.Highways.blank i

variable {r : Window} {bits T : Nat} {b : Zone} {a : Packed} {last : Snapshot}

/-- The same execution establishes the bound on *all* earlier writes and
the final state. A detached final snapshot would not supply either proof. -/
theorem replay_report
    (chain : (r.frame bits).Segment (ant b) initial last T)
    (ok : r.matchesPanel bits b a last = true) :
    r.bounded b T ∧ r.compare b a T := by
  obtain ⟨endpt,bounds⟩ := chain.from_blank
  rw [orbit_eq] at endpt
  simp only [matchesPanel,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨?_,(congrArg State.cell endpt).trans ok.1.1,
    side_inj ((congrArg State.heading endpt).trans ok.1.2),?_⟩
  · intro i hi
    have h := bounds i hi
    rw [pos,orbit_eq] at h
    exact h
  · intro z mem
    exact (congrArg (fun s : State => s.symbols z) endpt).trans (ok.2 z mem)

theorem replay_entry
    (chain : (r.frame bits).Segment (ant b) initial last T)
    (cutoff : r.finished b = true)
    (ok : r.matchesPanel bits b a last = true) :
    b.Entry a (TurmiteLean.Highways.orbit b.word T) := by
  obtain ⟨bounds,report⟩ := replay_report chain ok
  exact (entry_iff cutoff bounds).mpr report

end Window

/-- End-to-end classification with no measured hypothesis. -/
theorem Evidence.of_replay {r : Window} {bits T p m : Nat} {b : Zone} {a z : Packed}
    {last : Snapshot} {flex : Bool} (e : Evidence b a z p m flex)
    (chain : (r.frame bits).Segment (ant b) initial last T)
    (cutoff : r.finished b = true)
    (ok : r.matchesPanel bits b a last = true) :
    Classified b TurmiteInterop.blank T p m flex :=
  e.blank (Window.replay_entry chain cutoff ok)

end AtlasFrontier
