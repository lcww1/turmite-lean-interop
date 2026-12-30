module

public import Pair259.Case78
public import Pair259.Case82
public import Pair259.Grow

@[expose] public section


/-! The same physical rectangle works simultaneously on two distinct blank
walks, at their own periods. The shared window contains
different phase data. -/
namespace AtlasFrontier.Pair
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open AtlasFrontier.Verified
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

abbrev short := LLLLLLRRRRR.band.word
abbrev long := LLLLLLRLRLR.band.word

def tight : Panel := ⟨2,-1,4,7⟩

def Both (T : Nat) (W : Panel) : Prop :=
  Rectangle short T 78 (1,1) W ∧ Rectangle long T 82 (1,1) W

/-- Both occupy the same 4 by 7 departure box with its southwest corner
at (2,-1), each on its own trajectory. -/
theorem common : Both 259 tight := ⟨LLLLLLRRRRR.At259.certificate,LLLLLLRLRLR.At259.certificate⟩

private theorem east {x : Side} (eq : PowerTransfer.side x = .east) : x = .east := by
  cases x <;> first | rfl | contradiction

private theorem phase {b : Zone} {g : TurmiteInterop.Replay.Frame}
    {s : TurmiteInterop.Replay.Snapshot} {n : Nat}
    (seg : g.Segment (ant b) TurmiteInterop.Replay.initial s 259)
    (read : g.read s.board s.cell = n) (right : (b.word.turns[n]?).getD .left = .right) :
    (orbit b.word 259).read = n ∧ relativeTurn b.word 259 = .right := by
  obtain ⟨a,_,c⟩ := Comparison.state_at seg
  have value : (orbit b.word 259).read = n := by
    unfold State.read
    rw [a,c]
    exact read
  exact ⟨value,by unfold relativeTurn; rw [value]; exact right⟩

theorem same_pose :
    (orbit short 259).cell = (2,3) ∧ (orbit long 259).cell = (2,3) ∧
    (orbit short 259).heading = .east ∧ (orbit long 259).heading = .east ∧
    (orbit short 259).read = 9 ∧ (orbit long 259).read = 8 ∧
    relativeTurn short 259 = .right ∧ relativeTurn long 259 = .right := by
  have a := Comparison.state_at LLLLLLRRRRR.seg259
  have b := Comparison.state_at LLLLLLRLRLR.seg259
  have x := phase (n := 9) LLLLLLRRRRR.seg259 (by decide +kernel) (by decide +kernel)
  have y := phase (n := 8) LLLLLLRLRLR.seg259 (by decide +kernel) (by decide +kernel)
  exact ⟨a.1,b.1,east a.2.1,east b.2.1,x.1,y.1,x.2,y.2⟩

theorem clear_short : Rectangle.ClearNE short 259 tight :=
  Rectangle.clearNE_of_snapshot (r := LLLLLLRRRRR.window) (bits := 4)
    LLLLLLRRRRR.seg259 (by decide +kernel)

theorem clear_long : Rectangle.ClearNE long 259 tight :=
  Rectangle.clearNE_of_snapshot (r := LLLLLLRLRLR.window) (bits := 4)
    LLLLLLRLRLR.seg259 (by decide +kernel)

/-- One common panel at fixed coordinates works for the entire interval,
including the last start. The faster trajectory controls the horizon. -/
theorem shared_interval (n t : Nat) (lo : 259 ≤ t) (hi : t ≤ 259 + 78*n) :
    Both t (Rectangle.grow tight n) :=
  ⟨common.1.through clear_short n t lo hi,common.2.through clear_long n t lo (by omega)⟩

/-- At offset 55 the faster walk reaches (5,5). -/
theorem northeast : (orbit short 314).cell = (5,5) := by
  have ok : LLLLLLRRRRR.At259.band.replay 78 LLLLLLRRRRR.At259.first =
      some LLLLLLRRRRR.At259.last := by decide +kernel
  have h : (departures LLLLLLRRRRR.At259.band 78 LLLLLLRRRRR.At259.first)[55]? =
      some (5,5) := by decide +kernel
  rw [departures_eq LLLLLLRRRRR.At259.entry ok, List.getElem?_map, List.getElem?_eq_getElem
    (by simp), List.getElem_range, Option.map_some, Option.some.injEq, run_orbit] at h
  exact h

theorem shifted_northeast (n : Nat) :
    (orbit short (259+78*n+55)).cell = (5+(n:Int),5+(n:Int)) := by
  rw [Nat.add_assoc,(common.1.propagate_all n 55 (by decide)).cell]
  change shift (1,1) n (orbit short 314).cell = _
  rw [northeast]
  simp [shift]

end AtlasFrontier.Pair
