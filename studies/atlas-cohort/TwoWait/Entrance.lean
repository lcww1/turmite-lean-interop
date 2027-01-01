import TwoWait.Data
import GapTypes.Table
import GapTypes.Region
import GapTypes.Starts

/-! Interrupted successes, conditional only on the entrance pose and field
on a forward sweep. No claim of blank replay up to the proposed entrance. -/
namespace AtlasFrontier.LastFailure.TwoWait
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def path := ((Local.record band 260 start).getD ([],start)).1

theorem recorded : Local.record band 260 start = some (path,finish) := by decide +kernel

theorem exact_mask (z : Cell) : band.flag z ↔ broad.Inside z := by
  have ok : (band.frame.cells.all fun x => decide (band.flag x ↔ broad.Inside x)) = true :=
    by decide +kernel
  by_cases h : band.frame.Inside z
  · exact of_decide_eq_true (List.all_eq_true.mp ok z (band.frame.covers h))
  refine iff_of_false (fun f => h f.1) ?_
  simp only [band,broad,Panel.Inside] at *
  omega

def Arrival (T : Nat) := band.Entry start (orbit band.word T)

theorem arrival_iff (T : Nat) :
    Arrival T ↔ Matches (Sweep broad band.drift) band.drift 0 (orbit band.word T) (band.expand start) := by
  have eq : band.Scope = Sweep broad band.drift := by
    funext z
    simp only [Zone.Scope,Sweep,exact_mask]
  rw [Arrival,Zone.Entry,eq]

theorem safe :
    (path.all fun z => decide (broad.Inside z ∧ height sites (single z) band.drift = 0)) = true := by
  decide +kernel

variable {T : Nat} (hit : Arrival T)
include hit

theorem evidence : Path band.word T 260 path ∧
    Inventory band.word T 260 band.drift broad sites ∧
    Translation.Events band.word band.drift 260 T := by
  obtain ⟨walk,stop⟩ := Local.walk hit recorded
  have inv : Inventory band.word T 260 band.drift broad sites := by
    have eq : Local.changes band start finish broad band.frame = sites := by decide +kernel
    rw [← eq]
    apply Local.conflicts hit stop (by decide) (fun z => (exact_mask z).mpr)
    rintro z ⟨x,k,h,rfl⟩ inside
    simp only [Panel.Inside,band,broad,shift] at *
    omega
  refine ⟨walk,inv,events (by decide) (by decide) walk inv ?_ safe⟩
  change band.Entry start _ at hit
  exact ⟨by rw [stop.cell,hit.cell,shift_zero,shift_zero];rfl,stop.heading.trans hit.heading.symm⟩

theorem spectrum : Spectrum band.word T 260 band.drift := by
  obtain ⟨walk,inv,tr⟩ := evidence hit
  exact spectrum_of_entry hit inv (by decide) (by decide +kernel) tr
    (by decide) (by decide) walk (by decide +kernel)

theorem base_schedule : Correct band.word T 260 band.drift rows := by
  obtain ⟨walk,inv,tr⟩ := evidence hit
  apply Correct.regroup (before := compile band.drift sites plan)
  · exact sound tr (by decide) (by decide) inv walk plan (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem any_lag (S : Nat) : Possible band.word S ↔ T+1270 ≤ S := by
  rw [(spectrum hit).query (base_schedule hit)]
  simp [accepts,rows]
  omega

omit hit in
theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

def axis : Diagonal := ⟨true,false,2,-266,438,-690,true,0,0⟩

/-- A local entrance and an exterior described by 46 extremal marks.
No successful test or period is assumed. -/
structure ArrivalWithMarks (T : Nat) : Prop where
  entered : Arrival T
  exterior : axis.Exterior band.word T broad marks

omit hit in
theorem solver (c : ArrivalWithMarks T) :
    axis.Solver band.word T 1270 260 marks plan := by
  obtain ⟨walk,inv,tr⟩ := evidence c.entered
  have base : axis.Tail band.word T (T+1270) 260 := by
    apply Diagonal.certified (a:=axis) (wait:=1270) inv walk tr (by decide) (by decide)
      (by decide) c.exterior _ (by decide +kernel)
    intro z q h
    simp [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Panel.Inside,Diagonal.d,broad,shift] at *
    omega
  apply Diagonal.compile (B:=broad) (spectrum c.entered) base c.exterior.toBoundary
    walk _ (by decide +kernel)
  exact fun t h => (any_lag c.entered t).mp h

end AtlasFrontier.LastFailure.TwoWait
