import LastFailure.SevenData
import LastFailure.Gaps

/-! Seven interruptions, conditional only on the entrance pose and field
on a forward sweep. No claim of blank replay up to the proposed entrance. -/
namespace AtlasFrontier.LastFailure.Seven
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def path := ((Local.record band 404 start).getD ([],start)).1

theorem recorded : Local.record band 404 start = some (path,finish) := by decide +kernel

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

variable {T : Nat} (hit : Arrival T)
include hit

theorem evidence : Path band.word T 404 path ∧
    Inventory band.word T 404 band.drift broad sites ∧
    Translation.Events band.word band.drift 404 T := by
  obtain ⟨walk,stop⟩ := Local.walk hit recorded
  have inv : Inventory band.word T 404 band.drift broad sites := by
    have eq : Local.changes band start finish broad band.frame = sites := by decide +kernel
    rw [← eq]
    apply Local.conflicts hit stop (by decide) (fun z => (exact_mask z).mpr)
    rintro z ⟨x,k,h,rfl⟩ inside
    simp only [Panel.Inside,band,broad,shift] at *
    omega
  refine ⟨walk,inv,events (by decide) (by decide) walk inv ?_ (by decide +kernel)⟩
  change band.Entry start _ at hit
  exact ⟨by rw [stop.cell,hit.cell,shift_zero,shift_zero];rfl,stop.heading.trans hit.heading.symm⟩

theorem schedule : Correct band.word T 404 band.drift rows := by
  obtain ⟨walk,inv,tr⟩ := evidence hit
  apply Correct.regroup (before := compile band.drift sites plan)
  · exact sound tr (by decide) (by decide) inv walk plan (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem starts (i : Nat) : Good band.word (T+i) 404 band.drift ↔
    ¬ (i < 402 ∨ (104 ≤ i%404 ∧ i%404 < 402 ∧ i/404 ≤ 7)) := by
  rw [(schedule hit).query]
  simp [accepts,rows]
  omega

/- Start of each bounded interruption, at the proposed Atlas clock. -/
omit hit in
theorem seven (entry : Arrival 75970884) (S : Nat) :
    Gap (fun t => Good band.word t 404 band.drift) 75970884 S ↔
    S ∈ [75971392,75971796,75972200,75972604,75973008,75973412,75973816] := by
  rw [← Gaps.spec (by decide : 0 < 404) (schedule entry).heights]
  have eq : Gaps.starts (threshold rows) 75970884 404 =
      [75971392,75971796,75972200,75972604,75973008,75973412,75973816] := by decide +kernel
  rw [eq]

omit hit in
theorem last (entry : Arrival 75970884) :
    ¬ Good band.word 75974113 404 band.drift ∧
    ∀ i, 3229 < i → Good band.word (75970884+i) 404 band.drift :=
  ((schedule entry).last 3229).mp (by decide +kernel)

end AtlasFrontier.LastFailure.Seven
