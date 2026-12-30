import WrapCases.GainData
import Short38.Balance
import GapTypes.Spectrum

/-! A pure gain at the wrap, conditional only on the entrance pose and field
on a forward sweep. No claim of blank replay up to the proposed entrance. -/
namespace AtlasFrontier.LastFailure.LLRRLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def path := ((Local.record band 204 start).getD ([],start)).1

theorem recorded : Local.record band 204 start = some (path,finish) := by decide +kernel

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

theorem evidence : Path band.word T 204 path ∧
    Inventory band.word T 204 band.drift broad sites ∧
    Translation.Events band.word band.drift 204 T := by
  obtain ⟨walk,stop⟩ := Local.walk hit recorded
  have inv : Inventory band.word T 204 band.drift broad sites := by
    have eq : Local.changes band start finish broad band.frame = sites := by decide +kernel
    rw [← eq]
    apply Local.conflicts hit stop (by decide) (fun z => (exact_mask z).mpr)
    rintro z ⟨x,k,h,rfl⟩ inside
    simp only [Panel.Inside,band,broad,shift] at *
    omega
  refine ⟨walk,inv,events (by decide) (by decide) walk inv ?_ safe⟩
  change band.Entry start _ at hit
  exact ⟨by rw [stop.cell,hit.cell,shift_zero,shift_zero];rfl,stop.heading.trans hit.heading.symm⟩

theorem schedule : Correct band.word T 204 band.drift rows := by
  obtain ⟨walk,inv,tr⟩ := evidence hit
  apply Correct.regroup (before := compile band.drift sites plan)
  · exact sound tr (by decide) (by decide) inv walk plan (by decide +kernel) (by decide +kernel)
  · decide +kernel


theorem spectrum : Spectrum band.word T 204 band.drift := by
  obtain ⟨walk,inv,tr⟩ := evidence hit
  exact spectrum_of_entry hit inv (by decide) (by decide +kernel) tr
    (by decide) (by decide) walk (by decide +kernel)

theorem classified : Classified band TurmiteInterop.blank T 204 1 true := by
  obtain ⟨walk,_,tr⟩ := evidence hit
  exact classify tr (by decide) (by decide) walk
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rectangle (s : Nat) : (∃ q v, Good band.word s q v) ↔ T+48 ≤ s := by
  rw [(spectrum hit).any]
  by_cases ok : T ≤ s
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ok
    rw [Short62.final_interval (h := 48) (schedule hit) (by decide +kernel)]
    omega
  · omega

end AtlasFrontier.LastFailure.LLRRLLR
