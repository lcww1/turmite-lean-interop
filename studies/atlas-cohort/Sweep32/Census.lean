import Sweep32.Table
import Switch32.Checkpoint

/-! Equality of the indexed event table with the four frontier lists,
including the direction of each loss. -/
namespace AtlasFrontier.SwitchGuard.Loss32
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner Events
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def Accurate (r : Loss) : Prop :=
  33554432 < r.time ∧
  pos word blank (r.time-1) = r.source ∧ pos word blank r.time = r.landing ∧
  (∀ t, 33554432 ≤ t → (Extreme r.east r.north (Reached word t) r.site ↔ t < r.time)) ∧
  rank (pos word blank) r.site (r.time-1) = r.count

theorem order : rows.length = 32 ∧ (rows.map Loss.site).Nodup ∧
    rows.Pairwise (fun a b => a.time ≤ b.time) ∧
    (rows.filter fun r => r.source == r.site).length = 31 ∧
    (rows.filter fun r => r.source != r.site) = [r34465562Away] ∧
    (rows.map Loss.time).eraseDups.length = 31 ∧
    (rows.all fun r => decide (r.time ≤ 34465562)) = true := by decide +kernel

theorem final_two :
    rows.filter (fun r => 34465130 < r.time) = [r34465562,r34465562Away] ∧
    (rows.all fun r => r.count == 3) = true := by decide +kernel

private theorem check (sx sy : Bool) :
    ((Step32.frontier sx sy).all fun p => rows.any fun r =>
      decide (r.east = sx ∧ r.north = sy ∧ r.site = p.1 ∧ initial r = p.2)) = true ∧
    (rows.all fun r => decide ((r.site,initial r) ∈ Step32.frontier r.east r.north)) = true := by
  cases sx <;> cases sy <;> decide +kernel

theorem complete_of (progress : Step32.Run) (sx sy : Bool) (z : Cell) (v : Nat) :
    (Extreme sx sy (Reached word 33554432) z ∧ rank (pos word blank) z 33554432 = v) ↔
    ∃ r ∈ rows, r.east = sx ∧ r.north = sy ∧ r.site = z ∧ initial r = v := by
  rw [← Step32.complete progress]
  constructor
  · intro h
    simpa only [List.any_eq_true,decide_eq_true_eq] using
      List.all_eq_true.mp (check sx sy).1 (z,v) h
  · rintro ⟨r,h,rfl,rfl,rfl,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp (check r.east r.north).2 r h)

theorem sharp_of (progress : Step32.Run)
    (correct : ∀ r ∈ rows, Accurate r) (t : Nat) (lo : 33554432 ≤ t) :
    (∀ sx sy z, Extreme sx sy (Reached word 33554432) z →
      ¬ Extreme sx sy (Reached word t) z) ↔ 34465562 ≤ t := by
  constructor
  · intro all
    have h : r34465562 ∈ rows := by decide +kernel
    have e := (complete_of progress false true (-265,542) 3).mpr ⟨_,h,rfl,rfl,rfl,rfl⟩
    exact Nat.le_of_not_lt fun lt =>
      all _ _ _ e.1 (((correct _ h).2.2.2.1 t lo).mpr lt)
  · intro late sx sy z first
    obtain ⟨r,h,rfl,rfl,rfl,_⟩ := (complete_of progress sx sy z _).mp ⟨first,rfl⟩
    have bound : r.time ≤ 34465562 :=
      of_decide_eq_true (List.all_eq_true.mp order.2.2.2.2.2.2 r h)
    exact fun e => Nat.not_lt_of_ge (Nat.le_trans bound late)
      (((correct r h).2.2.2.1 t lo).mp e)

end AtlasFrontier.SwitchGuard.Loss32
