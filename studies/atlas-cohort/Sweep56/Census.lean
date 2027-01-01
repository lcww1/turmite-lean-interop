import Sweep56.Table
import Switch56.Checkpoint

/-! Equality of the indexed event table with the four frontier lists,
including the direction of each loss. -/
namespace AtlasFrontier.SwitchGuard.Loss56
open Loss40 (A)
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner Events
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def displaced (r : Loss) : List Cell := if pair r then [r.site,A r] else [r.site]

theorem order : rows.length = 32 ∧ (rows.map Loss.site).Nodup ∧
    rows.Pairwise (fun a b => a.time < b.time) ∧
    (rows.all fun r => decide (r.time ≤ 58750130)) = true := by decide +kernel

theorem totals : (rows.filter pair).length = 16 ∧
    (rows.filter fun r => lag r == 6).length = 11 ∧
    (rows.filter fun r => lag r == 14).length = 4 ∧
    (rows.flatMap displaced).length = 48 ∧
    (rows.flatMap displaced).Nodup := by decide +kernel

private theorem check (sx sy : Bool) :
    ((Step56.frontier sx sy).all fun p => rows.any fun r =>
      decide (r.east = sx ∧ r.north = sy ∧ r.site = p.1 ∧ r.count = p.2)) = true ∧
    (rows.all fun r => decide ((r.site,r.count) ∈ Step56.frontier r.east r.north)) = true := by
  cases sx <;> cases sy <;> decide +kernel

theorem complete_of (progress : Step56.Run) (sx sy : Bool) (z : Cell) (v : Nat) :
    (Extreme sx sy (Reached word 58720256) z ∧ rank (pos word blank) z 58720256 = v) ↔
    ∃ r ∈ rows, r.east = sx ∧ r.north = sy ∧ r.site = z ∧ r.count = v := by
  rw [← Step56.complete progress]
  constructor
  · intro h
    simpa only [List.any_eq_true,decide_eq_true_eq] using
      List.all_eq_true.mp (check sx sy).1 (z,v) h
  · rintro ⟨r,h,rfl,rfl,rfl,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp (check r.east r.north).2 r h)

theorem sharp_of (progress : Step56.Run)
    (correct : ∀ r ∈ rows, r.Holds word 58720256) (t : Nat) (lo : 58720256 ≤ t) :
    (∀ sx sy z, Extreme sx sy (Reached word 58720256) z →
      ¬ Extreme sx sy (Reached word t) z) ↔ 58750130 ≤ t := by
  constructor
  · intro all
    have h : r58750130 ∈ rows := by decide +kernel
    have e := (complete_of progress true false (505,202) 3).mpr ⟨_,h,rfl,rfl,rfl,rfl⟩
    exact Nat.le_of_not_lt fun lt =>
      all _ _ _ e.1 (((correct _ h).2.2.2.1 t lo).mpr lt)
  · intro late sx sy z first
    obtain ⟨r,h,rfl,rfl,rfl,_⟩ := (complete_of progress sx sy z _).mp ⟨first,rfl⟩
    have bound : r.time ≤ 58750130 :=
      of_decide_eq_true (List.all_eq_true.mp order.2.2.2 r h)
    exact fun e => Nat.not_lt_of_ge (Nat.le_trans bound late)
      (((correct r h).2.2.2.1 t lo).mp e)

end AtlasFrontier.SwitchGuard.Loss56
