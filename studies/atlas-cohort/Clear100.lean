import Mega100
import Clear100.Sharp

/-! The earliest clear cut for the long control. The proof uses a pair
of southwest quadrants and the terminal certificate already joined by
Mega100. It does not modify the 866-row replay schedule. -/

namespace AtlasFrontier.Clear100
open TurmiteInterop TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open Mega100.Times (X degree)
set_option autoImplicit false

/-- The trajectory at 102,375,906 returns to a site from the first
observation block. No later position belongs to that block or its past. -/
theorem last_overlap :
    X 102375590 = (-305,-191) ∧ X 102375906 = (-305,-191) ∧
      ∀ t, 102375907 ≤ t → ∀ u, u ≤ 102375643 → X u ≠ X t :=
  ⟨(twice Mega100.prefixProof).1,(twice Mega100.prefixProof).2,
   (separation_iff Mega100.prefixProof _).mpr (Nat.le_refl _)⟩

theorem earliest {h : Plan (ant band) blank}
    (n : h.N = 102375435) (p : h.p = 208) (K : Nat) : h.Clear K ↔ 102375907 ≤ K :=
  clear_iff Mega100.prefixProof n p K

theorem visits :
    ∃ h : Plan (ant band) blank, h.N = 102375435 ∧ h.p = 208 ∧ h.v = (-2,-2) ∧
    (∀ K, h.Clear K ↔ 102375907 ≤ K) ∧
    ∀ K, 102375907 ≤ K → h.MinimumVisits K 1 :=
  sharp Mega100.prefixProof

theorem late {t : Nat} (ht : 102375907 ≤ t) :
    let i := (t-102375435)%208
    rank X (X t) (t+horizon 208 (-2,-2)+1) = degree i ∧
    ((∀ u, X u = X t → u = t) ↔ (i = 2 ∨ i = 8 ∨ i = 30 ∨ i = 116)) :=
  from_cut Mega100.prefixProof ht

end AtlasFrontier.Clear100
