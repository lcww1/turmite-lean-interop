import TurmiteInterop.RotationTest

/-! Enumerate the nonzero starting phases that give the same first m turns.
The threshold rule applies to any word when the adjacent tests are known. -/
namespace AtlasFrontier.Short.Through1296
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

def offsets (w : Word) (m : Nat) : List Nat :=
  (List.range w.turns.length).filter fun a =>
    decide (0 < a ∧ ∀ j : Fin m,
      letter w ((a+j.val) % w.turns.length) = letter w (j.val % w.turns.length))

theorem offsets_iff {w : Word} {m a : Nat} :
    a ∈ offsets w m ↔ 0 < a ∧ a < w.turns.length ∧ Agrees w m a := by
  simp only [offsets, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨ha,hp,h⟩ => ⟨hp,ha,fun j hj => h ⟨j,hj⟩⟩,
    fun ⟨hp,ha,h⟩ => ⟨ha,hp,fun j => h j.val j.isLt⟩⟩

theorem unique_offsets (w : Word) (m : Nat) : (offsets w m).Nodup :=
  List.nodup_range.filter _

theorem offsets_nonempty {w : Word} {m : Nat} :
    rotationTest w m = true ↔ ∃ a, a ∈ offsets w m := by
  simp only [rotationTest_iff, offsets_iff]

theorem fewer_visits {w : Word} {m n : Nat} (le : m ≤ n) :
    offsets w n ⊆ offsets w m := by
  intro a ha
  obtain ⟨hp,hn,h⟩ := offsets_iff.mp ha
  exact offsets_iff.mpr ⟨hp,hn,fun j hj => h j (Nat.lt_of_lt_of_le hj le)⟩

theorem rotation_threshold {w : Word} {k : Nat}
    (yes : rotationTest w k = true) (no : rotationTest w (k+1) = false) (m : Nat) :
    rotationTest w m = true ↔ m ≤ k := by
  constructor
  · intro hm
    obtain ⟨a,ha⟩ := offsets_nonempty.mp hm
    apply Nat.le_of_not_gt
    intro tooMany
    have bad := offsets_nonempty.mpr ⟨a,fewer_visits (by omega : k+1 ≤ m) ha⟩
    simp [no] at bad
  · intro le
    obtain ⟨a,ha⟩ := offsets_nonempty.mp yes
    exact offsets_nonempty.mpr ⟨a,fewer_visits le ha⟩

end AtlasFrontier.Short.Through1296
