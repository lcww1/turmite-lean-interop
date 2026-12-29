module

public import Primitive.Visits
@[expose] public section
set_option autoImplicit false
namespace Primitive.LLR
open TurmiteInterop TurmiteInterop.Itinerary

private theorem projection (t : Nat) : old ant blank t =
    TurmiteLean.Highways.Memory.old (PowerTransfer.Eighteen.rule 2 (by decide))
      TurmiteLean.Highways.blank t % 3 := by
  let w := PowerTransfer.Eighteen.root
  have proj := TurmiteLean.Highways.Short.projected w 2 (by decide) t
  have ink := proj.ink (TurmiteLean.Highways.Memory.walk
    (PowerTransfer.Eighteen.rule 2 (by decide)) TurmiteLean.Highways.blank t).cell
  rw [proj.cell] at ink
  change (walk (PowerTransfer.word w) (PowerTransfer.state TurmiteLean.Highways.blank) t).read = _
  rw [PowerTransfer.walk_eq]
  change _ = (TurmiteLean.Highways.Memory.walk _ _ t).symbols
    (TurmiteLean.Highways.Memory.walk _ _ t).cell % 3
  rw [proj.cell]
  exact ink.symm

set_option maxRecDepth 8192
private theorem lateRead (t : Nat) (ht : 39 ≤ t) :
    old ant blank (t+18) = old ant blank t := by
  by_cases b : t < 55
  · have check : ∀ j : Fin 16,
        old ant blank (39+j.val+18) = old ant blank (39+j.val) := by decide +kernel
    simpa only [show 39+(t-39) = t by omega] using check ⟨t-39,by omega⟩
  · rw [projection,projection]
    have h := (PowerTransfer.traceFrom_iff (TurmiteLean.Highways.Memory.valid_blank _) _ _ _).mp
      (PowerTransfer.Eighteen.blank_trace (hk := by decide) (by decide : 2 ≤ 2))
    rw [(h t (by omega)).2.1]

theorem blankReads (t d : Nat) (ht : 39 ≤ t) :
    old ant blank (t+18*d) = old ant blank t := by
  induction d with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ d ih => rw [Nat.mul_succ, ← Nat.add_assoc, lateRead _ (by omega), ih]

theorem dirs (t d : Nat) (ht : 39 ≤ t) : dir ant blank (t+18*d) = dir ant blank t := by
  obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1,by omega⟩
  have eq := blocks (u+1) d (by omega)
  unfold X at eq
  rw [show u+1+18*d = u+18*d+1 by omega, next_pos, next_pos ant blank u,
    show pos ant blank (u+18*d) = _ from blocks u d (by omega), ← shift_neighbour] at eq
  rw [show u+1+18*d = u+18*d+1 by omega]
  exact direction_inj eq

/-- Index zero is the transient comparison at time 51. -/
def digit (s : State) : Nat → Nat
  | 0 => 0
  | q+1 => s.symbols (site q)

variable {s : State} {A p d : Nat} {v : Cell}

theorem digit_read (ok : Valid ant s) (path : Follows ant blank s) (i : Nat) :
    old ant s (51+18*i) = digit s i := by
  cases i with
  | zero =>
    have good := (classify ok (congrFun path.2 0) path.1).mp path.2
    rw [off_read ok path.2 good _ (fun q h => by have := (unique q _).mp h; omega)]
    change old ant blank 51 = 0; decide +kernel
  | succ i =>
    rw [show 51+18*(i+1) = 69+18*i by omega]
    exact ray_read ok path.2 i

/-- Sharp at every cut, including the comparison from 51 to the ray. -/
theorem cut_iff (ok : Valid ant s) (path : Follows ant blank s) (hd : 0 < d) :
    Repeats ant s A (18*d) (drift d) ↔ 39 ≤ A ∧
      ∀ i, A ≤ 51+18*i → digit s (i+d) = digit s i := by
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro early
      have e := (h 38 (by omega)).2.1
      rw [headings path, headings path, show 38+18*d = 56+18*(d-1) by omega,
        dirs _ _ (by decide)] at e
      exact (by decide +kernel : dir ant blank 56 ≠ dir ant blank 38) e
    · intro i hi
      rw [← digit_read ok path, ← digit_read ok path, Nat.mul_add, ← Nat.add_assoc]
      exact (h _ hi).2.2
  · rintro ⟨ha,h⟩ t ht
    refine ⟨?_,?_,?_⟩
    · rw [path.2]; exact blocks t d (by omega)
    · rw [headings path,headings path]; exact dirs t d (by omega)
    · by_cases b : ∃ i, t = 51+18*i
      · obtain ⟨i,rfl⟩ := b
        rw [show 51+18*i+18*d = 51+18*(i+d) by omega, digit_read ok path, digit_read ok path]
        exact h i ht
      have good := (classify ok (congrFun path.2 0) path.1).mp path.2
      have miss : ∀ j q, X (t+18*j) ≠ site q := by
        intro j q he
        have e := (unique q _).mp he
        apply b
        exact ⟨q+1-j, by omega⟩
      rw [off_read ok path.2 good _ (miss d),
          off_read ok path.2 good t (by simpa using miss 0), blankReads _ _ (by omega)]

end Primitive.LLR
