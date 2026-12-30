import TurmiteInterop.PathSpectrum

/-! If full observation repeats from N at lag p, then checking the
position, pose or observation at any time i with i+p ≥ N gives the
same answer for every positive multiple of the lag. This requires
neither finite support nor a least-lag hypothesis. -/
namespace AtlasFrontier.GainTwentyFour
open TurmiteInterop Itinerary
set_option autoImplicit false

def Poses (v : Word) (s : State) (t p : Nat) (d : Cell) :=
  ∀ i, t ≤ i → pos v s (i+p) = shift d (pos v s i) ∧ dir v s (i+p) = dir v s i

variable {v : Word} {s : State} {t n p i : Nat} {d : Cell}

/-- Compare a single reading against the reading k+1 blocks ahead. -/
theorem comparison (tail : Repeats v s n p d) (le : n ≤ i+p) (k : Nat) :
    (pos v s (i+p*(k+1)) = shift (scale d (k+1)) (pos v s i) ↔
      pos v s (i+p) = shift d (pos v s i)) ∧
    dir v s (i+p*(k+1)) = dir v s (i+p) ∧
    old v s (i+p*(k+1)) = old v s (i+p) := by
  have tr : Translates v s n p d := fun j hj => (tail j hj).1
  have acc : shift (scale d (k+1)) (pos v s i) = shift (scale d k) (shift d (pos v s i)) := by
    apply Prod.ext <;> simp [shift,scale,Int.add_mul] <;> omega
  constructor
  · rw [show i+p*(k+1)=i+p+p*k by rw [Nat.mul_succ];omega,
      iterate tr k _ le,acc]
    exact ⟨shift_injective _,congrArg _⟩
  clear acc
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨_,face,read⟩ := tail (i+p*(k+1)) (by rw [Nat.mul_succ];omega)
    rw [Nat.mul_succ,← Nat.add_assoc,face,read]
    exact ih

/-- No multiple can give an earlier onset in the last p steps before
the observation clock. For N ≤ p this applies to every start. -/
theorem multiples (tail : Repeats v s n p d) (le : n ≤ t+p) (k : Nat) :
    (Translates v s t (p*(k+1)) (scale d (k+1)) ↔ Translates v s t p d) ∧
    (Poses v s t (p*(k+1)) (scale d (k+1)) ↔ Poses v s t p d) ∧
    (Repeats v s t (p*(k+1)) (scale d (k+1)) ↔ Repeats v s t p d) := by
  unfold Translates Poses Repeats
  refine ⟨?_,?_,?_⟩ <;>
    refine forall_congr' fun j => forall_congr' fun hj => ?_
  · exact (comparison tail (by omega : n ≤ j+p) k).1
  · obtain ⟨xy,head,_⟩ := comparison tail (by omega : n ≤ j+p) k
    rw [xy,head]
  · obtain ⟨xy,head,read⟩ := comparison tail (by omega : n ≤ j+p) k
    rw [xy,head,read]

end AtlasFrontier.GainTwentyFour
