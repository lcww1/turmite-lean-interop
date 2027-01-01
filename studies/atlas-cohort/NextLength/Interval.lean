import ByLength.Pairwise

/-! Endpoint costs on a line. The embedding of the interval can be a
row, a column or any other injective line of cells. No actual visits
to a particular representative are assumed. -/
namespace AtlasFrontier.NextLength
open TurmiteInterop
set_option autoImplicit false

/-- A complete cover of one residue class charges at least one cell
per full stride in the interval. -/
theorem interval_bound (f : Int → Cell) (inj : ∀ i j, f i = f j → i = j)
    {xs : List Cell} {lo hi h a : Int} (pos : 0 < h) (n : Nat)
    (fit : (n : Int) * h ≤ hi - lo)
    (cover : ∀ i, lo ≤ i → i < hi → h ∣ i-a → f i ∈ xs) : n ≤ xs.length := by
  induction n generalizing xs lo with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul] at fit
    let j := lo + (a-lo)%h
    have jl : lo ≤ j := Int.le_add_of_nonneg_right (Int.emod_nonneg _ (by omega))
    have ju : j < lo+h := Int.add_lt_add_left (Int.emod_lt_of_pos _ pos) lo
    have dj : h ∣ j-a := by
      refine ⟨-((a-lo)/h), ?_⟩
      have := Int.emod_add_mul_ediv (a-lo) h
      dsimp [j]
      rw [Int.mul_neg]
      omega
    have nonneg := Int.mul_nonneg (Int.natCast_nonneg n) (Int.le_of_lt pos)
    have mem := cover j jl (by omega) dj
    have rest : n ≤ (xs.erase (f j)).length := by
      apply ih (lo := lo+h) (by omega)
      intro i lower upper div
      have ne : f i ≠ f j := fun e => (show i ≠ j by omega) (inj _ _ e)
      exact (List.mem_erase_of_ne ne).mpr (cover i (by omega) upper div)
    have := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at rest
    omega

/-- Two different classes modulo twice the stride, separated by a
multiple of one stride, partition a class modulo one stride. -/
theorem half_cover {a b h i : Int} (sep : h ∣ b-a) (ne : ¬ h*2 ∣ b-a)
    (hit : h ∣ i-a) : h*2 ∣ i-a ∨ h*2 ∣ i-b := by
  obtain ⟨u,hu⟩ := sep
  obtain ⟨v,hv⟩ := hit
  have odd : ¬ (2 : Int) ∣ u := by
    rintro ⟨k,e⟩
    exact ne ⟨k,by rw [hu,e,Int.mul_assoc]⟩
  by_cases even : (2 : Int) ∣ v
  · obtain ⟨k,e⟩ := even
    exact .inl ⟨k,by rw [hv,e,Int.mul_assoc]⟩
  have both : (2 : Int) ∣ v-u := by omega
  obtain ⟨k,e⟩ := both
  right
  refine ⟨k,?_⟩
  rw [Int.mul_assoc,← e,Int.mul_sub,← hv,← hu]
  omega

/-- Price a half-shift mismatch directly. Counting the classes
separately can lose one cell if the interval contains an odd number
of complete half strides. -/
theorem half_bound (f : Int → Cell) (inj : ∀ i j, f i = f j → i = j)
    {xs ys : List Cell} {lo hi h a b : Int} (pos : 0 < h) (n : Nat)
    (fit : (n : Int) * h ≤ hi - lo)
    (sep : h ∣ b-a) (ne : ¬ h*2 ∣ b-a)
    (left : ∀ i, lo ≤ i → i < hi → h*2 ∣ i-a → f i ∈ xs)
    (right : ∀ i, lo ≤ i → i < hi → h*2 ∣ i-b → f i ∈ ys) :
    n ≤ xs.length + ys.length := by
  rw [← List.length_append]
  apply interval_bound f inj (a := a) pos n fit
  intro i l u div
  exact List.mem_append.mpr ((half_cover sep ne div).imp (left i l u) (right i l u))

end AtlasFrontier.NextLength
