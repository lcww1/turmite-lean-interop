module

public import TurmiteInterop.ResidueProbe

/-!
# A divisibility test before reading any phases

A shift preserving multiplicities permutes the list of drift classes.
Adding the displacement over the whole list must therefore give an
integer multiple of the full drift. The list can be empty or repeated.
-/
@[expose] public section
namespace TurmiteInterop.Itinerary.Residue
set_option autoImplicit false

private theorem key_add {v : Cell} (hv : v ≠ (0,0)) (x : Cell) (k : Int) :
    driftKey v (x.1 + k*v.1, x.2 + k*v.2) = driftKey v x := by
  have idx : copyIndex v (x.1 + k*v.1, x.2 + k*v.2) = copyIndex v x + k := by
    by_cases a : v.1 = 0
    · have b : v.2 ≠ 0 := fun h => hv (Prod.ext a h)
      simp [copyIndex,a,Int.add_mul_ediv_right _ _ b]
    · simp [copyIndex,a,Int.add_mul_ediv_right _ _ a]
  simp only [driftKey,idx,Int.add_mul]
  exact Prod.ext (by omega) (by omega)

private theorem key_move {v : Cell} (hv : v ≠ (0,0)) (x w : Cell) :
    driftKey v (shift w (driftKey v x)) = driftKey v (shift w x) := by
  rw [← key_add hv (shift w x) (-copyIndex v x)]
  congr 1
  simp [shift,driftKey,Int.neg_mul,Prod.mk.injEq]
  <;> omega

private theorem move_iff {v : Cell} (hv : v ≠ (0,0)) (x y w : Cell) :
    driftKey v (shift w x) = driftKey v (shift w y) ↔ driftKey v x = driftKey v y := by
  constructor
  · intro h
    have a := congrArg (fun z => driftKey v (shift (-w.1,-w.2) z)) h
    simp only [key_move hv] at a
    have back (z : Cell) : shift (-w.1,-w.2) (shift w z) = z := by
      apply Prod.ext <;> simp [shift] <;> omega
    simpa only [back] using a
  intro h
  rw [← key_move hv x,← key_move hv y,h]

private theorem permute {xs : List Cell} {v g : Cell} {n : Nat}
    (hv : v ≠ (0,0)) (pres : Preserves (visits xs v) g n) :
    (xs.map (driftKey v)).Perm (xs.map fun z => driftKey v (shift (scale g n) z)) := by
  let w := scale g n
  have count (ys : List Cell) (a : Cell) :
      (ys.map (driftKey v)).count (driftKey v a) =
      (ys.map fun z => driftKey v (shift w z)).count (driftKey v (shift w a)) := by
    induction ys with
    | nil => rfl
    | cons x ys ih => simp only [List.map_cons,List.count_cons,beq_iff_eq,move_iff hv,ih]
  apply List.perm_iff_count.mpr
  intro z
  by_cases good : driftKey v z = z
  · let a := shift (-w.1,-w.2) z
    have e : shift w a = z := by apply Prod.ext <;> simp [a,shift] <;> omega
    have p : visits xs v a = visits xs v z := (pres a).trans (congrArg (visits xs v) e)
    have c := count xs a
    rw [e,good] at c
    unfold visits at p
    rw [good] at p
    exact p.symm.trans c
  have none (x : Cell) : driftKey v x ≠ z := by
    rintro rfl
    apply good
    simpa [shift] using key_move hv x (0,0)
  rw [List.count_eq_zero.mpr, List.count_eq_zero.mpr] <;> simp [none]

private theorem sum_eq {xs ys : List Cell} (p : xs.Perm ys) (f : Cell → Int) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- Even for a nonprimitive step, any preserving shift n satisfies
d ∣ n × length. For instance, an odd length rules out a half shift. -/
theorem mass {xs : List Cell} {v g : Cell} {d n : Nat}
    (disp : scale g d = v) (moves : v ≠ (0,0)) (pres : Preserves (visits xs v) g n) :
    d ∣ n * xs.length := by
  let f : Cell → Int := fun z => if g.1 = 0 then z.2 else z.1
  have nonzero : f g ≠ 0 := by
    intro h
    apply moves
    rw [← disp]
    by_cases a : g.1 = 0
    · have b : g.2 = 0 := by simpa [f,a] using h
      simp [scale,a,b]
    · simp [f,a] at h
  let k := fun z => copyIndex v (shift (scale g n) z) - copyIndex v z
  have one (z : Cell) :
      f (driftKey v (shift (scale g n) z)) + k z * f v =
      f (driftKey v z) + (n:Int)*f g := by
    unfold k f
    simp only [driftKey,shift,scale,Int.sub_mul]
    split <;> omega
  have many (ys : List Cell) :
      ((ys.map fun z => driftKey v (shift (scale g n) z)).map f).sum +
        (ys.map k).sum * f v =
      ((ys.map (driftKey v)).map f).sum + ((n:Int)*ys.length) * f g := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,
        Int.mul_add,Int.mul_one,Int.add_mul]
      have := one x
      omega
  have t := many xs
  rw [← sum_eq (permute moves pres) f] at t
  have eq : f v = (d:Int) * f g := by rw [← disp];unfold f;split <;> rfl
  rw [eq,← Int.mul_assoc] at t
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(xs.map k).sum,?_⟩
  rw [Int.natCast_mul,Int.mul_comm (d:Int)]
  apply Int.eq_of_mul_eq_mul_right nonzero
  omega

/-- Only compare periods which survive the total number of departures. -/
theorem count_period_of_mass {v g : Cell} {d : Nat} {xs : List Cell}
    (disp : scale g d = v) (moves : v ≠ (0,0))
    (tests : ∀ t, 0 < t → t ∣ d → t < d → d ∣ t * xs.length → ∃ k z b, t ∣ k ∧
      visits xs v z % b ≠ visits xs v (shift (scale g k) z) % b)
    (n : Nat) : Preserves (visits xs v) g n ↔ d ∣ n := by
  apply count_period disp moves
  intro t pos dvd lt
  by_cases h : d ∣ t * xs.length
  · exact tests t pos dvd lt h
  have bad : ¬ Preserves (visits xs v) g t := fun p => h (mass disp moves p)
  have some : ∃ z, visits xs v z ≠ visits xs v (shift (scale g t) z) := by
    apply Classical.byContradiction
    exact fun no => bad fun z => Classical.byContradiction fun ne => no ⟨z,ne⟩
  obtain ⟨z,ne⟩ := some
  exact ⟨t,z,0,Nat.dvd_refl _,by simpa using ne⟩

end TurmiteInterop.Itinerary.Residue
