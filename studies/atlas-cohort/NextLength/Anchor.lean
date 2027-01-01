import NextLength.Axis

/-! A separate certificate model for the stronger forced-site argument.
One drift class is already known by the period scan to have count one.
Only the shifted classes need complete endpoint covers. -/
namespace AtlasFrontier.NextLength
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short2000.Triple
open Short1600.Spatial ByLength
set_option autoImplicit false

abbrev Test := Nat × Query

structure Anchor (r : Short16.Entry) (z : Cell) (m : Nat) (tests : List Test) (n : Nat) : Prop where
  one : amount (plan r) z = 1
  free : fixed (ant r.c.band) 1 = false
  force : fixed (ant r.c.band) m = true
  complete : covers (span r.c.drift) (tests.map Prod.fst) = true
  distinct : (tests.flatMap fun x => x.2.cells).Nodup
  cost : (tests.flatMap fun x => x.2.cells).length = n
  seen : ∀ x ∈ tests,
    x.2.label = move (direction r.c.drift) x.1 z ∧
    m ≤ Residue.net (ant r.c.band).turns.length x.2.first x.2.last ∧
    x.2.Measured r

def Anchored (r : Short16.Entry) (n : Nat) : Prop := ∃ z m tests, Anchor r z m tests n

variable {r : Short16.Entry} {z : Cell} {m n : Nat} {tests : List Test}

theorem Anchor.large (a : Anchor r z m tests n) {k : Nat}
    (mem : k ∈ tests.map Prod.fst) :
    m ≤ amount (plan r) (move (direction r.c.drift) k z) % (ant r.c.band).turns.length := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  obtain ⟨e,large,meas⟩ := a.seen _ hx
  rw [← e,meas.2.2.2]
  exact large

theorem Anchor.threshold (a : Anchor r z m tests n) : 1 < m := by
  apply Nat.lt_of_not_ge
  intro h
  have clash := Grouped.fixed_mono a.force h
  rw [a.free] at clash
  contradiction

/-- Use one anchored set of checks to recover all three site periods. -/
theorem Anchored.levels (h : Anchored r n) {g : Cell} {d : Nat}
    (step : direction r.c.drift = g) (size : span r.c.drift = d)
    (disp : scale g d = r.c.drift) (positive : 0 < d) : Levels (plan r) g d d d := by
  obtain ⟨z,m,tests,a⟩ := h
  refine Grouped.no_reduction (tests := tests.map Prod.fst) disp positive
    (by rw [← size]; exact a.complete) a.one a.free a.force ?_
  intro k hk
  rw [← step]
  exact a.large hk

theorem Anchor.required (a : Anchor r z m tests n) {d h : Nat}
    (size : span r.c.drift = d) (pos : 0 < h) (small : h < d) (div : h ∣ d) :
    ∃ k ∈ tests.map Prod.fst, 0 < k ∧ k < d ∧ h ∣ k := by
  have c := a.complete
  rw [size] at c
  have need := List.all_eq_true.mp c h (List.mem_range.mpr small)
  rcases Bool.or_eq_true_iff.mp need with bad | yes
  · have := eq_of_beq bad; omega
  obtain ⟨j,_,test⟩ := List.any_eq_true.mp yes
  have mem := List.contains_iff_mem.mp test
  refine ⟨_,mem,?_,Nat.mod_lt _ (by omega),(Nat.dvd_mod_iff div).mpr (Nat.dvd_mul_right h j)⟩
  have large := Nat.le_trans (a.large mem) (Nat.mod_le _ _)
  have cutoff := a.threshold
  by_cases e : h*j%d = 0
  · rw [e, show move (direction r.c.drift) 0 z = z by simp [move,scale,shift],a.one] at large
    omega
  omega

theorem Anchor.cells (a : Anchor r z m tests n) (ax : Axis) {d : Nat}
    (drift : r.c.drift = ax.vector d) (pos : 0 < d) :
    tests.length * (ax.extent r.box / d) ≤ n := by
  have each (x : Test) (hx : x ∈ tests) : ax.extent r.box / d ≤ x.2.cells.length := by
    obtain ⟨_,large,meas⟩ := a.seen _ hx
    have nonempty : x.2.cells ≠ [] := by
      intro empty
      have f := meas.2.1
      have l := meas.2.2.1
      simp only [empty,List.map_nil,List.sum_nil] at f l
      rw [← f,← l] at large
      simp [Residue.net] at large
      have := a.threshold
      omega
    obtain ⟨u,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨inside,key⟩ := (meas.1 _).mp mem
    have pd : 0 < (d : Int) := by omega
    rw [drift,ax.same_key pd] at key
    exact interval_bound _ (ax.injective _) pd _ (ax.width_fit _ d)
      (ax.contains drift pd meas inside key.1.symm)
  rw [← a.cost]
  clear a
  induction tests with
  | nil => simp
  | cons x xs ih =>
    have hd := each x (by simp)
    have tl := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,Nat.add_mul,Nat.one_mul,List.flatMap_cons,List.length_append]
    omega

/-- A nontrivial proper divisor forces at least one shifted query. -/
theorem Anchored.one_test (ax : Axis) (ok : Anchored r n) {d : Nat}
    (size : span r.c.drift = d) (drift : r.c.drift = ax.vector d) (long : 1 < d) :
    ax.extent r.box / d ≤ n := by
  obtain ⟨_,_,_,a⟩ := ok
  obtain ⟨k,hk,_⟩ := a.required size (Nat.zero_lt_one) long (Nat.one_dvd d)
  have used := List.length_pos_of_mem hk
  rw [List.length_map] at used
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ used) (a.cells ax drift (by omega))

/-- If two proper divisors have full lcm, at least two distinct offsets
are needed even when a common singleton is available for free. -/
theorem Anchored.two_tests (ax : Axis) (ok : Anchored r n) {d h j : Nat}
    (size : span r.c.drift = d) (drift : r.c.drift = ax.vector d)
    (h₀ : 0 < h) (h₁ : h < d) (h₂ : h ∣ d) (j₀ : 0 < j) (j₁ : j < d) (j₂ : j ∣ d)
    (joint : ∀ k : Nat, h ∣ k → j ∣ k → d ∣ k) :
    2 * (ax.extent r.box / d) ≤ n := by
  obtain ⟨_,_,tests,a⟩ := ok
  obtain ⟨x,hx,xp,xs,xd⟩ := a.required size h₀ h₁ h₂
  obtain ⟨y,hy,_,_,yd⟩ := a.required size j₀ j₁ j₂
  have ne : x ≠ y := by
    rintro rfl
    have := Nat.le_of_dvd xp (joint _ xd yd)
    omega
  have ntests : 2 ≤ tests.length := by
    have pos := List.length_pos_of_mem ((List.mem_erase_of_ne ne).mpr hx)
    rw [List.length_erase_of_mem hy,List.length_map] at pos
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ ntests) (a.cells ax drift (by omega))

end AtlasFrontier.NextLength
