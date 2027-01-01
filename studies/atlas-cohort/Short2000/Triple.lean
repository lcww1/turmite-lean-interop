import Short1600.Ladder

/-! Two ways to rule out three strict spatial reductions. Sparse tests
can disprove every proper divisor at the top, or every possible period
at the bottom. All four periods use the same unit of length. -/
namespace AtlasFrontier.Short2000.Triple
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short1600.Spatial
set_option autoImplicit false

variable {w : Word} {g : Cell} {d a b c : Nat}

def Excluded (w : Word) (g : Cell) (d : Nat) : Prop :=
  ∀ a b c, Stages w g d a b c → a < d → b < a → c < b → False

/-- Finite arithmetic test. The middle divisor b would be greater than one. -/
def small (d : Nat) : Bool :=
  (List.range d).all fun i => !(decide (i ∣ d)) ||
    (List.range i).all fun j => !(decide (1 < j ∧ j ∣ i))

theorem small_chain (proof : small d = true) (pos : 0 < c)
    (chain : c ∣ b ∧ b ∣ a ∧ a ∣ d) (s : a < d) (t : b < a) (u : c < b) : False := by
  have test := List.all_eq_true.mp proof a (List.mem_range.mpr s)
  simp only [chain.2.2,decide_true,Bool.not_true,Bool.false_or] at test
  have no := List.all_eq_true.mp test b (List.mem_range.mpr t)
  have yes : 1 < b ∧ b ∣ a := ⟨by omega,chain.2.1⟩
  simp [yes] at no

theorem arithmetic (proof : small d = true) : Excluded w g d :=
  fun _ _ _ h => small_chain proof h.positive h.chain

/-- Each of the three strict steps costs at least a factor of two. -/
theorem size (h : Stages w g d a b c) (s : a < d) (t : b < a) (u : c < b) :
    8*c ≤ d := by
  obtain ⟨i,j,k,hi,hj,hk,_,_,rfl⟩ := h.triple s t u
  have := Nat.mul_le_mul_left c (show 2 ≤ i from hi)
  have := Nat.mul_le_mul_left (c*i) (show 2 ≤ j from hj)
  have := Nat.mul_le_mul_left (c*i*j) (show 2 ≤ k from hk)
  omega

theorem endpoint (no : ∀ n, 0 < n → 8*n ≤ d → ¬ Period w g n) : Excluded w g d :=
  fun _ _ c h s t u => no c h.positive (size h s t u) ((h.sites c).mpr (Nat.dvd_refl c))

/-- One pair of proposed counts in the quotient by the full displacement. -/
structure Probe where
  offset : Nat
  site : Cell
  before : Nat
  after : Nat

/-- The rule name is a label. The theorem uses the indicated direction,
ordered period and the verifiable count hypotheses below. -/
structure Trial where
  rule : String
  step : Cell
  span : Nat
  probes : List Probe

def Trial.check (r : Trial) : Bool :=
  (List.range r.span).all fun i => !(decide (i ∣ r.span)) ||
    r.probes.any fun q => decide (i ∣ q.offset ∧ q.before ≠ q.after)

def Trial.Observed (r : Trial) (p : Plan w blank) : Prop :=
  p.v = scale r.step r.span ∧
  ∀ q ∈ r.probes, amount p q.site = q.before ∧
    amount p (move r.step q.offset q.site) = q.after

variable {r : Trial} {p : Plan w blank}

/-- Every candidate proper divisor divides at least one measured shift.
This proof uses no proposed numerical value for the least count period. -/
theorem distinct (checked : r.check = true) (obs : r.Observed p)
    (div : a ∣ r.span) (lt : a < r.span) : ¬ Stable p r.step id a := by
  intro period
  have test := List.all_eq_true.mp checked a (List.mem_range.mpr lt)
  simp only [div,decide_true,Bool.not_true,Bool.false_or] at test
  obtain ⟨q,mem,pass⟩ := List.any_eq_true.mp test
  obtain ⟨⟨i,eq⟩,ne⟩ := of_decide_eq_true pass
  obtain ⟨x,y⟩ := obs.2 q mem
  apply ne
  rw [← x,← y,eq]
  exact period.multiple i q.site

theorem counts (checked : r.check = true) (obs : r.Observed p)
    (h : Down p.v r.step) : Excluded w r.step r.span := by
  intro a b c stages s _ _
  exact distinct checked obs stages.chain.2.2 s
    ((visits_iff p h a).mp ((stages.counts a).mpr (Nat.dvd_refl a)))



open Short508.Sections

/-- Compare visits at each location and its translate after adding
sufficiently many full drifts. This also treats a vertical drift. -/
def Along (p : Plan w blank) (g : Cell) (n : Nat) : Prop :=
  ∀ z, ∃ K : Nat, ∀ k ≥ K, ∀ j,
    Seen w (shift (scale p.v k) z) j ↔ Seen w (shift (scale p.v k) (move g n z)) j

theorem late (p : Plan w blank) (z : Cell) :
    ∃ K : Nat, ∀ k ≥ K, ∀ j, Seen w (shift (scale p.v k) z) j ↔ j < amount p z := by
  obtain ⟨C,M,ready⟩ := exists_ready p
  by_cases mem : driftKey p.v z ∈ p.keys
  · refine ⟨C+(-copyIndex p.v z).toNat,fun k hk j => ?_⟩
    let i := (copyIndex p.v z+k-C).toNat
    have recover : site p C i (driftKey p.v z) = shift (scale p.v k) z := by
      have eq : copyIndex p.v (shift (scale p.v k) z) = ↑(C+i) := by
        rw [copyIndex_shift p.moves]
        unfold i
        omega
      simpa only [driftKey_shift p.moves] using (rebuild (h:=p) eq)
    rw [← recover]
    exact ready.frequency mem i j
  have empty : amount p z = 0 := List.count_eq_zero_of_not_mem mem
  have bound (t : Nat) : ∃ K : Nat, ∀ i < t,
      copyIndex p.v (pos w blank i) < copyIndex p.v z + K := by
    induction t with
    | zero => exact ⟨0,fun _ h => by omega⟩
    | succ t ih =>
      obtain ⟨K,old⟩ := ih
      refine ⟨K+(copyIndex p.v (pos w blank t) - copyIndex p.v z).toNat+1,fun i hi => ?_⟩
      by_cases eq : i = t
      · subst i;omega
      have := old i (by omega)
      omega
  obtain ⟨K,past⟩ := bound p.N
  refine ⟨K,fun k hk j => ?_⟩
  rw [empty]
  constructor
  · rintro ⟨i,eq,_⟩
    by_cases pre : i < p.N
    · have h := past i pre
      rw [eq,copyIndex_shift p.moves] at h
      omega
    apply (mem _).elim
    apply (p.mem_keys (Nat.le_of_not_lt pre)).mpr
    exact ⟨i,Nat.le_refl i,Nat.lt_add_of_pos_right p.positive,by rw [eq,driftKey_shift p.moves]⟩
  exact fun no => by omega

theorem along_iff (p : Plan w blank) (g : Cell) (n : Nat) :
    Along p g n ↔ Stable p g id n := by
  constructor
  · intro law z
    obtain ⟨K,test⟩ := law z
    obtain ⟨L,left⟩ := late p z
    obtain ⟨R,right⟩ := late p (move g n z)
    let k := K+L+R
    have eq (j : Nat) : j < amount p z ↔ j < amount p (move g n z) :=
      (left k (by unfold k;omega) j).symm.trans
        ((test k (by unfold k;omega) j).trans (right k (by unfold k;omega) j))
    have := eq (amount p z)
    have := eq (amount p (move g n z))
    simp only [id]
    omega
  intro law z
  obtain ⟨L,left⟩ := late p z
  obtain ⟨R,right⟩ := late p (move g n z)
  refine ⟨L+R,fun k hk j => ?_⟩
  have eq : amount p z = amount p (move g n z) := law z
  rw [left k (by omega),right k (by omega),eq]

theorem along_counts (checked : r.check = true) (obs : r.Observed p)
    (div : a ∣ r.span) (lt : a < r.span) : ¬ Along p r.step a :=
  fun h => distinct checked obs div lt ((along_iff p _ _).mp h)

end AtlasFrontier.Short2000.Triple
