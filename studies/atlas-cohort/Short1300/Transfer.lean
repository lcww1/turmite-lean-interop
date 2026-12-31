import Short1300.Mask

/-! Spatial symmetries of a translating blank walk. A shift preserves
visit multiplicities, allowed phases or forced sites sufficiently far
downstream exactly when it does so on the full-drift quotient. -/
namespace AtlasFrontier.Short1300.Mask
open TurmiteInterop TurmiteInterop.Itinerary Short508.Sections Short700.Packets
set_option autoImplicit false

/-- Both horizontal components point downstream. The shift may have a
transverse component. No coprimality is needed. -/
def Down (v g : Cell) := (0 < v.1 ∧ 0 < g.1) ∨ (v.1 < 0 ∧ g.1 < 0)

variable {w : Word} {g v : Cell} {n m : Nat} {p : Plan w blank}

theorem Down.high (h : Down v g) (b : Nat) :
    ∃ N, ∀ z, beyond g N z → (b:Int) ≤ copyIndex v z := by
  rcases h with ⟨pv,pg⟩|⟨pv,pg⟩
  · refine ⟨((b:Int)*v.1).toNat,fun z hz => ?_⟩
    simp only [beyond,show ¬ g.1 < 0 by omega,ite_false] at hz
    simp only [copyIndex,show ¬ v.1 = 0 by omega,ite_false,Int.le_ediv_iff_mul_le pv]
    omega
  refine ⟨(-((b:Int)*v.1)).toNat,fun z hz => ?_⟩
  simp only [beyond,pg,ite_true] at hz
  simp only [copyIndex,show ¬ v.1 = 0 by omega,ite_false]
  have a : z.1 / -v.1 ≤ -(b:Int) := by
    rw [Int.ediv_le_iff_le_mul (by omega : 0 < -v.1),Int.neg_mul_neg]
    omega
  rw [Int.ediv_neg] at a
  omega

theorem Down.translate (h : Down v g) (z : Cell) (N : Nat) :
    ∃ k, beyond g N (shift (scale v k) z) := by
  rcases h with ⟨pv,pg⟩|⟨pv,pg⟩
  · let k := N+(-z.1).toNat
    refine ⟨k,?_⟩
    have a := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ v.1) (Int.natCast_nonneg k)
    simp only [beyond,show ¬ g.1 < 0 by omega,ite_false,shift,scale]
    simp only [Int.mul_one] at a
    dsimp [k] at *
    omega
  let k := N+z.1.toNat
  refine ⟨k,?_⟩
  have a := Int.mul_le_mul_of_nonneg_left (by omega : v.1 ≤ -1) (Int.natCast_nonneg k)
  simp only [beyond,pg,ite_true,shift,scale]
  simp only [Int.mul_neg,Int.mul_one] at a
  dsimp [k] at *
  omega

def Seen (w : Word) (z : Cell) (j : Nat) :=
  ∃ t, pos w blank t = z ∧ rank (pos w blank) z t = j

def VisitPeriod (w : Word) (g : Cell) (n : Nat) :=
  ∃ N, ∀ z, beyond g N z → ∀ j, Seen w z j ↔ Seen w (move g n z) j

def amount (p : Plan w blank) (z : Cell) :=
  p.keys.count (driftKey p.v z)

def choices (p : Plan w blank) (z : Cell) :=
  Short19.phases w (amount p z) 0

def forced (p : Plan w blank) (z : Cell) := ∀ a ∈ choices p z, a = 0

private theorem upper (f : Nat → Int) (t : Nat) :
    ∃ B : Nat, ∀ i, i < t → f i < (B:Int) := by
  induction t with
  | zero => exact ⟨0,fun _ i => by omega⟩
  | succ t ih =>
    obtain ⟨B,hb⟩ := ih
    refine ⟨B+(f t).toNat+1,fun i hi => ?_⟩
    by_cases e : i = t
    · subst i; omega
    have := hb i (by omega)
    omega

/-- Every late address, including a cell never visited by the ant. -/
theorem eventual (p : Plan w blank) (h : Down p.v g) :
    ∃ N, ∀ z, beyond g N z →
      (∀ j, Seen w z j ↔ j < amount p z) ∧
      (∀ a, Available w z a ↔ a ∈ choices p z) ∧
      (Fixed w z ↔ forced p z) := by
  obtain ⟨C,M,ready⟩ := exists_ready p
  obtain ⟨B,past⟩ := upper (fun u => copyIndex p.v (pos w blank u)) p.N
  obtain ⟨N,high⟩ := h.high (C+B)
  refine ⟨N,fun z hz => ?_⟩
  have far := high z hz
  suffices pair : (∀ j, Seen w z j ↔ j < amount p z) ∧
      (∀ a, Available w z a ↔ a ∈ choices p z) from
    ⟨pair.1,pair.2,by simp only [fixed_iff,forced,pair.2]⟩
  by_cases mem : driftKey p.v z ∈ p.keys
  · let i := (copyIndex p.v z-C).toNat
    have recover : site p C i (driftKey p.v z) = z := rebuild (by unfold i;omega)
    constructor
    · intro j
      have a := ready.frequency mem i j
      rw [recover] at a
      exact a
    intro a
    have b := ready.phases mem i a
    rw [recover] at b
    rw [available_iff]
    exact b.symm
  have empty : amount p z = 0 := List.count_eq_zero_of_not_mem mem
  have never (u : Nat) : pos w blank u ≠ z := by
    intro hit
    by_cases pre : u < p.N
    · have a : copyIndex p.v (pos w blank u) < (B:Int) := past u pre
      rw [hit] at a
      omega
    exact mem ((p.mem_keys (Nat.le_of_not_lt pre)).mpr
      ⟨u,Nat.le_refl u,Nat.lt_add_of_pos_right p.positive,by rw [hit]⟩)
  constructor
  · intro j
    rw [empty]
    exact ⟨fun ⟨t,hit,_⟩ => (never t hit).elim,fun no => by omega⟩
  intro a
  rw [choices,empty]
  simp [available_iff,Fits,never,Short19.phases]

/-- Any site predicate computed from the multiplicity table can be
checked for translation symmetry on the quotient. -/
theorem transfer {F : Cell → Prop} {L : Nat → Prop}
    (p : Plan w blank) (h : Down p.v g)
    (event : ∃ K, ∀ z, beyond g K z → (F z ↔ L (amount p z))) (n : Nat) :
    (∃ N, ∀ z, beyond g N z → (F z ↔ F (move g n z))) ↔
    ∀ z, L (amount p z) ↔ L (amount p (move g n z)) := by
  obtain ⟨K,stable⟩ := event
  constructor
  · rintro ⟨N,symmetry⟩ z
    obtain ⟨k,high⟩ := h.translate z (N+K)
    let y := shift (scale p.v k) z
    have farN : beyond g N y := by
      by_cases neg : g.1 < 0 <;> simp [beyond,y,neg] at high ⊢ <;> omega
    have farK : beyond g K y := by
      by_cases neg : g.1 < 0 <;> simp [beyond,y,neg] at high ⊢ <;> omega
    have a := (stable _ farK).symm.trans ((symmetry _ farN).trans (stable _ (beyond_move farK n)))
    have e : move g n y = shift (scale p.v k) (move g n z) := by
      simp only [move,y,shift,Prod.mk.injEq]
      constructor <;> omega
    rw [e] at a
    simpa only [amount,y,driftKey_shift p.moves] using a
  exact fun ok => ⟨K,fun z hz =>
    (stable z hz).trans ((ok z).trans (stable _ (beyond_move hz n)).symm)⟩

theorem period_iff (p : Plan w blank) (h : Down p.v g) (n : Nat) :
    Period w g n ↔ ∀ z, forced p z ↔ forced p (move g n z) := by
  obtain ⟨K,ok⟩ := eventual p h
  exact transfer (F:=Fixed w) (L:=fun i => ∀ a ∈ Short19.phases w i 0, a = 0)
    p h ⟨K,fun z hz => (ok z hz).2.2⟩ n

theorem palette_iff (p : Plan w blank) (h : Down p.v g) (n : Nat) :
    PalettePeriod w g n ↔
      ∀ z a, a ∈ choices p z ↔ a ∈ choices p (move g n z) := by
  obtain ⟨K,ok⟩ := eventual p h
  constructor
  · rintro ⟨N,symmetry⟩ z a
    exact (transfer (F:=fun y => Available w y a) (L:=fun i => a ∈ Short19.phases w i 0)
      p h ⟨K,fun y hy => (ok y hy).2.1 a⟩ n).mp ⟨N,fun y hy => symmetry y hy a⟩ z
  intro all
  exact ⟨K,fun z hz a => ((ok _ hz).2.1 a).trans
    ((all z a).trans ((ok _ (beyond_move hz n)).2.1 a).symm)⟩

theorem visits_iff (p : Plan w blank) (h : Down p.v g) (n : Nat) :
    VisitPeriod w g n ↔ ∀ z, amount p z = amount p (move g n z) := by
  obtain ⟨K,ok⟩ := eventual p h
  constructor
  · rintro ⟨N,symmetry⟩ z
    have same (j : Nat) : j < amount p z ↔ j < amount p (move g n z) :=
      (transfer (F:=fun y => Seen w y j) (L:=fun i => j < i)
        p h ⟨K,fun y hy => (ok y hy).1 j⟩ n).mp ⟨N,fun y hy => symmetry y hy j⟩ z
    have := same (amount p z)
    have := same (amount p (move g n z))
    omega
  intro all
  refine ⟨K,fun z hz j => ?_⟩
  rw [(ok _ hz).1,(ok _ (beyond_move hz n)).1,all z]

theorem visits_palette (p : Plan w blank) (h : Down p.v g) (n : Nat)
    (visits : VisitPeriod w g n) : PalettePeriod w g n := by
  rw [palette_iff p h]
  rw [visits_iff p h] at visits
  intro z a
  rw [choices,choices,visits z]

/-- An equality of rows, including the possibility of two absent
keys, is enough to identify the multiplicities. -/
theorem counts_equal {t : Table} (c : Census p t) {k l : Cell}
    (same : ∀ j, (k,j) ∈ t ↔ (l,j) ∈ t) : p.keys.count k = p.keys.count l := by
  by_cases kl : k ∈ p.keys
  · obtain ⟨⟨a,j⟩,mem,eq⟩ := c.row kl
    change a = k at eq
    subst a
    exact (c.count mem).trans (c.count ((same j).mp mem)).symm
  have no : l ∉ p.keys := by
    intro h
    obtain ⟨⟨a,j⟩,mem,eq⟩ := c.row h
    change a = l at eq
    subst a
    exact kl (c.present ((same j).mpr mem))
  rw [List.count_eq_zero_of_not_mem kl,List.count_eq_zero_of_not_mem no]

theorem whole (p : Plan w blank) (h : Down p.v g) (full : scale g m = p.v)
    (d : m ∣ n) : VisitPeriod w g n := by
  obtain ⟨k,rfl⟩ := d
  rw [visits_iff p h]
  intro z
  have eq : scale g (m*k) = scale p.v k := by
    rw [← full]
    simp only [scale,Prod.mk.injEq,Int.natCast_mul]
    rw [Int.mul_comm (m:Int) (k:Int),Int.mul_assoc,Int.mul_assoc]
    exact ⟨rfl,rfl⟩
  simp only [amount,move,eq,driftKey_shift p.moves]

end AtlasFrontier.Short1300.Mask
