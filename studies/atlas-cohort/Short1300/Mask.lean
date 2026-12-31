import Short700.Packets

/-! When must the initial phase of a cell be zero on every valid board
that follows the blank walk? A visit table and a cut beyond the transient
suffice, including a proof that omitted cells are free. We also give a
criterion for the least shift preserving the set of forced cells. -/
namespace AtlasFrontier.Short1300.Mask
open TurmiteInterop TurmiteInterop.Itinerary Short508.Sections Short700.Packets
set_option autoImplicit false

def Fixed (w : Word) (z : Cell) : Prop :=
  ∀ b, Valid w b → Follows w blank b → b.symbols z = 0

def Available (w : Word) (z : Cell) (a : Nat) : Prop :=
  ∃ b, Valid w b ∧ Follows w blank b ∧ b.symbols z = a

theorem available_iff (w : Word) (z : Cell) (a : Nat) :
    Available w z a ↔ Fits w blank z a := by
  constructor
  · rintro ⟨b,ok,path,rfl⟩
    exact (follows_iff (s:=blank) ok (congrFun path.2 0) path.1).mp path z
  intro fits
  let b : State := {blank with symbols := fun p => if p = z then a else 0}
  have law (p : Cell) : Fits w blank p (b.symbols p) := by
    by_cases eq : p = z
    · subst p
      simpa [b] using fits
    · simpa [b,eq,blank] using reference (valid_blank w) p
  have ok : Valid w b := fun p => (law p).1
  exact ⟨b,ok,(follows_iff (s:=blank) ok rfl rfl).mpr law,by simp [b]⟩

theorem fixed_iff (w : Word) (z : Cell) :
    Fixed w z ↔ ∀ a, Available w z a → a = 0 := by
  constructor
  · rintro h a ⟨b,ok,path,rfl⟩
    exact h b ok path
  intro only b ok path
  exact only _ ⟨b,ok,path,rfl⟩

def marked (m : Nat) (t : Table) := (t.filter fun r => decide (m ≤ r.2)).map Prod.fst

variable {w : Word} {p : Plan w blank} {t : Table} {C M m : Nat}

theorem marked_iff (k : Cell) :
    k ∈ marked m t ↔ ∃ n, (k,n) ∈ t ∧ m ≤ n := by
  simp only [marked,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨y,n⟩,⟨mem,h⟩,rfl⟩
    exact ⟨n,mem,h⟩
  rintro ⟨n,mem,h⟩
  exact ⟨(k,n),⟨mem,h⟩,rfl⟩

def Permits (w : Word) (t : Table) (k : Cell) (a : Nat) :=
  a < w.turns.length ∧ ∀ n, (k,n) ∈ t → a ∈ Short19.phases w n 0

/-- Complete phase sets, including cells whose keys are absent from the table. -/
theorem phases_at (c : Census p t) (ready : Ready p C M)
    (past : ∀ u, u < p.N → copyIndex p.v (pos w blank u) < (C : Int))
    (z : Cell) (hz : (C : Int) ≤ copyIndex p.v z) (a : Nat) :
    Available w z a ↔ Permits w t (driftKey p.v z) a := by
  let i := (copyIndex p.v z-C).toNat
  have recover : site p C i (driftKey p.v z) = z := rebuild (by unfold i; omega)
  have atRow (n : Nat) (hr : (driftKey p.v z,n) ∈ t) :
      a ∈ Short19.phases w n 0 ↔ Fits w blank z a := by
    have h : a ∈ options w (driftKey p.v z,n) ↔
        Fits w blank (site p C i (driftKey p.v z)) a := by
      rw [← ready.phases (c.present hr),c.count hr]
      rfl
    rw [recover] at h
    exact h
  rw [available_iff]
  constructor
  · exact fun h => ⟨h.1,fun n hr => (atRow n hr).mpr h⟩
  rintro ⟨valid,ok⟩
  refine ⟨valid,fun u hit => ?_⟩
  by_cases old : u < p.N
  · have pre := past u old
    rw [hit] at pre
    omega
  have key : driftKey p.v z ∈ p.keys :=
    (p.mem_keys (Nat.le_of_not_lt old)).mpr
      ⟨u,Nat.le_refl u,Nat.lt_add_of_pos_right p.positive,by rw [hit]⟩
  obtain ⟨⟨k,n⟩,hr,eq⟩ := c.row key
  change k = _ at eq
  subst k
  exact ((atRow n hr).mp (ok n hr)).2 u hit

/-- Compute the complete forced set past a column cut. Only the rows
of the census require a threshold test. An absent key cannot be forced. -/
theorem lookup (c : Census p t) (ready : Ready p C M)
    (letters : 1 < w.turns.length)
    (past : ∀ u, u < p.N → copyIndex p.v (pos w blank u) < (C : Int))
    (threshold : ∀ r ∈ t, (∀ a ∈ options w r, a = 0) ↔ m ≤ r.2)
    (z : Cell) (hz : (C : Int) ≤ copyIndex p.v z) :
    Fixed w z ↔ driftKey p.v z ∈ marked m t := by
  rw [fixed_iff,marked_iff]
  have actual := phases_at c ready past z hz
  constructor
  · intro only
    by_cases key : driftKey p.v z ∈ p.keys
    · obtain ⟨⟨k,n⟩,hr,eq⟩ := c.row key
      change k = _ at eq
      subst k
      refine ⟨n,hr,(threshold _ hr).mp (fun a good => only a ((actual a).mpr ?_))⟩
      have fits : Fits w blank (site p C 0 (driftKey p.v z)) a := by
        rw [← ready.phases (c.present hr),c.count hr]
        exact good
      refine ⟨fits.1,fun j hj => ?_⟩
      have eq : n = j := (c.count hr).symm.trans (c.count hj)
      subst j
      exact good
    have free : Available w z 1 := (actual 1).mpr
      ⟨letters,fun _ hr => (key (c.present hr)).elim⟩
    exact (by decide : (1:Nat) ≠ 0) (only 1 free) |>.elim
  rintro ⟨n,hr,hn⟩ a ok
  exact (threshold _ hr).mpr hn a (((actual a).mp ok).2 n hr)

/-- A positive or negative horizontal component determines the downstream
half-plane. A vertical drift can be handled by exchanging the axes. -/
def beyond (g : Cell) (N : Nat) (z : Cell) : Prop :=
  if g.1 < 0 then z.1 ≤ -(N : Int) else (N : Int) ≤ z.1

def move (g : Cell) (n : Nat) (z : Cell) := shift (scale g n) z

def Period (w : Word) (g : Cell) (n : Nat) : Prop :=
  ∃ N, ∀ z, beyond g N z → (Fixed w z ↔ Fixed w (move g n z))

def PalettePeriod (w : Word) (g : Cell) (n : Nat) : Prop :=
  ∃ N, ∀ z, beyond g N z → ∀ a, Available w z a ↔ Available w (move g n z) a

variable {g : Cell} {n : Nat}

theorem PalettePeriod.forced (h : PalettePeriod w g n) : Period w g n := by
  obtain ⟨N,ok⟩ := h
  refine ⟨N,fun z hz => ?_⟩
  simp only [fixed_iff,ok z hz]


theorem beyond_move {z : Cell} {N : Nat} (late : beyond g N z) (k : Nat) :
    beyond g N (move g k z) := by
  simp only [beyond,move,shift,scale] at *
  split at late
  · next h =>
    rw [ite_eq_left h]
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (Int.le_of_lt h)
    omega
  · next h =>
    rw [ite_eq_right h]
    have := Int.mul_nonneg (Int.natCast_nonneg k) (Int.le_of_not_gt h)
    omega

/-- A symmetry of the table, including multiplicities, preserves all
possible initial symbols on the downstream half-plane. -/
theorem palette (c : Census p t) (ready : Ready p C M)
    (past : ∀ u, u < p.N → copyIndex p.v (pos w blank u) < (C : Int))
    (N : Nat) (high : ∀ z, beyond g N z → (C:Int) ≤ copyIndex p.v z)
    (same : ∀ z j, (driftKey p.v z,j) ∈ t ↔ (driftKey p.v (move g n z),j) ∈ t) :
    PalettePeriod w g n := by
  refine ⟨N,fun z hz a => ?_⟩
  rw [phases_at c ready past z (high z hz),phases_at c ready past _ (high _ (beyond_move hz n))]
  simp only [Permits,same z]

theorem Period.multiple (h : Period w g m) (k : Nat) : Period w g (m*k) := by
  obtain ⟨N,H⟩ := h
  refine ⟨N,fun z late => ?_⟩
  induction k with
  | zero => simp [move,shift,scale]
  | succ k ih =>
    have e : move g (m*(k+1)) z = move g m (move g (m*k) z) := by
      simp [move,shift,scale,Nat.mul_succ,Int.add_mul]
      <;> omega
    rw [e]
    exact ih.trans (H _ (beyond_move late _))

/-- To show that all the periods are multiples of one shift, one
distinguishing site beyond each cut suffices. -/
theorem exact_period (h : Period w g m)
    (detect : ∀ N, ∃ z, beyond g N z ∧
      ∀ k, (Fixed w z ↔ Fixed w (move g k z)) → m ∣ k) (n : Nat) :
    Period w g n ↔ m ∣ n := by
  constructor
  · rintro ⟨N,ok⟩
    obtain ⟨z,late,test⟩ := detect N
    exact test n (ok z late)
  rintro ⟨k,rfl⟩
  exact h.multiple k

end AtlasFrontier.Short1300.Mask
