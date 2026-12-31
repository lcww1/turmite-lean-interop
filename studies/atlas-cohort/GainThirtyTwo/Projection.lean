import GainTwentyFour.Supplied

/-! Retain 31 fixed phases and six arbitrary right-turn phases as one
111-bit word. The free digits distinguish all 729 successful observation
sequences. The word carries no evidence for the pose or the blank guard. -/
namespace AtlasFrontier.GainThirtyTwo.Projection
open TurmiteInterop GainTwentyFour GainTwentyFour.Columns
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
attribute [local irreducible] walk

/-- The first cell occupies the low three bits. -/
def pack (f : Cell → Nat) : List Cell → Nat
  | [] => 0
  | z::zs => f z + 8 * pack f zs

private theorem bound {f : Cell → Nat} (lt : ∀ z, f z < 8) (xs : List Cell) :
    pack f xs < 8^xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons z zs ih =>
    rw [pack,List.length_cons,Nat.pow_succ]
    have := lt z
    omega

private theorem append (f : Cell → Nat) (xs ys : List Cell) :
    pack f (xs ++ ys) = pack f xs + 8^xs.length * pack f ys := by
  induction xs with
  | nil => simp [pack]
  | cons z zs ih =>
    rw [List.cons_append,pack,ih,pack,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 8,
      Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

private theorem injective {f g : Cell → Nat} (a : ∀ z, f z < 8) (b : ∀ z, g z < 8)
    (xs : List Cell) : pack f xs = pack g xs ↔ ∀ z ∈ xs, f z = g z := by
  induction xs with
  | nil => simp [pack]
  | cons z zs ih =>
    rw [pack,pack,List.forall_mem_cons,← ih]
    have := a z
    have := b z
    omega

/-- The sample comes first, then the six cells in descending row order. -/
def stamp (s : State) := pack s.symbols tests

def rights : Nat → Nat → Bool
  | 0, q => decide (q = 0)
  | n+1, q => decide (right (q%8)) && rights n (q/8)

def acceptsWord (q : Nat) : Bool :=
  decide (q % 8^31 = pack digit sample) && rights 6 (q / 8^31)

private theorem suffix {f : Cell → Nat} (lt : ∀ z, f z < 8) (xs : List Cell) :
    rights xs.length (pack f xs) = true ↔ ∀ z ∈ xs, right (f z) := by
  induction xs with
  | nil => simp [pack,rights]
  | cons z zs ih =>
    rw [List.length_cons,pack,rights,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lt z),
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (lt z),Nat.zero_add,
      Bool.and_eq_true,decide_eq_true_eq,ih,List.forall_mem_cons]

variable {s : State}

theorem width (lt : ∀ z, s.symbols z < 8) : stamp s < 2^111 := by
  have h := bound lt tests
  rw [count.2] at h
  exact h

theorem accepted_iff (lt : ∀ z, s.symbols z < 8) :
    acceptsWord (stamp s) = true ↔ Digits s ∧ Right s := by
  have low := bound lt sample
  rw [size.2.1] at low
  have high := suffix lt stripe
  rw [show stripe.length = 6 by decide] at high
  rw [acceptsWord,stamp,tests,append,size.2.1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt low,Nat.zero_add,Bool.and_eq_true,
    decide_eq_true_eq,high,injective (g := digit) lt (fun _ => Nat.mod_lt _ (by decide))]
  rfl

private theorem small (v : Valid w s) (z : Cell) : s.symbols z < 8 :=
  Nat.lt_trans (v z) (by decide)

/-- With validity, pose and clear region supplied, this single integer
comparison decides the entrance 62 moves later. -/
theorem entrance (v : Valid w s) (early : Early s) :
    acceptsWord (stamp s) = true ↔ Target (walk w s 62) :=
  (accepted_iff (small v)).trans (target_iff early v).symm

/-- On any successful input, equality of the words is equivalent to
agreement with the representative at every future time. -/
theorem represents (c : Candidate s) (n : Fin 729) :
    stamp s = stamp (family n) ↔ Represents s n := by
  have d := candidate n
  rw [stamp,stamp,injective (small c.valid) (small d.valid)]
  constructor
  · intro agree i
    refine ⟨(c.same d i).1,?_⟩
    exact (c.agree_iff d).mpr (fun z hz => agree z (List.mem_append_right _ hz)) i
  intro h z hz
  rcases List.mem_append.mp hz with mem|mem
  · exact (((target_iff c.early c.valid).mp c.hit).1 z mem).trans
      (((target_iff d.early d.valid).mp d.hit).1 z mem).symm
  exact (c.agree_iff d).mp (fun i => (h i).2) z mem

theorem unique (c : Candidate s) :
    ∃ n, stamp s = stamp (family n) ∧ ∀ m, stamp s = stamp (family m) → m = n := by
  obtain ⟨n,h,one⟩ := c.representative
  exact ⟨n,(represents c n).mpr h,fun m eq => one m ((represents c m).mp eq)⟩

def observed : Nat := 0x36db6912e5889646471ac438d821

theorem proposed : stamp Supplied.proposed = observed :=
  ((represents Supplied.candidate_ok 364).mpr Supplied.trace).trans (by decide +kernel)

theorem positive : acceptsWord observed = true := by decide +kernel

end AtlasFrontier.GainThirtyTwo.Projection
