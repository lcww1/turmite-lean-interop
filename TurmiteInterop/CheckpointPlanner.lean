module

public import TurmiteInterop.CheckpointAccounting

/-! Optimal one-patch layouts by a single right-to-left pass. -/
@[expose] public section
namespace TurmiteInterop.CheckpointReplay
set_option autoImplicit false

/-- Keep the two scores with the layout to avoid rescanning the tail. -/
structure Choice where
  bits : List Bool
  values : Nat
  relative : Nat
  deriving Repr

namespace Choice

def add (p : Choice) (c : Nat × Nat) (full : Bool) : Choice :=
  ⟨full :: p.bits, (if full then c.2 else c.1) + p.values,
    (if full then 0 else 1) + p.relative⟩

def beats (p : Choice) (v r : Nat) : Prop :=
  p.values ≤ v ∧ (p.values = v → p.relative ≤ r)

def prefer (p q : Choice) : Choice :=
  if p.values < q.values ∨ (p.values = q.values ∧ p.relative ≤ q.relative) then p else q

/-- First component is unrestricted. The second requires a full first
checkpoint on nonempty input. Both choices obey the one-patch policy. -/
def plans : List (Nat × Nat) → Choice × Choice
  | [] => (⟨[],0,0⟩,⟨[],0,0⟩)
  | c::cs =>
    let (free,forced) := plans cs
    let f := free.add c true
    (if cs.isEmpty then f else f.prefer (forced.add c false), f)

structure Exact (cs : List (Nat × Nat)) (p : Choice) : Prop where
  legal : Legal p.bits
  length : p.bits.length = cs.length
  values : p.values = charge cs p.bits
  relative : p.relative = patches p.bits

structure Best (cs : List (Nat × Nat)) (p : Choice) (forced : Bool) : Prop extends Exact cs p where
  head : forced = true → p.bits.head? = some true
  least : ∀ ys, Legal ys → ys.length = cs.length → (forced = true → ys.head? = some true) →
    p.beats (charge cs ys) (patches ys)

private theorem cons_charge (c : Nat × Nat) (cs : List (Nat × Nat)) (b : Bool) (ys : List Bool) :
    charge (c::cs) (b::ys) = (if b then c.2 else c.1) + charge cs ys := rfl

private theorem cons_patches (b : Bool) (ys : List Bool) :
    patches (b::ys) = (if b then 0 else 1) + patches ys := by
  cases b <;> simp [patches,Nat.add_comm]

private theorem extend {cs : List (Nat × Nat)} {p : Choice} (e : Exact cs p)
    (c : Nat × Nat) (b : Bool) (valid : Legal (b :: p.bits)) :
    Exact (c::cs) (p.add c b) :=
  ⟨valid,congrArg Nat.succ e.length,by simp only [add,cons_charge,e.values],
    by simp only [add,cons_patches,e.relative]⟩

private theorem lift_beats {cs : List (Nat × Nat)} {ys : List Bool} {p : Choice}
    (h : p.beats (charge cs ys) (patches ys)) (c : Nat × Nat) (b : Bool) :
    (p.add c b).beats (charge (c::cs) (b::ys)) (patches (b::ys)) := by
  simp only [add,beats,cons_charge,cons_patches] at *
  omega

private theorem left {p q : Choice} {v r : Nat} (h : p.beats v r) :
    (p.prefer q).beats v r := by
  unfold prefer
  split <;> unfold beats at * <;> omega

private theorem right {p q : Choice} {v r : Nat} (h : q.beats v r) :
    (p.prefer q).beats v r := by
  unfold prefer
  split <;> unfold beats at * <;> omega

private theorem force {cs : List (Nat × Nat)} {p : Choice} (h : Best cs p false)
    (c : Nat × Nat) : Best (c::cs) (p.add c true) true := by
  refine ⟨extend h.toExact c true (.full h.legal),fun _ => rfl,?_⟩
  intro ys legal len first
  cases legal with
  | nil => simp at len
  | full tail => exact lift_beats (h.least _ tail (Nat.succ.inj len) (by simp)) c true
  | pair => simp at first

theorem plans_best (cs : List (Nat × Nat)) :
    Best cs (plans cs).1 false ∧ (cs ≠ [] → Best cs (plans cs).2 true) := by
  induction cs with
  | nil =>
    refine ⟨⟨⟨.nil,rfl,rfl,rfl⟩,by simp,?_⟩,by simp⟩
    intro ys _ len _
    simp at len
    subst ys
    exact ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩
  | cons c cs ih =>
    have f := force ih.1 c
    rw [plans]
    refine ⟨?_,fun _ => f⟩
    by_cases z : cs = []
    · subst cs
      refine ⟨f.toExact,by simp,?_⟩
      intro ys legal len _
      apply f.least ys legal len
      cases legal <;> simp_all
    · have k := ih.2 z
      have head := k.head rfl
      have ok : Legal (false :: (plans cs).2.bits) := by
        have law := k.legal
        generalize (plans cs).2.bits = bs at head law ⊢
        cases law with
        | full tail => exact .pair tail
        | nil | pair => simp at head
      have g := extend k.toExact c false ok
      have h : cs.isEmpty ≠ true := by cases cs <;> simp_all
      simp only [ite_eq_right h]
      refine ⟨?_,by simp,?_⟩
      · unfold prefer
        split
        · exact f.toExact
        · exact g
      intro ys legal len _
      cases legal with
      | nil => simp at len
      | full tail => exact left (f.least _ (.full tail) len (by simp))
      | pair tail =>
        exact right (lift_beats (k.least _ (.full tail) (Nat.succ.inj len) (by simp)) c false)

end Choice

def plan (cs : List (Nat × Nat)) := (Choice.plans cs).1

theorem plan_best (cs : List (Nat × Nat)) : Choice.Best cs (plan cs) false :=
  (Choice.plans_best cs).1

end TurmiteInterop.CheckpointReplay
