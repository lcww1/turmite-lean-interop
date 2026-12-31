module

public import TurmiteInterop.CornerCertificate
public import TurmiteInterop.CornerLifetime

/-! A frontier certificate for a whole interval. A list of sites is
checked for presence only at the left endpoint and for coverage only
at the right endpoint. The counts at these times need not agree. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
open SparseReplay
set_option autoImplicit false

/-- Two observed transitions determine the entire lifetime of a site in
one order, even outside the interval that was inspected. The entry is
included and the loss is excluded. -/
theorem Extreme.lifetime_iff {w : Word} {sx sy : Bool} {z : Cell} {a b : Nat}
    (first : Extreme sx sy (Reached w a) z)
    (before : ¬ Extreme sx sy (Reached w (a-1)) z)
    (last : Extreme sx sy (Reached w (b-1)) z)
    (after : ¬ Extreme sx sy (Reached w b) z) (s : Nat) :
    Extreme sx sy (Reached w s) z ↔ a ≤ s ∧ s < b := by
  constructor
  · intro current
    exact ⟨Nat.le_of_not_lt fun lt => before (current.between first (by omega) (by omega)),
      Nat.lt_of_not_ge fun ge => after (last.between current (by omega) ge)⟩
  · rintro ⟨lo,hi⟩
    exact first.between last lo (by omega)

/-- The list represents the frontier. Its order and multiplicities are immaterial. -/
structure Boundary (sx sy : Bool) (P : Cell → Prop) (xs : List Cell) : Prop where
  seen : ∀ x ∈ xs, P x
  separate : ∀ x ∈ xs, ∀ y ∈ xs, Beyond sx sy x y → x = y
  covers : ∀ z, P z → ∃ x ∈ xs, Beyond sx sy z x

namespace Boundary
variable {sx sy : Bool} {P Q R : Cell → Prop} {xs : List Cell} {z : Cell}
variable {w : Word} {t u : Nat}

theorem exact_iff (b : Boundary sx sy P xs) :
    Extreme sx sy P z ↔ z ∈ xs := by
  constructor
  · intro e
    obtain ⟨x,h,big⟩ := b.covers _ e.1
    exact e.2 x (b.seen _ h) big ▸ h
  · intro h
    refine ⟨b.seen z h,?_⟩
    intro y p big
    obtain ⟨x,hx,more⟩ := b.covers y p
    have same := b.separate _ h _ hx (big.chain more)
    subst x
    exact more.unique big

/-- No information about the intervening dynamics is required. -/
theorem between (left : Boundary sx sy P xs) (right : Boundary sx sy R xs)
    (lo : ∀ x, P x → Q x) (hi : ∀ x, Q x → R x) : Boundary sx sy Q xs :=
  ⟨fun x h => lo _ (left.seen x h), left.separate, fun x h => right.covers x (hi x h)⟩

/-- Update a frontier for the insertion of a single point. If the landing
is uncovered, it may enter without removing any point. -/
def insert (sx sy : Bool) (xs : List Cell) (p : Cell) : List Cell :=
  if xs.any fun a => decide (Beyond sx sy p a) then xs
  else p :: xs.filter (fun a => !decide (Beyond sx sy a p))

theorem add (b : Boundary sx sy P xs) (p : Cell)
    (added : ∀ z, Q z ↔ P z ∨ z = p) :
    Boundary sx sy Q (insert sx sy xs p) := by
  have keep (x : Cell) (h : x ∈ xs) := (added x).mpr (Or.inl (b.seen x h))
  unfold insert
  split
  next h =>
    obtain ⟨a,m,big⟩ := List.any_eq_true.mp h
    refine ⟨keep,b.separate,?_⟩
    intro z q
    rcases (added z).mp q with past|rfl
    · exact b.covers z past
    · exact ⟨a,m,of_decide_eq_true big⟩
  next h =>
    have clear (x : Cell) (hx : x ∈ xs) (cov : Beyond sx sy p x) : False :=
      h (List.any_eq_true.mpr ⟨x,hx,decide_eq_true cov⟩)
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|old
      · exact (added _).mpr (Or.inr rfl)
      · exact keep _ (List.mem_filter.mp old).1
    · intro x hx y hy
      simp at hx hy
      rcases hx with rfl|⟨hx,ax⟩ <;> rcases hy with rfl|⟨hy,ay⟩
      · exact fun _ => rfl
      · exact fun over => False.elim (clear _ hy over)
      · exact fun over => False.elim (ax over)
      · exact b.separate x hx y hy
    · intro z hz
      rcases (added z).mp hz with old|rfl
      · obtain ⟨x,m,over⟩ := b.covers z old
        by_cases gone : Beyond sx sy x p
        · exact ⟨p,List.mem_cons_self,over.chain gone⟩
        · exact ⟨x,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨m,by simp [gone]⟩),over⟩
      · exact ⟨_,List.mem_cons_self,Int.le_refl _,Int.le_refl _⟩

theorem step (b : Boundary sx sy (Reached w t) xs) :
    Boundary sx sy (Reached w (t+1)) (insert sx sy xs (pos w blank (t+1))) := by
  apply b.add
  intro z
  constructor
  · rintro ⟨i,le,hit⟩
    by_cases past : i ≤ t
    · exact Or.inl ⟨i,past,hit⟩
    · rw [show i = t+1 by omega] at hit
      exact Or.inr hit.symm
  · rintro (⟨i,le,hit⟩|rfl)
    · exact ⟨i,by omega,hit⟩
    · exact ⟨_,Nat.le_refl _,rfl⟩

/-- Only the positions are used, never the counts stored in a marks table. -/
def marks (xs : List Cell) : Marks := xs.map fun x => (x,0)

def lower (xs : List Cell) (sx sy : Bool) (a : State) :=
  xs.all fun z =>
    decide (z = (0,0) ∨ z = a.cell ∨ a.symbols z ≠ 0) &&
    xs.all fun y => decide (Beyond sx sy z y → z = y)

def upper (xs : List Cell) (sx sy : Bool) (f : Replay.Frame) (b : Snapshot) :=
  (marks xs).covers sx sy (0,0) && (marks xs).covers sx sy b.cell &&
    (marks xs).tiles sx sy f b.board

theorem interval {f : Replay.Frame} {b : Snapshot}
    (mix : ∃ i, i < w.turns.length ∧ letter w 0 ≠ letter w i)
    (early : lower xs sx sy (walk w blank t) = true)
    (late : walk w blank u = SparseReplay.decode f b)
    (check : upper xs sx sy f b = true)
    (s : Nat) (lo : t ≤ s) (hi : s ≤ u) :
    Boundary sx sy (Reached w s) xs := by
  simp only [lower,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at early
  simp only [upper,Bool.and_eq_true] at check
  refine ⟨?_,fun z hz => (early z hz).2,?_⟩
  · intro z h
    obtain ⟨j,le,pos⟩ := visible_reached (w := w) (T := t) (z := z) (early z h).1
    exact ⟨j,Nat.le_trans le lo,pos⟩
  · rintro z ⟨j,le,hit⟩
    obtain ⟨y,vis,over⟩ := ((beyond_closed sx sy z).history_iff mix u).mp
      ⟨z,⟨j,Nat.le_trans le hi,hit⟩,Int.le_refl _,Int.le_refl _⟩
    rw [late] at vis
    have cov : ∃ p ∈ marks xs, Beyond sx sy y p.1 := by
      rcases vis with rfl|rfl|nz
      · exact Marks.beyond_of_cover _ _ _ _ check.1.1
      · exact Marks.beyond_of_cover _ _ _ _ check.1.2
      · exact Marks.tiled _ _ _ _ _ check.2 _ nz
    obtain ⟨p,m,big⟩ := cov
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    exact ⟨x,h,over.chain big⟩

end Boundary
end TurmiteInterop.Itinerary.Corner
