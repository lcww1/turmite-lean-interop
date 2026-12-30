import GapTypes.Table

/-! A translating path can leave stationary marks on both sides of its
read strip. Each side has its own oriented axes, quadrant and dominance
list. Only their common active region needs field agreement. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit
variable {a b : Diagonal} {w : Word} {T E S p m i k j r : Nat} {M N : List Cell}
    {z : Cell} {B : Panel} {H L : Int}

/-- The part of a tail certificate that concerns just one separated side. -/
structure Flank (a : Diagonal) (w : Word) (T E : Nat) (M : List Cell) : Prop where
  pos : 0 < a.u
  never : ∀ t, T ≤ t → ¬ a.idle (orbit w t).cell
  inside : ∀ t, E ≤ t → a.Q (orbit w t).cell
  boundary : a.Boundary w T M

namespace Flank
variable (c : a.Flank w T E M)
include c

theorem fixed (off : a.idle z) (lo : T ≤ S) :
    (orbit w S).symbols z = (orbit w T).symbols z := by
  induction lo with
  | refl => rfl
  | @step t ht ih =>
    have ne : z ≠ (orbit w t).cell := fun eq => c.never t ht (eq ▸ off)
    simp only [orbit,step,ite_eq_right ne,ih]

theorem necessary (lo : T ≤ S) (e : a.Edges w S (p*m) H L)
    (yes : Good w S (p*m) (scale a.d m)) :
    ¬ ∃ z ∈ M, a.Reached H L m z := by
  rintro ⟨x,mem,reach⟩
  obtain ⟨V,h⟩ := yes
  obtain ⟨off,ink⟩ := c.boundary.marked x mem
  have touch := e.forced h (fun t ht => c.never t (by omega)) off reach
  obtain ⟨n,zero⟩ := eventually_zero w T h.moves x
  have eq := (h.propagate_all n 0 (Nat.zero_le _)).field x touch
  have idle : a.idle (shift (scale a.d m) n x) := by rw [scaled,line];exact off
  rw [Nat.add_zero S,c.fixed off lo,c.fixed idle (by omega),zero n (Nat.le_refl _)] at eq
  exact ink eq.symm

theorem blank (lo : T ≤ S) (late : E ≤ S)
    (e : a.Edges w S (p*m) H L) (h : Hull w S (p*m) B)
    (no : ¬ ∃ x ∈ M, a.Reached H L m x)
    (mem : Sweep B (scale a.d m) z) (off : a.idle z) :
    (orbit w (S+p*m)).symbols (shift (scale a.d m) 1 z) = (orbit w S).symbols z := by
  have zero (x : Cell) (sweep : Sweep B (scale a.d m) x) (idle : a.idle x) :
      (orbit w T).symbols x = 0 := by
    obtain ⟨q,j,hx,hy⟩ := e.encloses c.pos h (fun t ht => c.inside t (by omega)) sweep
    apply Classical.byContradiction
    intro ink
    obtain ⟨y,listed,left,up⟩ := c.boundary.dominates _ q idle ink
    exact no ⟨y,listed,j,by omega,by omega⟩
  have next : Sweep B (scale a.d m) (shift (scale a.d m) 1 z) := by
    obtain ⟨x,j,hx,rfl⟩ := mem
    exact ⟨_,1+j,hx,add_shift _ _ _ _⟩
  have idle : a.idle (shift (scale a.d m) 1 z) := by rw [scaled,line];exact off
  rw [c.fixed idle (by omega),c.fixed off lo,zero _ mem off,zero _ next idle]

end Flank

structure TwoSides (a b : Diagonal) (w : Word) (T E p : Nat) (M N : List Cell) : Prop where
  first : a.Flank w T E M
  second : b.Flank w T E N
  same : b.d = a.d
  positive : 0 < p
  moves : a.d ≠ (0,0)
  tr : Translation.Events w a.d p T
  agree : ∀ z, a.Q z → b.Q z → ¬ a.idle z → ¬ b.idle z →
    (orbit w (T+p)).symbols (shift a.d 1 z) = (orbit w T).symbols z

namespace TwoSides
variable (c : a.TwoSides b w T E p M N)
include c

theorem active (lo : T ≤ S) (x : a.Q z) (y : b.Q z)
    (left : ¬ a.idle z) (right : ¬ b.idle z) (k : Nat) :
    (orbit w (S+p*k)).symbols (shift a.d k z) = (orbit w S).symbols z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have y' := b.forward c.second.pos y k
    have r : ¬ b.idle (shift b.d k z) := fun h => right ((b.line k z).mp h)
    rw [c.same] at y' r
    have once := agreement c.tr (c.agree _ (a.forward c.first.pos x k) y'
      (fun h => left ((a.line k z).mp h)) r) (S+p*k) (by omega)
    rw [Nat.mul_succ,← Nat.add_assoc,← next_shift,once,ih]

theorem powered {H' L' : Int} (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m)
    (e : a.Edges w S (p*m) H L) (f : b.Edges w S (p*m) H' L') :
    Good w S (p*m) (scale a.d m) ↔
      (¬ ∃ z ∈ M, a.Reached H L m z) ∧ (¬ ∃ z ∈ N, b.Reached H' L' m z) := by
  constructor
  · intro yes
    exact ⟨c.first.necessary lo e yes,c.second.necessary lo f (by rwa [c.same])⟩
  rintro ⟨u,v⟩
  have hp := Nat.mul_pos c.positive hm
  obtain ⟨V,h⟩ := hull_exists w S hp
  have forward (x : Cell) (mem : Sweep V (scale a.d m) x) (n : Nat) :
      Sweep V (scale a.d m) (shift (scale a.d m) n x) := by
    obtain ⟨y,j,inside,rfl⟩ := mem
    exact ⟨_,n+j,inside,add_shift _ _ _ _⟩
  have pose := repeat_observe c.tr S lo m
  refine ⟨V,of_region hp (TurmiteInterop.Itinerary.scale_ne c.moves hm) forward
    ⟨?_,congrArg Reading.heading pose,?_⟩ (fun x hx => ⟨x,0,hx,by simp⟩) h.cover⟩
  · simpa [translate,shift,scale,State.observe] using congrArg Reading.cell pose
  intro x mem
  have mem' : Sweep V (scale b.d m) x := by rwa [c.same]
  by_cases left : a.idle x
  · exact c.first.blank lo late e h u mem left
  by_cases right : b.idle x
  · rw [← c.same]
    exact c.second.blank lo late f h v mem' right
  have q := (e.encloses c.first.pos h (fun t ht => c.first.inside t (by omega)) mem).1
  have q' := (f.encloses c.second.pos h (fun t ht => c.second.inside t (by omega)) mem').1
  rw [scaled,Nat.one_mul]
  exact c.active lo q q' left right m

theorem passes_iff (late : E ≤ T+r+p*k) (hm : 0 < m)
    (h : Hull w (T+r) p B) :
    Good w (T+r+p*k) (p*m) (scale a.d m) ↔
      a.passes M B k m = true ∧ b.passes N B k m = true := by
  have tr : Translation.Events w b.d p T := by rw [c.same]; exact c.tr
  have ea := (edges (a:=a) c.positive h).later (fun t ht => c.tr t (by omega)) k
  have eb := (edges (a:=b) c.positive h).later (fun t ht => tr t (by omega)) k
  have u := ea.multiple (fun t ht => c.tr t (by omega)) c.first.pos c.positive hm
  have v := eb.multiple (fun t ht => tr t (by omega)) c.second.pos c.positive hm
  rw [c.powered (by omega) late hm u v]
  simp only [passes,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,
    reaches_iff c.first.pos hm,reaches_iff c.second.pos hm]

end TwoSides

theorem table_at {g : Profile} {plan : List Profile} {rows : List Band} {K : Nat}
    (pos : 0 < a.u) (hm : 0 < m) (cover : ∃ row ∈ rows, row.Includes m)
    (ok : (rows.all fun row => row.check a M plan p 0 K) = true)
    (mem : g ∈ plan) (le : k*p+g.lo ≤ i) (lt : i < k*p+g.stop) :
    a.passes M g.box k m = true ↔ accepts rows m i := by
  have each := List.all_eq_true.mp ok
  constructor
  · obtain ⟨b,h,inc⟩ := cover
    exact fun yes => ⟨b,h,inc,(Band.on_profile pos hm inc (each _ h) mem
      (Nat.zero_le _) le lt).mp yes⟩
  rintro ⟨b,h,inc,free⟩
  exact (Band.on_profile pos hm inc (each _ h) mem (Nat.zero_le _) le lt).mpr free

end AtlasFrontier.LastFailure.Diagonal
