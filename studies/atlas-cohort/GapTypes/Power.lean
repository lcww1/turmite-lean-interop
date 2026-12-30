import GapTypes.Edges

/-! Diagonal multiples and unread marks. Use one finite set of extremal
marks for every positive multiplier. The initial sweep of the shortest
period alone does not constrain every such mark. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
variable {a : Diagonal} {w : Word} {T E S p m : Nat}
    {z : Cell} {H L : Int} {M : List Cell}

/-- Every mark on this list really is present. Every nonzero unread
phase in the quadrant has a listed point weakly left and above it. -/
structure Boundary (a : Diagonal) (w : Word) (T : Nat) (M : List Cell) : Prop where
  marked : ∀ z ∈ M, a.idle z ∧ (orbit w T).symbols z ≠ 0
  dominates : ∀ z, a.Q z → a.idle z → (orbit w T).symbols z ≠ 0 →
    ∃ y ∈ M, a.X y ≤ a.X z ∧ a.Y z ≤ a.Y y

structure Tail (a : Diagonal) (w : Word) (T E p : Nat) : Prop where
  pos : 0 < a.u
  positive : 0 < p
  moves : a.d ≠ (0,0)
  tr : Translation.Events w a.d p T
  never : ∀ t, T ≤ t → ¬ a.idle (orbit w t).cell
  inside : ∀ t, E ≤ t → a.Q (orbit w t).cell
  agree : ∀ z, a.Q z → ¬ a.idle z →
    (orbit w (T+p)).symbols (shift a.d 1 z) = (orbit w T).symbols z

namespace Tail
variable (c : a.Tail w T E p)
include c

theorem unchanged (idle : a.idle z) (lo : T ≤ S) :
    (orbit w S).symbols z = (orbit w T).symbols z := by
  induction lo with
  | refl => rfl
  | @step t ht ih =>
    have ne : z ≠ (orbit w t).cell := fun eq => c.never t ht (eq ▸ idle)
    simp only [orbit,step,ite_eq_right ne,ih]

theorem absent {V : Panel} (lo : T ≤ S)
    (r : Rectangle w S (p*m) (scale a.d m) V)
    (off : a.idle z) (mem : Sweep V (scale a.d m) z) :
    (orbit w T).symbols z = 0 := by
  obtain ⟨k,h⟩ := eventually_zero w T r.moves z
  have e := (r.propagate_all k 0 (Nat.zero_le _)).field z mem
  rw [Nat.add_zero,Nat.add_zero,c.unchanged off lo] at e
  have idle : a.idle (shift (scale a.d m) k z) := by rw [scaled,line];exact off
  rw [c.unchanged idle (by omega)] at e
  exact e.symm.trans (h k (Nat.le_refl _))

theorem active_match (lo : T ≤ S) (loc : a.Q z) (used : ¬ a.idle z) (k : Nat) :
    (orbit w (S+p*k)).symbols (shift a.d k z) = (orbit w S).symbols z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have once := agreement c.tr (c.agree _ (a.forward c.pos loc k)
      (fun h => used ((a.line k z).mp h))) (S+p*k) (by omega)
    rw [Nat.mul_succ,← Nat.add_assoc,← next_shift,once,ih]

theorem powered (boundary : a.Boundary w T M) (lo : T ≤ S) (late : E ≤ S)
    (hm : 0 < m) (e : a.Edges w S (p*m) H L) :
    Good w S (p*m) (scale a.d m) ↔ ¬ ∃ z ∈ M, a.Reached H L m z := by
  constructor
  · rintro ⟨V,r⟩ ⟨y,mem,touch⟩
    obtain ⟨idle,ink⟩ := boundary.marked y mem
    exact ink (c.absent lo r idle (e.forced r (fun t ht => c.never t (by omega)) idle touch))
  intro ok
  have hp := Nat.mul_pos c.positive hm
  obtain ⟨V,h⟩ := hull_exists w S hp
  let v := scale a.d m
  have next (x : Cell) (mem : Sweep V v x) (k : Nat) : Sweep V v (shift v k x) := by
    obtain ⟨y,j,inside,rfl⟩ := mem
    exact ⟨_,k+j,inside,add_shift _ _ _ _⟩
  have blank (x : Cell) (mem : Sweep V v x) (off : a.idle x) : (orbit w T).symbols x = 0 := by
    obtain ⟨q,j,hx,hy⟩ := e.encloses c.pos h (fun t ht => c.inside t (by omega)) mem
    apply Classical.byContradiction
    intro ink
    obtain ⟨y,present,left,up⟩ := boundary.dominates x q off ink
    exact ok ⟨y,present,j,by omega,by omega⟩
  have pose := repeat_observe c.tr S lo m
  refine ⟨V,of_region hp (TurmiteInterop.Itinerary.scale_ne c.moves hm) next
    ⟨?_,congrArg Reading.heading pose,?_⟩ (fun x hx => ⟨x,0,hx,by simp⟩) h.cover⟩
  · simpa [v,translate,shift,scale,State.observe] using congrArg Reading.cell pose
  intro x mem
  by_cases off : a.idle x
  · have idle : a.idle (shift v 1 x) := by rw [show v=scale a.d m from rfl,scaled,line];exact off
    rw [c.unchanged idle (by omega),c.unchanged off lo,blank _ mem off,blank _ (next _ mem 1) idle]
  · have q := (e.encloses c.pos h (fun t ht => c.inside t (by omega)) mem).1
    rw [scaled,Nat.one_mul]
    exact c.active_match lo q off m

end Tail

/-- Decide by the one-period hull, the cycle since the supplied entrance
and the multiplier. No longer block of moves has to be replayed. -/
def passes (a : Diagonal) (M : List Cell) (B : Panel) (k m : Nat) :=
  let H := a.high B + k*a.u + ((m-1:Nat):Int)*a.u
  let L := a.low B + k*a.u
  !(M.any (a.reaches H L m))

theorem Tail.passes_iff {B : Panel} {k r : Nat} (c : a.Tail w T E p)
    (boundary : a.Boundary w T M) (late : E ≤ T+r+p*k)
    (hm : 0 < m) (h : Hull w (T+r) p B) :
    Good w (T+r+p*k) (p*m) (scale a.d m) ↔ a.passes M B k m = true := by
  have base := (edges (a := a) c.positive h).later (fun t ht => c.tr t (by omega)) k
  have larger := base.multiple (fun t ht => c.tr t (by omega)) c.pos c.positive hm
  rw [c.powered boundary (by omega) late hm larger]
  simp only [passes,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,reaches_iff c.pos hm]

end AtlasFrontier.LastFailure.Diagonal
