import GapTypes.TwoSides
import LastFailure.Discrepancy

/-! A mismatch can come from either side of a translating strip. Localise
all mismatches when one side is clear and the next lag is successful. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit
variable {a b : Diagonal} {w : Word} {T E S p m k r j l n : Nat}
    {M N : List Cell} {z : Cell} {H L : Int} {B : Panel}

namespace Flank
variable (c : a.Flank w T E M)
include c

theorem member (lo : T ≤ S) (late : E ≤ S) (hp : 0 < p) (hm : 0 < m)
    (e : a.Edges w S (p*m) H L) (off : a.idle z) :
    InCopy w S (p*m) (scale a.d m) 0 z ↔ a.Q z ∧ a.X z ≤ H ∧ L ≤ a.Y z := by
  constructor
  · rintro ⟨A,h,x,hx,rfl⟩
    rw [shift_zero]
    obtain ⟨y,x,q⟩ := h.minimal _ (a.closed L H)
      (fun i hi => ⟨(e.bounds i hi).2,(e.bounds i hi).1,c.inside _ (by omega)⟩) _ hx
    exact ⟨q,x,y⟩
  rintro ⟨_,x,y⟩
  obtain ⟨A,h⟩ := hull_exists w S (Nat.mul_pos hp hm)
  obtain ⟨i,hi,u⟩ := e.right
  obtain ⟨d,hd,v⟩ := e.floor
  exact ⟨A,h,z,a.between (h.cover i hi) (h.cover d hd) (c.never _ (by omega))
    (c.never _ (by omega)) off (by omega) (by omega),shift_zero _ _⟩

theorem blank_next (lo : T ≤ S) (hp : 0 < p) (hm : 0 < m)
    (tr : Translation.Events w a.d p T)
    (pass : Good w (S+p*m) (p*m) (scale a.d m))
    (off : a.idle z) (mem : InCopy w S (p*m) (scale a.d m) 0 z) :
    (orbit w (S+p*m)).symbols (shift (scale a.d m) 1 z) = 0 := by
  have pos : Translation.Positions w (scale a.d m) (p*m) S := by
    intro t ht
    simpa [shift,scale,translate,State.observe] using congrArg Reading.cell (repeat_observe tr t (by omega) m)
  obtain ⟨A,h,x,hx,rfl⟩ := mem
  rw [shift_zero] at off ⊢
  have later := (InCopy.transfer pos (Nat.mul_pos hp hm) 1 0
    (shift (scale a.d m) 1 x)).mp ⟨_,h,x,hx,rfl⟩
  rw [Nat.mul_one] at later
  obtain ⟨V,b,y,hy,e⟩ := later
  obtain ⟨U,u⟩ := pass
  have hs : Sweep U (scale a.d m) (shift (scale a.d m) 1 x) :=
    ⟨y,0,b.minimal _ (panel_closed U) u.inside _ hy,e.symm⟩
  have idle : a.idle (shift (scale a.d m) 1 x) := by rw [scaled,line]; exact off
  obtain ⟨d,zero⟩ := eventually_zero w T u.moves (shift (scale a.d m) 1 x)
  have eq := (u.propagate_all d 0 (Nat.zero_le _)).field _ hs
  have future : a.idle (shift (scale a.d m) d (shift (scale a.d m) 1 x)) := by
    rw [a.scaled m d,line]; exact idle
  rw [Nat.add_zero (S+p*m),c.fixed future (by omega),zero d (Nat.le_refl _)] at eq
  exact eq.symm

end Flank

namespace TwoSides
variable (c : a.TwoSides b w T E p M N)
include c

theorem swap : b.TwoSides a w T E p N M := by
  refine ⟨c.second,c.first,c.same.symm,c.positive,by rw [c.same];exact c.moves,
    by rw [c.same];exact c.tr,?_⟩
  intro x u v h g
  rw [c.same]
  exact c.agree x v u g h

theorem on_side (late : E ≤ T+r+p*k) (hm : 0 < m) (h : Hull w (T+r) p B)
    (free : b.passes N B k m = true)
    (bad : Clash w (T+r+p*k) (p*m) (scale a.d m) j z l n) : a.idle z := by
  have tr : Translation.Events w b.d p T := by rw [c.same];exact c.tr
  have e := (edges (a:=b) c.positive h).later (fun t ht => tr t (by omega)) k
  have f := e.multiple (fun t ht => tr t (by omega)) c.second.pos c.positive hm
  simp only [passes,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,
    reaches_iff c.second.pos hm] at free
  obtain ⟨⟨A,u,x,hx,rfl⟩,rfl,rfl,no⟩ := bad
  let y := shift (scale a.d m) j x
  have mem : Sweep A (scale a.d m) y := ⟨_,j,hx,rfl⟩
  have other : Sweep A (scale b.d m) y := by rw [c.same];exact mem
  apply Classical.byContradiction
  intro active
  apply no
  symm
  change (orbit w _).symbols (shift (scale a.d m) 1 y) = (orbit w _).symbols y
  by_cases right : b.idle y
  · rw [← c.same]
    exact c.second.blank (by omega) late f u free other right
  have v := edges (a:=a) (Nat.mul_pos c.positive hm) u
  have q := (v.encloses c.first.pos u (fun t ht => c.first.inside _ (by omega)) mem).1
  have q' := (f.encloses c.second.pos u (fun t ht => c.second.inside _ (by omega)) other).1
  rw [a.scaled m 1,Nat.one_mul]
  exact c.active (by omega) q q' active right m

theorem physical (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m)
    (pass : Good w (S+p*m) (p*m) (scale a.d m))
    (side : ∀ i x u v, Clash w S (p*m) (scale a.d m) i x u v → a.idle x)
    (e : a.Edges w S (p*m) H L) :
    Clash w S (p*m) (scale a.d m) j z l n ↔
      j = 0 ∧ n = 0 ∧ l ≠ 0 ∧ (orbit w T).symbols z = l ∧
      a.idle z ∧ a.Q z ∧ a.X z ≤ H ∧ L ≤ a.Y z := by
  constructor
  · intro bad
    have off := side _ _ _ _ bad
    have tr : Translation.Events w (scale a.d m) (p*m) S := by
      intro t ht
      exact (repeat_observe c.tr t (by omega) m).trans (by simp [translate,shift,scale])
    have zero : j = 0 := by
      have test := Clash.cutoff tr (Nat.mul_pos c.positive hm)
        (TurmiteInterop.Itinerary.scale_ne c.moves hm) 1
      rw [Nat.mul_one] at test
      exact Nat.eq_zero_of_not_pos fun hj => (test.mp pass) _ hj _ _ _ bad
    subst j
    obtain ⟨mem,rfl,rfl,ne⟩ := bad
    have empty := c.first.blank_next lo c.positive hm c.tr pass off mem
    exact ⟨rfl,empty,by rwa [empty] at ne,(c.first.fixed off lo).symm,off,
      (c.first.member lo late c.positive hm e off).mp mem⟩
  rintro ⟨rfl,rfl,ink,rfl,off,hit⟩
  have mem := (c.first.member lo late c.positive hm e off).mpr hit
  exact ⟨mem,c.first.fixed off lo,c.first.blank_next lo c.positive hm c.tr pass off mem,ink⟩

end TwoSides
end AtlasFrontier.LastFailure.Diagonal
