import Five.Witness
import Five.Ray

/-! Classify corner comparisons at each peak start, for all copies. -/
namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit
open LastFailure.Diagonal

theorem columns (i : Nat) : east i ∈ [-70,-71,-72] := by
  unfold east
  split <;> (try split) <;> decide

theorem transverse {i m : Nat} (lo : 3016 ≤ i) (hi : i < 3048) (pos : 0 < m) :
    let z := tip (east i) m
    axis.Edges band.word (905365+i) (610*m) (axis.X z) (axis.Y z) := by
  have x : axis.X (tip (east i) m) = -483 + ((m-1:Nat):Int)*35 := by
    simp [axis,Diagonal.X,Diagonal.rawX,Diagonal.wx,Diagonal.sx,tip]
    omega
  have y : axis.Y (tip (east i) m) = -5*east i := by
    simp [axis,Diagonal.Y,Diagonal.rawY,Diagonal.wy,Diagonal.sy,tip]
    omega
  dsimp only
  rw [x,y]
  exact box_edges lo hi pos

theorem changing {i m : Nat} (lo : 3016 ≤ i) (hi : i < 3048)
    (hm : m ∈ [3,4,5,6,7]) (j : Nat) (u : Cell) (l r : Nat) :
    let v := scale axis.d m
    axis.Corner band.word (905365+i) (610*m) u ∧
      Clash band.word (905365+i) (610*m) v j (shift v j u) l r ↔
    u = tip (east i) m ∧ digit (east i) m j = l ∧
      digit (east i) m (j+1) = r ∧ l ≠ r := by
  have big : 3 ≤ m := by simp at hm; omega
  have pos : 0 < m := by omega
  have off : axis.idle (tip (east i) m) := by
    have col := columns i
    simp at col
    simp [axis,Diagonal.idle,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,tip]
    omega
  dsimp only
  have e := transverse lo hi pos
  have t := solver.tail.corner_changes (j:=j) (u:=u) (l:=l) (r:=r) (by omega) (by omega) pos e
  dsimp only at t
  rw [t,
    ray (columns i) hm,ray (columns i) hm, and_iff_right off]

/-- At lag 4270 no corner of any tight copy witnesses failure. -/
theorem corner_free {i : Nat} (lo : 3016 ≤ i) (hi : i < 3048) :
    ¬ axis.CornerHit band.word (905365+i) (610*7) (scale axis.d 7) := by
  rintro ⟨j,u,l,r,c,b⟩
  obtain ⟨_,rfl,rfl,bad⟩ := (changing lo hi (m:=7) (by decide) j u l r).mp ⟨c,b⟩
  have zero (k : Nat) : digit (east i) 7 k = 0 := by simp [digit]
  exact bad ((zero _).trans (zero _).symm)

theorem two_changes {i : Nat} (lo : 3016 ≤ i) (hi : i < 3036) :
    let v := scale axis.d 6
    let S := 905365+i
    axis.Corner band.word S (610*6) (-70,44) ∧
    Clash band.word S (610*6) v 0 (-70,44) 4 1 ∧
    Clash band.word S (610*6) v 1 (-112,14) 1 0 := by
  have h : i < 3048 := by omega
  have e : east i = -70 := by simp [east,hi]
  have pair := changing lo h (m:=6) (by decide)
  have a := (pair 0 (-70,44) 4 1).mpr (by rw [e];decide)
  have b := (pair 1 (-70,44) 1 0).mpr (by rw [e];decide)
  exact ⟨a.1,a.2,b.2⟩

end AtlasFrontier.Five
