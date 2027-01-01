import Five
import GapTypes.Literal

namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
open LastFailure.Diagonal
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def decode (k : Nat) : Cell := (-70 - (k%50 : Nat),39 + ((k/50 : Nat) : Int))

def wedge (x : Int) (m : Nat) (u : Cell) : Bool :=
  decide (u.1 ≤ x ∧ 74-5*(m:Int) ≤ u.2 ∧ 7*u.2 - 5*u.1 < 873)

def region (x : Int) (m : Nat) :=
  ((List.range 1800).map decode).filter (wedge x m)

theorem in_region {i m : Nat} (hm : m ∈ [3,4,5,6,7]) (u : Cell) :
    u ∈ region (east i) m ↔
    axis.idle u ∧ axis.X u ≤ -483+((m-1:Nat):Int)*35 ∧ -5*east i ≤ axis.Y u := by
  have cap : east i ≤ -70 := by unfold east;split <;> (try split) <;> decide
  have lim : 3 ≤ m ∧ m ≤ 7 := by simp at hm;omega
  simp only [region,List.mem_filter,List.mem_map,List.mem_range,wedge,decide_eq_true_eq]
  change (_ ∧ _) ↔ (-873 < -u.2*7 - -u.1*5 ∧ -u.2*7 ≤ _ ∧ _ ≤ -u.1*5)
  constructor
  · rintro ⟨_,a,b,c⟩;omega
  rintro h
  let k := (-70-u.1).toNat+50*(u.2-39).toNat
  refine ⟨⟨k,by unfold k;omega,?_⟩,by omega⟩
  simp only [decode,Prod.ext_iff,k];omega

theorem unique_region (x : Int) (m : Nat) : (region x m).Nodup := by
  apply List.Pairwise.filter
  apply List.Pairwise.map _ _ (List.nodup_range (n:=1800))
  intro a b ne e
  simp only [decode,Prod.mk.injEq] at e
  omega

def readAt (m j : Nat) (u : Cell) :=
  grid.read at905365.board (shift (scale axis.d m) j u)

def clashes (x : Int) (m j : Nat) :=
  ((region x m).filter fun u => readAt m j u != readAt m (j+1) u).map
    (shift (scale axis.d m) j)

theorem unique_clashes (x : Int) (m j : Nat) : (clashes x m j).Nodup := by
  apply List.Pairwise.map _ _ (List.Pairwise.filter _ (unique_region x m))
  intro a b ne e
  exact ne (by simpa using congrArg (back (scale axis.d m) j) e)

theorem enumerates {i m : Nat} (lo : 3016 ≤ i) (hi : i < 3048)
    (hm : m ∈ [3,4,5,6,7]) (j : Nat) (z : Cell) :
    z ∈ clashes (east i) m j ↔
    ∃ l r, Clash band.word (905365+i) (610*m) (scale axis.d m) j z l r := by
  have pos : 0 < m := by simp at hm;omega
  let u := back (scale axis.d m) j z
  have hx := shift_back (scale axis.d m) j z
  have base : z ∈ clashes (east i) m j ↔
      u ∈ region (east i) m ∧ readAt m j u ≠ readAt m (j+1) u := by
    simp only [clashes,List.mem_map,List.mem_filter,bne_iff_ne]
    constructor
    · rintro ⟨v,h,rfl⟩;simpa [u] using h
    exact fun h => ⟨u,h,hx⟩
  rw [base,in_region hm]
  have lit (l r : Nat) := solver.tail.literal (l:=l) (r:=r) (u:=u) (j:=j)
    (by omega) (by omega) pos (box_edges lo hi pos)
  have atU : shift (scale axis.d m) j u = z := hx
  simp only [(Comparison.state_at seg905365).2.2] at lit
  rw [← atU]
  constructor
  · exact fun h => ⟨_,_,(lit _ _).mpr ⟨h.1,rfl,rfl,h.2⟩⟩
  rintro ⟨l,r,h⟩
  obtain ⟨mem,rfl,rfl,bad⟩ := (lit _ _).mp h
  exact ⟨mem,bad⟩

end AtlasFrontier.Five
