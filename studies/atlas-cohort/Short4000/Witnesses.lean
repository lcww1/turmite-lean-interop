import Short4000.RegionLLRRRLRLRLLRLRLL
import GapTypes.Single

/-! Two 938-start interruptions at eight times lag 1962. Four physical
cells suffice to exhibit a literal field disagreement at every interrupted
start. Even allowing arbitrary copies and field values, fewer cannot do so. -/
namespace AtlasFrontier.Short4000.LLRRRLRLRLLRLRLL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def Active (i : Nat) := 220 ≤ i ∧ ¬ Pass 8 (3595334+i)

def Witness (i : Nat) (z : Cell) :=
  ∃ j l r, Clash band.word (3595334+i) (1962*8) (scale (-5,-9) 8) j z l r

def Covers (xs : List Cell) := ∀ i, Active i → ∃ z ∈ xs, Witness i z

def four : List Cell := [(-86,-159),(-87,-160),(-91,-168),(-92,-169)]

theorem first_eight : Pass 8 (3595334+220) ∧ ∀ S, Pass 8 S → 3595554 ≤ S :=
  ⟨(schedule _ _ (by decide)).mpr (by decide),
   fun S h => (proved.any_rectangle S).mp ⟨_,_,h⟩⟩

theorem interruptions (i : Nat) :
    Active i ↔ 1010 ≤ i ∧ i < 1948 ∨ 2972 ≤ i ∧ i < 3910 := by
  rw [Active,schedule _ _ (by decide),← cutoff _ _ (by decide)]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  omega

def Edges (i : Nat) (H L : Int) := axis.Edges band.word (3595334+i) (1962*8) H L

theorem edges_at {g : Profile} (mem : g ∈ plan) (k i : Nat) (lo : g.lo ≤ i) (hi : i < g.stop) :
    Edges (i+1962*k) (axis.high g.box + k*axis.u + 7*axis.u) (axis.low g.box + k*axis.u) := by
  have h := solver.hulls g mem i lo hi
  have e := Diagonal.edges (a:=axis) (by decide) h
  have next := e.later (fun t ht => solver.tail.tr t (by omega)) k
  rw [Nat.add_assoc] at next
  exact next.multiple (fun t ht => solver.tail.tr t (by omega)) (by decide) (by decide) (by decide)

theorem witness_iff {i : Nat} {H L : Int} (e : Edges i H L) (late : 220 ≤ i) (z : Cell) :
    Witness i z ↔ axis.idle z ∧ (orbit band.word 3595334).symbols z ≠ 0 ∧ axis.Q z ∧
      axis.X z ≤ H ∧ L ≤ axis.Y z := by
  have start : 3595334 ≤ 3595334+i := by omega
  have after : 3595334+220 ≤ 3595334+i := by omega
  have next : Pass 8 (3595334+i+1962*8) :=
    (common _).mpr (by omega) 8 (by decide)
  have reduction (j l r : Nat) :
      Clash band.word (3595334+i) (1962*8) (scale (-5,-9) 8) j z l r ↔
      axis.Blocker band.word (3595334+i) 1962 8 j z ∧
      (orbit band.word (3595334+i)).symbols z = l ∧ r = 0 :=
    solver.tail.clash_iff start after (by decide) next
  have zero := solver.tail.blocker_iff (j:=0) (z:=z) start after (by decide : 0 < 8) e
  simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at zero
  constructor
  · rintro ⟨j,l,r,hit⟩
    have b := ((reduction j l r).mp hit).1
    have eq : j = 0 := by
      apply Classical.byContradiction
      intro ne
      exact solver.tail.no_later start after (by decide : 0 < 8) next (by omega) b
    subst j
    exact zero.mp b
  · intro mark
    exact ⟨0,_,0,(reduction 0 _ 0).mpr ⟨zero.mpr mark,rfl,rfl⟩⟩

/-- Switch witnesses at residue 1048. The second cycle uses the
translations by one drift vector of the two first-cycle marks. -/
theorem cover_cycle {i k : Nat} (lo : 1010 ≤ i) (hi : i < 1948) (cycle : k ≤ 1) :
    ∃ z ∈ four, Witness (i+1962*k) z := by
  obtain ⟨g,mem,a,b⟩ := solver.cover i (by omega)
  have test : ∀ n ∈ [0,1], ∀ u ∈ plan, ∀ z ∈ four,
      (z = shift (-5,-9) n (-86,-159) ∧ u.lo < 1048 ∧ 1010 < u.stop ∨
       z = shift (-5,-9) n (-87,-160) ∧ u.lo < 1948 ∧ 1048 < u.stop) →
      axis.X z ≤ axis.high u.box + n*axis.u + 7*axis.u ∧
      axis.low u.box + n*axis.u ≤ axis.Y z := by decide +kernel
  let z := shift (-5,-9) k (if i < 1048 then (-86,-159) else (-87,-160))
  have props : z ∈ four ∧ z ∈ marks ∧ axis.Q z := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;>
      unfold z <;> split <;> decide
  have mark := solver.boundary.marked z props.2.1
  refine ⟨z,props.1,(witness_iff (edges_at mem k i a b) (by omega) z).mpr
    ⟨mark.1,mark.2,props.2.2,test k (by simp; omega) g mem z props.1 ?_⟩⟩
  unfold z
  split
  · exact Or.inl ⟨rfl,by omega,by omega⟩
  exact Or.inr ⟨rfl,by omega,by omega⟩

theorem sufficient : Covers four := by
  intro i hit
  rcases (interruptions i).mp hit with ⟨l,h⟩|⟨l,h⟩
  · exact cover_cycle (k:=0) l h (by decide)
  · rw [show i = i-1962+1962*1 by omega]
    exact cover_cycle (by omega) (by omega) (by decide)

private theorem distinct {i j : Nat} {H L H' L' : Int} {x y : Cell}
    (a : Edges i H L) (b : Edges j H' L') (li : 220 ≤ i) (lj : 220 ≤ j)
    (separate : ∀ u ∈ marks, axis.X u ≤ H → axis.Y u < L')
    (first : Witness i x) (last : Witness j y) : x ≠ y := by
  rintro rfl
  obtain ⟨idle,ink,q,left,_⟩ := (witness_iff a li x).mp first
  obtain ⟨_,_,_,_,bottom⟩ := (witness_iff b lj x).mp last
  obtain ⟨u,mem,low,high⟩ := solver.boundary.dominates _ q idle ink
  exact (Int.not_lt.mpr (Int.le_trans bottom high)) (separate u mem (Int.le_trans low left))

/-- The first and last starts of both interruptions require four
different physical sites. This lower bound ranges over the whole plane. -/
theorem minimum_witnesses (xs : List Cell) (all : Covers xs) : 4 ≤ xs.length := by
  have a : Edges 1010 774 775 := edges_at (g:=plan[15]) (List.getElem_mem (by decide))
    0 1010 (by decide) (by decide)
  have b : Edges 1947 801 800 := edges_at (g:=plan[27]) (List.getElem_mem (by decide))
    0 1947 (by decide) (by decide)
  have c : Edges 2972 819 820 := edges_at (g:=plan[15]) (List.getElem_mem (by decide))
    1 1010 (by decide) (by decide)
  have d : Edges 3909 846 845 := edges_at (g:=plan[27]) (List.getElem_mem (by decide))
    1 1947 (by decide) (by decide)
  obtain ⟨x,hx,sx⟩ := all 1010 ((interruptions _).mpr (by decide))
  obtain ⟨y,hy,sy⟩ := all 1947 ((interruptions _).mpr (by decide))
  obtain ⟨z,hz,sz⟩ := all 2972 ((interruptions _).mpr (by decide))
  obtain ⟨w,hw,sw⟩ := all 3909 ((interruptions _).mpr (by decide))
  have xy := distinct a b (by decide) (by decide) (by decide) sx sy
  have xz := distinct a c (by decide) (by decide) (by decide) sx sz
  have xw := distinct a d (by decide) (by decide) (by decide) sx sw
  have yz := distinct b c (by decide) (by decide) (by decide) sy sz
  have yw := distinct b d (by decide) (by decide) (by decide) sy sw
  have zw := distinct c d (by decide) (by decide) (by decide) sz sw
  have nd : [x,y,z,w].Nodup := by simp [xy,xz,xw,yz,yw,zw]
  have sub : [x,y,z,w] ⊆ xs := by simp [hx,hy,hz,hw]
  exact nd.length_le_of_subset sub

end AtlasFrontier.Short4000.LLRRRLRLRLLRLRLL
