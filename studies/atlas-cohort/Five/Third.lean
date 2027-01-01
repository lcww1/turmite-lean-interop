import Five.Changes

/-! At multiplier three there are just two possible witnesses in
the entire sweep. Only one works at every peak start. -/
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

theorem south (i : Nat) (lo : 3016 ≤ i) (hi : i < 3048) :
    axis.Edges band.word (905365+i) (610*3) (axis.X mark) (-5*east i) :=
  box_edges lo hi (by decide : 0 < 3)

private theorem strip {i : Nat} (lo : 3016 ≤ i) (hi : i < 3048)
    {z : Cell} (bad : axis.Blocker band.word (905365+i) 610 3 0 z) :
    z = mark ∨ (i < 3038 ∧ z = (-71,59)) := by
  obtain ⟨off,nz,q,hx,hy⟩ := (solver.tail.blocker_iff
    (by omega) (by omega) (by decide) (south i lo hi)).mp bad
  simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at hx hy
  obtain ⟨v,mem,x,y⟩ := solver.boundary.dominates z q off nz
  have dom : ∀ w ∈ marks, axis.X w ≤ axis.X mark → w = mark := by
    have h : (marks.all fun w => decide (axis.X w ≤ axis.X mark → w = mark)) = true := by
      decide +kernel
    exact fun w m => of_decide_eq_true (List.all_eq_true.mp h w m)
  have eq := dom v mem (Int.le_trans x hx)
  subst v
  have none : (orbit band.word 905365).symbols (-70,59) = 0 := by
    rw [(Comparison.state_at seg905365).2.2]
    decide +kernel
  have miss : z ≠ (-70,59) := fun e => nz (e ▸ none)
  simp [axis,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,Diagonal.wx,Diagonal.wy,
    Diagonal.sx,Diagonal.sy,Bool.false_eq_true,mark,Prod.ext_iff,
    east] at x y hx hy miss ⊢
  split at hy <;> (try split at hy) <;> omega

theorem smaller {i : Nat} (lo : 3016 ≤ i) (hi : i < 3048)
    (j : Nat) (z : Cell) (l r : Nat) :
    Clash band.word (905365+i) (610*3) (scale axis.d 3) j z l r ↔
      j = 0 ∧ l = 1 ∧ r = 0 ∧ (z = mark ∨ i < 3038 ∧ z = (-71,59)) := by
  have next : Good band.word (905365+i+610*3) (610*3) (scale axis.d 3) := by
    rw [Nat.add_assoc]
    apply (multiples _ 3 (by decide)).mpr
    change 100 ≤ i+1830 ∧ TurmiteInterop.Interruptions.contains
      [(1186,1218),(3016,3048)] (i+1830) = false
    simp [TurmiteInterop.Interruptions.contains]
    omega
  have alt : (orbit band.word 905365).symbols (-71,59) = 1 := by
    rw [(Comparison.state_at seg905365).2.2];decide +kernel
  have later := solver.tail.clash_iff (S:=905365+i) (j:=j) (l:=l) (r:=r) (z:=z)
    (by omega) (by omega) (by decide : 0 < 3) next
  rw [later]
  constructor
  · rintro ⟨h,rfl,rfl⟩
    have early : j = 0 := by
      apply Classical.byContradiction
      intro ne
      exact solver.tail.no_later (by omega) (by omega) (by decide : 0 < 3) next (by omega) h
    subst j
    have sites := strip lo hi h
    refine ⟨rfl,?_,rfl,sites⟩
    rw [solver.tail.unchanged h.1 (by omega)]
    rcases sites with rfl|⟨_,rfl⟩
    · exact ink
    · exact alt
  rintro ⟨rfl,rfl,rfl,sites⟩
  rcases sites with rfl|⟨n,rfl⟩
  · exact ⟨(shared lo hi (by decide : 3 ≤ 3)).1,
      (solver.tail.unchanged (z:=mark) (by decide) (by omega)).trans ink,rfl⟩
  · refine ⟨?_,(solver.tail.unchanged (z:=(-71,59)) (by decide) (by omega)).trans alt,rfl⟩
    apply (solver.tail.blocker_iff (by omega) (by omega) (by decide) (south i lo hi)).mpr
    refine ⟨by decide,fun h => Nat.one_ne_zero (alt.symm.trans h),by decide,by decide,?_⟩
    simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero]
    change -5*east i ≤ (355 : Int)
    unfold east
    split <;> (try split) <;> omega

end AtlasFrontier.Five
