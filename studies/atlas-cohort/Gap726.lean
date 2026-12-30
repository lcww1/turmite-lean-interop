import Gap726.Census
import GapTypes.Slide
import GapTypes.Transfer

/-! Three interruptions at the three smallest admissible lags.
Coordinates in the statement are physical. Time is counted from blank. -/
namespace AtlasFrontier.Short16.LLRRRLRLRRLLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure Rectangle
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

/-- The southeast corner is (east,south) in the original axes. -/
def Corner (m S : Nat) (east south : Int) :=
  axis.Edges band.word S (726*m) (-south) (-east)

/-- The south edge gains the top cell in column x. The east edge later
drops that column. Both edge tests use this very same extremal mark. -/
structure Swing (m A B : Nat) (x y bottom : Int) : Prop where
  listed : (x,y) ∈ marks
  before : Corner m (A-1) x (y+1)
  enter : Corner m A x y
  last : Corner m (B-1) x bottom
  leave : Corner m B (x-1) bottom
  loss : Pass m (A-1) ∧ ¬ Pass m A
  recovery : ¬ Pass m (B-1) ∧ Pass m B
  stays : ∀ S, A ≤ S → S < B → Blocks m (S-101300) 0 (x,y)

private theorem swing {m A B : Nat} {x y b : Int}
    (hm : 0 < m) (lo : 101327 < A) (lt : A < B) (by' : b ≤ y)
    (mem : (x,y) ∈ marks)
    (e : Corner m (A-1) x (y+1)) (f : Corner m A x y)
    (g : Corner m (B-1) x b) (h : Corner m B (x-1) b)
    (start : Pass m (A-1)) (back : Pass m B)
    (stays : ∀ S, A ≤ S → S < B → Blocks m (S-101300) 0 (x,y)) :
    Swing m A B x y b := by
  refine ⟨mem,e,f,g,h,⟨start,?_⟩,⟨?_,back⟩,stays⟩
  · have f' : Corner m (A-1+1) x y := by rwa [Nat.sub_add_cancel (by omega)]
    have test := solver.tail.loss_iff solver.boundary (by omega) (by omega) hm e f' start
    rw [Nat.sub_add_cancel (by omega)] at test
    apply test.mpr
    refine ⟨by omega,(x,y),mem,0,?_⟩
    simp [axis,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy]
  have h' : Corner m (B-1+1) (x-1) b := by rwa [Nat.sub_add_cancel (by omega)]
  have back' : Pass m (B-1+1) := by rwa [Nat.sub_add_cancel (by omega)]
  apply (solver.tail.recovery_iff solver.boundary (by omega) (by omega) hm g h' back').mpr
  refine ⟨by omega,(x,y),mem,0,?_⟩
  simp [axis,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
    Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,by']

private theorem profile {r k m : Nat} {g : Profile} (hm : 0 < m) (mem : g ∈ plan)
    (lo : g.lo ≤ r) (hi : r < g.stop) :
    axis.Edges band.word (101300+r+726*k) (726*m)
      (axis.high g.box+k*axis.u+((m-1:Nat):Int)*axis.u) (axis.low g.box+k*axis.u) := by
  have h := solver.hulls g mem r lo hi
  have e := (Diagonal.edges (a:=axis) (by decide) h).later
    (fun t ht => solver.tail.tr t (by omega)) k
  exact e.multiple (fun t ht => solver.tail.tr t (by omega))
    solver.tail.pos solver.tail.positive hm

theorem swing1 : Swing 1 101501 102013 (-36) (-21) (-25) := by
  apply swing (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact profile (m:=1) (r:=200) (k:=0) (g:=plan[4]) (by decide)
      (List.getElem_mem _) (by decide) (by decide)
  · exact profile (m:=1) (r:=201) (k:=0) (g:=plan[5]) (by decide)
      (List.getElem_mem _) (by decide) (by decide)
  · exact profile (m:=1) (r:=712) (k:=0) (g:=plan[16]) (by decide)
      (List.getElem_mem _) (by decide) (by decide)
  · exact profile (m:=1) (r:=713) (k:=0) (g:=plan[17]) (by decide)
      (List.getElem_mem _) (by decide) (by decide)
  · rw [exact_schedule _ _ (by decide)]; decide
  · rw [exact_schedule _ _ (by decide)]; decide
  intro S lo hi
  rw [column_iff _ _ _ (by decide) (by simp [waitFor]; omega)]
  simp [contacts,Diagonal.Contact.Covers,top]
  omega

theorem swing2 : Swing 2 102345 102739 (-41) (-34) (-35) := by
  apply swing (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact profile (m:=2) (r:=318) (k:=1) (g:=plan[10]) (by decide)
      (List.getElem_mem _) (by decide) (by decide)
  · exact profile (m:=2) (r:=319) (k:=1) (g:=plan[11]) (by decide)
      (List.getElem_mem _) (by decide) (by decide)
  · exact profile (m:=2) (r:=712) (k:=1) (g:=plan[16]) (by decide)
      (List.getElem_mem _) (by decide) (by decide)
  · exact profile (m:=2) (r:=713) (k:=1) (g:=plan[17]) (by decide)
      (List.getElem_mem _) (by decide) (by decide)
  · rw [exact_schedule _ _ (by decide)]; decide
  · rw [exact_schedule _ _ (by decide)]; decide
  intro S lo hi
  rw [column_iff _ _ _ (by decide) (by simp [waitFor]; omega)]
  simp [contacts,Diagonal.Contact.Covers,top]
  omega

theorem swing3 : Swing 3 103009 103465 (-46) (-43) (-45) := by
  apply swing (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact profile (m:=3) (r:=256) (k:=2) (g:=plan[8]) (by decide)
      (List.getElem_mem _) (by decide) (by decide)
  · exact profile (m:=3) (r:=257) (k:=2) (g:=plan[9]) (by decide)
      (List.getElem_mem _) (by decide) (by decide)
  · exact profile (m:=3) (r:=712) (k:=2) (g:=plan[16]) (by decide)
      (List.getElem_mem _) (by decide) (by decide)
  · exact profile (m:=3) (r:=713) (k:=2) (g:=plan[17]) (by decide)
      (List.getElem_mem _) (by decide) (by decide)
  · rw [exact_schedule _ _ (by decide)]; decide
  · rw [exact_schedule _ _ (by decide)]; decide
  intro S lo hi
  rw [column_iff _ _ _ (by decide) (by simp [waitFor]; omega)]
  simp [contacts,Diagonal.Contact.Covers,top]
  omega

/-- The recoveries are equally spaced, exactly thirteen starts before
the end of successive observation periods measured from 101300. -/
theorem recoveries (m : Nat) (hm : 1 ≤ m) (small : m ≤ 3) :
    let B := 101300 + (726*m-13)
    ¬ Pass m (B-1) ∧ ∀ S, B ≤ S → Pass m S := by
  dsimp
  simp only [exact_schedule m _ hm]
  constructor
  · unfold waitFor
    repeat' first | split | omega
  intro S lo
  unfold waitFor
  repeat' first | split | omega

/-- After first success, adding a whole proposed lag always lands beyond
the interruption for that multiplier. -/
theorem pass_next (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) :
    Pass m (101300+i+726*m) := by
  rw [exact_schedule _ _ hm]
  unfold waitFor at late ⊢
  repeat' first | split at * | omega

/-- An alternative proof independent of the column computation.
The interval schedule alone excludes every positive copy. -/
theorem only_original (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) :
    ∀ j, 1 ≤ j → ∀ z, ¬ Blocks m i j z := by
  have enough : 101300+27 ≤ 101300+i := by
    unfold waitFor at late
    repeat' first | split at late | omega
  apply (solver.tail.cutoff solver.boundary (by omega) enough hm 1).mp
  rw [Nat.mul_one]
  exact pass_next _ _ hm late

end AtlasFrontier.Short16.LLRRRLRLRRLLLR
