import SwitchGuard
import Short16.Entry

/-! The period-124 record. The earlier work proves the exact observation
and rectangle schedules from an entrance. The projected last 72 steps
also recover the two previous positions and thus the first pose. -/
namespace AtlasFrontier.SwitchGuard.SwitchRecord
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Short62 LastFailure LastFailure.Switch Rectangle
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false
attribute [local irreducible] orbit TurmiteInterop.walk

def claim : Claim := ⟨band,62357191,62357192,124,1,1,0,8⟩
theorem alternative : LeastAlternative claim := alt_sound (by decide +kernel)

private theorem motion (n : Nat) :
    (orbit band.word (n+1)).cell =
    neighbour (orbit band.word n).cell (orbit band.word (n+1)).heading := by
  rw [orbit]
  rfl

private theorem step_back (n : Nat) (x y : Int) :
    (orbit band.word n).cell = (x,y) →
    (orbit band.word (n+1)).cell = (x+1,y) →
    (orbit band.word (n+1)).heading = .east := by
  intro a b
  have m : neighbour (orbit band.word n).cell (orbit band.word (n+1)).heading = (x+1,y) := (motion n).symm.trans b
  rw [a] at m
  cases e : (orbit band.word (n+1)).heading <;> rw [e] at m <;>
    simp [neighbour] at m <;> first | rfl | omega

variable (h : Middle)
include h

theorem prior (i : Nat) (hi : i < 72) :
    (orbit band.word (62357120+i)).cell = TurmiteInterop.pos word Landing.projected i := by
  have e := ((Landing.matched Approach.checked (t:=61587456) (at_cut.mp h)).walk
    (n:=i) (w:=word) (fun j hj => (Landing.local_trace j (by omega)).1)).cell
  rw [join] at e
  have eq : TurmiteInterop.walk word TurmiteInterop.blank (62357120+i) =
      PowerTransfer.state (orbit band.word (62357120+i)) := by
    rw [← TurmiteLean.Highways.Memory.walk_blank]
    exact PowerTransfer.walk_eq band.word TurmiteLean.Highways.blank _
  rw [show 61587456+769664+i = 62357120+i by omega,eq] at e
  exact e.symm

theorem walk : Path band.word 62357192 124 path :=
  (evidence (local_entry (entrance h))).1

theorem observations : Translation.Events band.word band.drift 124 62357192 :=
  (evidence (local_entry (entrance h))).2.2

theorem previous_cell : (orbit band.word 62357191).cell = (538,303) :=
  (prior h 71 (by decide)).trans (by decide +kernel)

theorem boundary : Boundary band 124 62357191 62357192 := by
  have a : (orbit band.word 62357190).cell = (539,303) :=
    (prior h 70 (by decide)).trans (by decide +kernel)
  have b := previous_cell h
  have c : (orbit band.word 62357314).cell = (539,301) :=
    ((walk h).2 122 (by decide +kernel)).symm.trans (by decide +kernel)
  have d : (orbit band.word 62357315).cell = (540,301) :=
    ((walk h).2 123 (by decide +kernel)).symm.trans (by decide +kernel)
  have e : (orbit band.word 62357315).heading = .east := step_back 62357314 539 301 c d
  have f : (orbit band.word 62357191).heading ≠ .east := by
    have m : neighbour (orbit band.word 62357190).cell (orbit band.word 62357191).heading = (538,303) := (motion 62357190).symm.trans b
    intro east
    rw [a,east] at m
    exact (by decide : neighbour (539,303) .east ≠ (538,303)) m
  have diff : ¬ SameHead band 124 62357191 :=
    fun same => f (same.symm.trans e)
  refine ⟨by decide,?_,⟨?_,diff⟩,fun t l u => by omega,fun eq => diff (congrArg Reading.heading eq)⟩
  · change (orbit band.word 62357314).cell ≠ shift band.drift 1 (orbit band.word 62357190).cell
    rw [c,a]; decide +kernel
  · change (orbit band.word 62357315).cell = shift band.drift 1 (orbit band.word 62357191).cell
    rw [d,b]; decide +kernel

theorem classified : Classified band TurmiteInterop.blank 62357192 124 1 true :=
  classify (observations h) (by decide) (by decide) (walk h) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem runs : boxes claim := by
  have find : ((List.range 124).all fun i =>
      (plan.find? (fun g => decide (g.lo ≤ i ∧ i < g.stop))).isSome) = true := by decide +kernel
  refine ⟨panelAt broad plan,?_,by decide +kernel⟩
  intro i hi
  obtain ⟨g,e⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp find i (List.mem_range.mpr hi))
  have m := List.mem_of_find?_eq_some e
  have valid := List.find?_some e
  obtain ⟨lo,up⟩ := of_decide_eq_true valid
  unfold panelAt
  rw [e]
  exact hulls (entrance h) g m i lo up

def result : Short16.Entry := by
  refine ⟨claim,(538,303),.south,plan[0].box,by decide,by decide,Opposite.SameRule.primitive,
    alternative,classified h,boundary h,observations h,?_,?_,runs h,previous_cell h,?_,?_⟩
  · exact (multiples (entrance h) 0 1 (by decide)).mpr (by unfold Clear; decide +kernel)
  · exact fun S ok => ((any_lag (entrance h) S).mp ok).1
  · exact (entrance h).heading
  · exact hulls (entrance h) plan[0] (List.getElem_mem _) 0 (by decide) (by decide)

end AtlasFrontier.SwitchGuard.SwitchRecord
