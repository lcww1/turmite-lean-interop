import Gap328.Classification
import Bridge172.Separation

/-! The visit theorem's sharp separation cut is later than rectangle
permanence. The separating southeast set is a union of four quadrants. -/
namespace AtlasFrontier.Gap328
open TurmiteInterop TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier hiding shift
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

def safe (z : Cell) : Prop :=
  (52 ≤ z.1 ∧ z.2 ≤ -66) ∨ (53 ≤ z.1 ∧ z.2 ≤ -65) ∨
  (54 ≤ z.1 ∧ z.2 ≤ -64) ∨ (63 ≤ z.1 ∧ z.2 ≤ -62)
instance : DecidablePred safe := fun z => by unfold safe; infer_instance

theorem southeast : Corner.Closed true false safe := by
  intro z hz y hx hy
  simp only [Corner.orient,Bool.false_eq_true,ite_false,ite_true,safe] at *
  omega

theorem stable (z : Cell) (mem : safe z) : safe (shift (2,-2) z) := by
  apply southeast _ mem
  all_goals simp [Corner.orient,shift] <;> omega

theorem mixed : ∃ i, i < (ant band).turns.length ∧ letter (ant band) 0 ≠ letter (ant band) i :=
  ⟨2,by decide⟩

def inspection : Panel := ⟨52,-80,28,19⟩

theorem field :
    (inspection.cells.all fun z => decide (safe z → grid.read at508729.board z = 0)) =
      true := by decide +kernel

theorem blank_field {z : Cell} (hz : safe z) : grid.read at508729.board z = 0 := by
  by_cases mem : grid.Inside z
  · have inside : inspection.Inside z := by
      change (⟨-64,-80,144,160,4⟩ : Replay.Frame).Inside z at mem
      simp only [safe,inspection,Panel.Inside,Replay.Frame.Inside] at *
      omega
    exact of_decide_eq_true (List.all_eq_true.mp field _ (inspection.covers inside)) hz
  simp [Replay.Frame.read,mem]

/-- Include the departure at 508729 when certifying avoidance. -/
theorem after :
    TurmiteInterop.walk (ant band) blank 508730 = step (ant band) (grid.decode at508729) :=
  seg508729.resume 1

theorem blank_after {z : Cell} (hz : safe z) :
    (step (ant band) (grid.decode at508729)).symbols z = 0 := by
  have miss : z ≠ (grid.decode at508729).cell := by
    rintro rfl
    exact (by decide +kernel : ¬safe (grid.decode at508729).cell) hz
  simp only [step,ite_eq_right miss]
  exact blank_field hz

abbrev X := pos (ant band) blank
def moved (i : Nat) := shift (scale (2,-2) (i/328)) (path[i%328]?.getD (0,0))

theorem repeat_cell : moved 255 = (62,-62) ∧ moved 1011 = (62,-62) := by decide +kernel

theorem inside :
    ((List.range 328).all fun i => decide (safe (moved (1012+i)))) = true := by decide +kernel

attribute [local irreducible] TurmiteLean.Highways.orbit TurmiteInterop.walk

theorem block_eq : path = (List.range 328).map fun i => X (508401+i) := by
  apply List.ext_getElem
  · simp only [walk.1,List.length_map,List.length_range]
  intro i hi _
  rw [List.getElem_map,List.getElem_range,walk.2]
  change _ = (TurmiteInterop.walk (PowerTransfer.word band.word)
    (PowerTransfer.state TurmiteLean.Highways.blank) (508401+i)).cell
  rw [PowerTransfer.walk_eq,TurmiteLean.Highways.Memory.walk_blank]
  rfl

theorem moved_eq (i : Nat) : X (508401+i) = moved i := by
  have tr : Translates (ant band) blank 508401 328 (2,-2) := classified.translates
  have base : path[i%328]?.getD (0,0) = X (508401+i%328) := by
    simp [block_eq,Nat.mod_lt i (by decide : 0 < 328)]
  have h := iterate tr (i/328) (508401+i%328) (by omega)
  rw [Nat.add_assoc,Nat.mod_add_div] at h
  rw [moved,base]
  exact h

theorem twice : X 508656 = (62,-62) ∧ X 509412 = (62,-62) :=
  ⟨(moved_eq 255).trans repeat_cell.1,(moved_eq 1011).trans repeat_cell.2⟩

theorem later_block (i : Nat) (hi : i < 328) : safe (X (509413+i)) := by
  have hz := of_decide_eq_true (List.all_eq_true.mp inside _ (List.mem_range.mpr hi))
  rw [show 509413+i = 508401+(1012+i) by omega,moved_eq]
  exact hz

theorem clear_iff {h : Plan (ant band) blank}
    (n : h.N = 508401) (p : h.p = 328) (K : Nat) :
    h.Clear K ↔ 509413 ≤ K := by
  have tr : Translates (ant band) blank 508401 328 (2,-2) := classified.translates
  have off : ¬safe (X 508730) := by
    unfold X pos
    rw [after]
    decide +kernel
  have zero : ∀ z, safe z → ink (ant band) blank 508730 z = 0 := by
    intro z hz
    unfold ink
    rw [after]
    exact blank_after hz
  rw [Plan.Clear,n,p]
  exact first_clear_of_corner (L := 509412) tr (by decide) (by decide) southeast
    mixed (by decide) off zero ⟨508656,by decide,twice.1.trans twice.2.symm⟩
    later_block stable K

theorem sharp :
    ∃ h : Plan (ant band) blank, h.N = 508401 ∧ h.p = 328 ∧ h.v = (2,-2) ∧
    (∀ K, h.Clear K ↔ 509413 ≤ K) ∧
    ∀ K, 509413 ≤ K → h.MinimumVisits K 1 := by
  obtain ⟨h,n,p,v,all⟩ := classified.visits
  have cut := clear_iff n p
  exact ⟨h,n,p,v,cut,fun K k => all K ((cut K).mpr k)⟩

/-- Starting the plan one step earlier at the positional onset gives
the same sharp cut. The early witness still belongs to the shorter prefix. -/
theorem sharp_position :
    ∃ h : Plan (ant band) blank, h.N = 508400 ∧ h.p = 328 ∧ h.v = (2,-2) ∧
    (∀ K, h.Clear K ↔ 509413 ≤ K) ∧
    ∀ K, 509413 ≤ K → h.MinimumVisits K 1 := by
  have tr : Translates (ant band) blank 508400 328 (2,-2) := by
    intro t ht
    by_cases e : t = 508400
    · subst t
      change X 508728 = shift (2,-2) (X 508400)
      unfold X pos
      rw [seg508728.from_blank.1,seg508400.from_blank.1]
      decide +kernel
    exact classified.translates t (by omega)
  let h : Plan (ant band) blank := ⟨508400,328,(2,-2),valid_blank _,positive,moves,tr,classified.least.2⟩
  obtain ⟨g,n,p,_,cut,visits⟩ := sharp
  refine ⟨h,rfl,rfl,rfl,fun K => ?_,fun K hk => ?_⟩
  · rw [Plan.Clear]
    have n' : h.N = 508400 := rfl
    have p' : h.p = 328 := rfl
    constructor
    · rintro ⟨_,sep⟩
      apply Nat.le_of_not_lt
      intro lt
      exact sep 509412 (by omega) 508656 (by omega) (twice.1.trans twice.2.symm)
    intro hk
    have after := (cut K).mpr hk
    exact ⟨by omega,fun t ht u hu => after.2 t ht u (by omega)⟩
  · have eq : h.p = g.p := p.symm
    simpa only [Plan.MinimumVisits,eq] using visits K hk

end AtlasFrontier.Gap328
