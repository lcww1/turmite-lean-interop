import SingleRight.Lags
import Frontier.Classification
import Cohort.Primitive

/-! Interop transfer and the complete histogram modulo the *full*
displacement. The initial tape and the later comparison tapes have
different quantifiers. Only the reference tape is required to be blank. -/
namespace AtlasFrontier.SingleRight
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false
attribute [local irreducible] TurmiteLean.Highways.orbit
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def band (k : Nat) : TurmiteLean.Highways.Frontier.Zone := ⟨box,0xfffff,rule k,delta⟩

theorem primitive (k : Nat) : AtlasCohort.primitive (rule k).turns = true := by
  rw [AtlasCohort.primitive_iff]
  rintro ⟨b,n,h,eq⟩
  have count (j : Nat) : (TurmiteLean.Highways.Short.blocks b j).count .right =
      j * b.turns.count .right := by
    induction j with
    | zero => simp [TurmiteLean.Highways.Short.blocks]
    | succ j ih =>
      unfold TurmiteLean.Highways.Short.blocks at *
      rw [List.replicate_succ,List.flatten_cons,List.count_append,ih,Nat.succ_mul,Nat.add_comm]
  have once := count n
  rw [eq] at once
  simp [rule,List.count_replicate] at once
  by_cases z : b.turns.count .right = 0
  · rw [z,Nat.mul_zero] at once
    omega
  have := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero z)
  omega

private theorem exact_state (k t : Nat) :
    walk (ant (band k)) blank t = PowerTransfer.state (track k t) := by
  change walk (PowerTransfer.word (rule k)) (PowerTransfer.state TurmiteLean.Highways.blank) t = _
  rw [PowerTransfer.walk_eq,TurmiteLean.Highways.Memory.walk_blank]

private theorem sides {a b : TurmiteLean.Side} :
    PowerTransfer.side a = PowerTransfer.side b ↔ a = b := by
  cases a <;> cases b <;> simp [PowerTransfer.side]

theorem translates_iff (u T q : Nat) (v : Cell) (posq : 0 < q) :
    Translates (ant (band (u+3))) blank T q v ↔ pathStart (u+3) ≤ T ∧ Allowed (u+3) q v := by
  rw [← position_lags u T q v posq]
  unfold Translates Translation.Positions pos
  simp only [exact_state,track,PowerTransfer.state,shift,TurmiteLean.Highways.Frontier.shift,
    Int.natCast_one,Int.one_mul]

theorem repeats_iff (u T q : Nat) (v : Cell) (posq : 0 < q) :
    Repeats (ant (band (u+3))) blank T q v ↔ eventStart (u+3) ≤ T ∧ Allowed (u+3) q v := by
  rw [← event_lags u T q v posq]
  unfold Repeats Translation.Events pos dir old
  simp only [exact_state,track,State.read,PowerTransfer.state,sides,shift,
    TurmiteLean.Highways.State.observe,TurmiteLean.Highways.State.read,
    TurmiteLean.Highways.Frontier.translate,TurmiteLean.Highways.Frontier.shift,
    Int.natCast_one,Int.one_mul,TurmiteLean.Highways.Reading.mk.injEq]

theorem allowed (k : Nat) : Allowed k (period k) delta := ⟨0,by simp,rfl⟩

def plan (u T : Nat) (h : pathStart (u+3) ≤ T) : Plan (ant (band (u+3))) blank where
  N := T
  p := period (u+3)
  v := delta
  positive := (rectangle u).positive
  moves := (rectangle u).moves
  valid := valid_blank _
  tr := (translates_iff u T _ _ (rectangle u).positive).mpr ⟨h,allowed _⟩
  minimal := by
    rintro q ⟨hq,v,_,S,tr⟩
    obtain ⟨n,e,_⟩ := ((translates_iff u S q v hq).mp tr).2
    rw [e]
    exact Nat.le_mul_of_pos_right _ (by omega)

/-- A sliding block has the same counts in every drift class. -/
theorem slide {x : Nat → Cell} {v : Cell} {B p : Nat} (hv : v ≠ (0,0))
    (tr : ∀ t, B ≤ t → x (t+p) = shift v (x t)) (z : Cell) (T : Nat) (h : B ≤ T) :
    ((block x T p).map (driftKey v)).count z =
    ((block x B p).map (driftKey v)).count z := by
  induction h with
  | refl => rfl
  | @step t ht ih =>
    refine Eq.trans ?_ ih
    have key : driftKey v (x (t+p)) = driftKey v (x t) := by
      rw [tr t ht]
      simpa [scale] using driftKey_shift hv (x t) 1
    let f := fun i => driftKey v (x (t+i))
    have e : (List.range p).map f ++ [f p] = f 0 :: ((List.range p).map fun i => f (i+1)) := by
      rw [← List.map_singleton,← List.map_append,← List.range_succ,List.range_succ_eq_map]
      simp [Function.comp_def]
    have c := congrArg (List.count z) e
    simp only [List.count_append,List.count_cons,f,Nat.add_zero,key,List.count_nil,Nat.zero_add] at c
    simp only [block,List.map_reverse,List.map_map,List.count_reverse,Function.comp_def,Nat.succ_add]
    simp only [Nat.add_succ] at c
    omega

/-- Entries are k-dependent counts written as constant + slope * (k−3).
The coordinates are the canonical representatives for drift (-2,-2). -/
def bins : List (Cell × Aff) :=
  [((0,-5),⟨3,1⟩),((0,-4),⟨8,2⟩),((0,-3),⟨8,2⟩),((0,-2),⟨5,2⟩),((0,-1),⟨2,1⟩),
   ((1,-4),⟨3,1⟩),((1,-3),⟨8,2⟩),((1,-2),⟨8,2⟩),((1,-1),⟨5,2⟩),((1,0),⟨2,1⟩)]

def freq (z : Cell) : Aff := (bins.lookup z).getD zero

private theorem table_ok :
    (box.cells.all fun x => let z := driftKey delta x
      decide (total (fun y => driftKey delta y == z) gate cycle = freq z)) = true ∧
    (bins.all fun a => decide (a.1 ∈ box.cells.map (driftKey delta)) &&
      Aff.le ⟨2,1⟩ (freq a.1)) = true := by decide +kernel

private theorem recorded (z : Cell) (h : freq z ≠ zero) : z ∈ bins.map Prod.fst := by
  by_cases mem : z ∈ bins.map Prod.fst
  · exact mem
  have e : bins.lookup z = none := by
    apply List.lookup_eq_none_iff.mpr
    exact fun p hp => by simpa using (show z ≠ p.1 from fun eq => mem (List.mem_map.mpr ⟨p,hp,eq.symm⟩))
  exact False.elim (h (by simp [freq,e]))

private theorem at_gate (u : Nat) (z : Cell) :
    ((sites (u+3) (track (u+3) (entry (u+3))) (period (u+3))).map (driftKey delta)).count z =
    (freq z).val u := by
  by_cases mem : z ∈ box.cells.map (driftKey delta)
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    have e := of_decide_eq_true (List.all_eq_true.mp table_ok.1 x hx)
    rw [List.count_eq_countP,List.countP_map,counts,← e]
    rfl
  have absent : freq z = zero := by
    by_cases h : freq z = zero
    · exact h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (recorded z h)
    exact False.elim (mem (of_decide_eq_true (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp table_ok.2 x hx)).1))
  rw [absent,val_zero]
  apply List.count_eq_zero_of_not_mem
  intro h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  rw [TurmiteLean.Highways.Frontier.run_orbit] at mem
  exact mem (List.mem_map_of_mem (box.covers (box_covers u _ (List.mem_range.mp hi))))

theorem histogram (u T : Nat) (h : pathStart (u+3) ≤ T) (z : Cell) :
    (plan u T h).keys.count z = (freq z).val u := by
  let ref := plan u (pathStart (u+3)) (Nat.le_refl _)
  have tr : ∀ t, pathStart (u+3) ≤ t → pos (ant (band (u+3))) blank (t+period (u+3)) =
      shift delta (pos (ant (band (u+3))) blank t) := ref.tr
  have lo : pathStart (u+3) ≤ entry (u+3) := by unfold pathStart entry; omega
  refine (slide (rectangle u).moves tr z T h).trans ((slide (rectangle u).moves tr z _ lo).symm.trans ?_)
  simp only [block,pos,exact_state,PowerTransfer.state,List.map_reverse,List.count_reverse]
  simpa only [sites,TurmiteLean.Highways.Frontier.run_orbit,track] using at_gate u z

theorem minimum (u T : Nat) (h : pathStart (u+3) ≤ T) :
    checkMinimum (plan u T h).keys (u+2) = true := by
  apply checkMinimum_iff.mpr
  constructor
  · intro z hz
    have pos := List.count_pos_iff.mpr hz
    rw [histogram] at pos ⊢
    have nz : freq z ≠ zero := fun e => by rw [e,val_zero] at pos; omega
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (recorded z nz)
    have e := Aff.bound (Bool.and_eq_true_iff.mp (List.all_eq_true.mp table_ok.2 a ha)).2 u
    simpa [Aff.val,Nat.add_comm] using e
  · have e : (plan u T h).keys.count (0,-1) = u+2 := by
      rw [histogram,show freq (0,-1) = ⟨2,1⟩ by decide +kernel]
      simp [Aff.val,Nat.add_comm]
    exact ⟨(0,-1),List.count_pos_iff.mp (by rw [e]; omega),e⟩

end AtlasFrontier.SingleRight
