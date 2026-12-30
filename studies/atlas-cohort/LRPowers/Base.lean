import LRPowers.Counts

/-! LR and all of its literal powers. The staircase region is closed
under forward translation and the *unreduced* visit counts match on it. -/

namespace AtlasFrontier.LRPowers
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
attribute [local irreducible] orbit

abbrev drift : Cell := (2,-2)
abbrev rule (k : Nat) (hk : 0 < k) := Short.power root k hk

def band (k : Nat) (hk : 0 < k) : Zone :=
  { Verified.LR.band with word := rule k hk }

variable {k : Nat} (hk : 0 < k)

theorem root_events : Translation.Events root drift 104 9977 :=
  readings_of_entrance Verified.LR.evidence.continuation Verified.LR.entry

theorem root_clock : Translation.Join root drift 104 9976 := by
  refine ⟨by decide,by decide,fun h => Verified.LR.classified.allowed h,?_,?_,?_,root_events⟩
  · change (orbit (rule 1 (by decide)) 10079).cell ≠
      shift drift 1 (orbit (rule 1 (by decide)) 9975).cell
    rw [(count10079.state 1 (by decide)).1,(count9975.state 1 (by decide)).1]
    decide +kernel
  · change (orbit (rule 1 (by decide)) 10080).cell =
      shift drift 1 (orbit (rule 1 (by decide)) 9976).cell
    rw [(count10080.state 1 (by decide)).1,(count9976.state 1 (by decide)).1]
    decide +kernel
  · intro eq
    have h := congrArg PowerTransfer.side eq
    change PowerTransfer.side (orbit (rule 1 (by decide)) 10080).heading =
      PowerTransfer.side (orbit (rule 1 (by decide)) 9976).heading at h
    rw [(count10080.state 1 (by decide)).2.1,(count9976.state 1 (by decide)).2.1] at h
    exact (by decide +kernel : at10080.heading ≠ at9976.heading) h

/-- The existing power projection fixes both components of the physical pose. -/
theorem projected (t : Nat) :
    (orbit (rule k hk) t).cell = (orbit root t).cell ∧
    (orbit (rule k hk) t).heading = (orbit root t).heading := by
  have h := Short.projected root k hk t
  rw [Memory.walk_blank,Memory.walk_blank] at h
  exact ⟨h.cell,h.heading⟩

variable {q S : Nat} {v : Cell}

theorem positions (hq : 0 < q) :
    Translation.Positions (rule k hk) v q S ↔ 9976 ≤ S ∧ Allowed 104 drift q v := by
  simp only [Translation.Positions,(projected hk _).1]
  exact root_clock.position_lags hq

theorem poses (hq : 0 < q) :
    Translation.Poses (rule k hk) v q S ↔ 9977 ≤ S ∧ Allowed 104 drift q v := by
  simp only [Translation.Poses,(projected hk _).1,(projected hk _).2]
  exact root_clock.pose_lags hq

theorem turns (hq : 0 < q) :
    (∀ t, S ≤ t → relativeTurn (rule k hk) (t+q) = relativeTurn (rule k hk) t) ↔
      9977 ≤ S ∧ 104 ∣ q := by
  have tr := (positions hk (S := 9976) (v := drift) (by decide : 0 < 104)).mpr
    ⟨by decide,1,by decide,rfl,by decide⟩
  rw [TurnGeometry.turns_iff_pose (by decide : drift ≠ (0,0)) tr]
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨lo,m,_,rfl,_⟩ := (poses hk hq).mp
      (show Translation.Poses (rule k hk) v q S from h)
    exact ⟨lo,m,rfl⟩
  · rintro ⟨lo,m,rfl⟩
    exact ⟨TurmiteInterop.Itinerary.scale drift m,
      (poses hk hq).mpr ⟨lo,m,Nat.pos_of_mul_pos_left hq,rfl,rfl⟩⟩

def path := (Tally.trace grid root 104 at10077).getD []

theorem walk : Path (rule k hk) 10077 104 path :=
  count10077.trace_sound (by decide +kernel) k hk

def safe (z : Cell) := 15 ≤ z.1 ∧ z.2 ≤ 9 ∧
    (16 ≤ z.1 ∨ 0 ≤ z.2) ∧ (17 ≤ z.1 ∨ -1 ≤ z.2)
instance (z : Cell) : Decidable (safe z) := by unfold safe; infer_instance

theorem forward (z : Cell) (h : safe z) (n : Nat) : safe (shift drift n z) := by
  simp only [safe,shift] at *
  omega

private def box : Panel := ⟨15,-22,7,32⟩

theorem count_match (z : Cell) (h : safe z) :
    grid.read at10181.board (shift drift 1 z) = grid.read at10077.board z := by
  have test : (box.cells.all fun y => decide (safe y →
      grid.read at10181.board (shift drift 1 y) = grid.read at10077.board y)) = true := by
    decide +kernel
  by_cases b : box.Inside z
  · exact of_decide_eq_true (List.all_eq_true.mp test _ (box.covers b)) h
  have off : ¬grid.Inside z ∧ ¬grid.Inside (shift drift 1 z) := by
    simp only [Frame.Inside,Panel.Inside,box,grid,safe,shift] at *
    omega
  exact (ite_eq_right off.2).trans (ite_eq_right off.1).symm

theorem matched : Matches safe drift 1 (orbit (rule k hk) 10181) (orbit (rule k hk) 10077) := by
  obtain ⟨c,h⟩ := (poses hk (q := 104) (S := 10077) (v := drift) (by decide)).mpr
    ⟨by decide,1,by decide,rfl,by decide⟩ 10077 (by decide)
  refine ⟨c,h,?_⟩
  intro z hz
  rw [(count10181.state k hk).2.2,(count10077.state k hk).2.2,count_match z hz]

def firstBox : Panel := ⟨15,0,7,10⟩
def nextBox : Panel := ⟨16,-1,8,11⟩

theorem first : Rectangle (rule k hk) 10077 104 drift firstBox := by
  refine Rectangle.of_region (by decide) (by decide) forward (matched hk) ?_ ?_
  · intro z h
    simp only [Panel.Inside,firstBox,safe] at *
    omega
  intro i hi
  have len : i < path.length := by rw [(walk hk).1]; exact hi
  have test : (path.all fun y => decide (firstBox.Inside y)) = true := by decide +kernel
  rw [← (walk hk).2 i len]
  exact of_decide_eq_true (List.all_eq_true.mp test _ (List.getElem_mem len))

theorem events : Translation.Events (rule k hk) drift 104 10077 :=
  (first hk).readings

end AtlasFrontier.LRPowers
