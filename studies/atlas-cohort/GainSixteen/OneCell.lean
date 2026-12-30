import GainSixteen.Pose

/-! A phase test just outside the entrance panel decides the earlier
positional and heading boundaries, conditional on the entrance. -/
namespace AtlasFrontier.GainSixteen
open TurmiteInterop TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Short62 LastFailure.LLRRLLR Ray
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
attribute [local irreducible] orbit

def extra : Cell := (-168,94)

/-- The phases immediately after a right turn in LLRRLLR. -/
def rightPhase (v : Nat) := v = 0 ∨ v = 3 ∨ v = 4

def extraCheck (t : Nat) := rightPhase ((orbit band.word t).symbols extra)

theorem outside : ¬ band.Scope extra := by
  rintro ⟨z,k,flag,eq⟩
  have inside := (exact_mask z).mp flag
  simp only [extra,TurmiteLean.Highways.Frontier.shift,Prod.mk.injEq,band,broad,Panel.Inside]
    at eq inside
  omega

private theorem turn_table (q : Nat) (d : Side) (valid : q < 7)
    (turned : Parity.turn (letter (ant band) q) d = .west) :
    (rightPhase ((q+1)%7) ∧ d = .south) ∨ (¬ rightPhase ((q+1)%7) ∧ d = .north) := by
  have cases : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases d <;>
    first | contradiction | (unfold rightPhase; decide +kernel)

variable {i : Nat} (hit : Arrival (i+2+50))
include hit

/-- The last fifty departures all lie in the panel. The adjacent phase
at the entrance therefore still records the preceding turn. -/
theorem extra_phase :
    (orbit band.word (i+1)).cell = extra ∧
    (orbit band.word (i+2+50)).symbols extra = (old (ant band) blank (i+1) + 1) % 7 := by
  obtain ⟨cell,heading⟩ := initial_pose hit
  have loc : (state (i+1)).cell = extra := by
    apply Reverse.previous_cell (d := .west)
    rw [← heading]
    exact cell.trans (by rw [heading]; rfl)
  refine ⟨?_,?_⟩
  · rw [state_orbit] at loc
    exact loc
  change (PowerTransfer.state (orbit band.word (i+2+50))).symbols extra = _
  rw [← state_orbit,join,reference.prefix (earlier hit) (by decide : 50 ≤ 254),
    LocalReplay.splice_outside _ _ (by decide +kernel)]
  change ink (ant band) blank ((i+1)+1) extra = _
  rw [next_ink,ite_eq_left loc.symm]
  rfl

/-- Both branches specify the headings at i+1 and positions at i. -/
theorem fork :
    (extraCheck (i+2+50) ∧ PowerTransfer.side (orbit band.word (i+1)).heading = .south ∧
      (orbit band.word i).cell = (-168,95)) ∨
    (¬ extraCheck (i+2+50) ∧ PowerTransfer.side (orbit band.word (i+1)).heading = .north ∧
      (orbit band.word i).cell = (-168,93)) := by
  have info := turn_table (old (ant band) blank (i+1)) (state (i+1)).heading
    (read_valid (valid_blank (ant band)) (i+1)) (initial_pose hit).2
  obtain ⟨loc,phase⟩ := extra_phase hit
  have moved : neighbour (state i).cell (state (i+1)).heading = (state (i+1)).cell := rfl
  rw [state_orbit,state_orbit] at moved
  rw [state_orbit] at info
  change neighbour (orbit band.word i).cell (PowerTransfer.side (orbit band.word (i+1)).heading) =
    (orbit band.word (i+1)).cell at moved
  rw [loc] at moved
  unfold extraCheck
  rw [phase]
  rcases info with ⟨test,dir⟩|⟨test,dir⟩
  · left
    refine ⟨test,dir,Reverse.previous_cell (d := .south) ?_⟩
    exact (by rw [← show PowerTransfer.side (orbit band.word (i+1)).heading = .south from dir,
      moved,show PowerTransfer.side (orbit band.word (i+1)).heading = .south from dir]; rfl)
  · right
    refine ⟨test,dir,Reverse.previous_cell (d := .north) ?_⟩
    exact (by rw [← show PowerTransfer.side (orbit band.word (i+1)).heading = .north from dir,
      moved,show PowerTransfer.side (orbit band.word (i+1)).heading = .north from dir]; rfl)

/-- The cell test is necessary as well as sufficient for this boundary.
No claim that both branches are reached from blank is needed. -/
theorem boundary_iff :
    Boundary band 204 (i+1) (i+2+50) ↔ extraCheck (i+2+50) := by
  obtain ⟨first,second,heading⟩ := later_pose hit
  have loc := (extra_phase hit).1
  rw [show i+2+202=i+204 by omega] at first
  rw [show i+2+203=i+1+204 by omega] at second heading
  constructor
  · intro bd
    rcases fork hit with ⟨yes,_⟩|⟨_,_,cell⟩
    · exact yes
    exfalso
    apply bd.before
    unfold Aligned
    rw [Nat.add_sub_cancel,first,cell]
    decide +kernel
  intro test
  rcases fork hit with ⟨_,dir,cell⟩|⟨no,_⟩
  · refine ⟨by omega,?_,⟨?_,?_⟩,middle hit,previous hit⟩
    · unfold Aligned
      rw [Nat.add_sub_cancel,first,cell]
      decide +kernel
    · unfold Aligned
      rw [second,loc]
      decide +kernel
    · intro same
      unfold SameHead at same
      rw [same,dir] at heading
      contradiction
  · exact False.elim (no test)

def claimAt (j : Nat) : Claim :=
  { GainOnly.claim with pos := j+1, obs := j+2+50 }

/-- This equivalence covers the full claim, including the all-lag
classification and rectangle tail. The entrance date may vary. -/
theorem proved_iff : Proved (claimAt i) ↔ extraCheck (i+2+50) := by
  refine ⟨fun h => (boundary_iff hit).mp h.boundary,fun test => ?_⟩
  refine ⟨(by decide : 0 < GainOnly.claim.lag), (by decide : GainOnly.claim.drift ≠ (0,0)),
    (by decide +kernel : AtlasCohort.primitive GainOnly.claim.word.turns = true),
    alt_sound (c := GainOnly.claim) (by decide +kernel),
    classified hit,(boundary_iff hit).mpr test,(evidence hit).2.2,?_,?_⟩
  · exact final_interval (p := 204) (schedule hit) (h := 48) (by decide +kernel)
  obtain ⟨f,h⟩ := (wrap hit).exists_windows
  exact ⟨f,fun j hj => h j (Nat.le_of_lt hj),((wrap hit).all f h).2.2.2.2.1⟩

omit hit in
theorem claim_iff (arrival : Arrival 80669075) :
    Proved GainOnly.claim ↔ extraCheck 80669075 :=
  proved_iff (i := 80669023) arrival

end AtlasFrontier.GainSixteen
