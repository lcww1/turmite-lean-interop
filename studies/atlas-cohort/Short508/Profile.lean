import Frontier6668.Frequency
import Short508.Alphabet
import Short508.Sections
import Short508.LLLLLRLLLLRLLLLL

/-! A primitive word with exactly four nontrivial translation classes.
Only departures from visited sites matter. No constraints are asserted
for holes in the strip or for unvisited cells outside it. -/
namespace AtlasFrontier.Short508.Choices
open TurmiteInterop TurmiteInterop.Itinerary
open Alphabet Sections LLLLLRLLLLRLLLLL
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

abbrev w := ant band
abbrev X := pos w blank

def plan : Plan w blank :=
  ⟨398006,2320,(6,-6),valid_blank _,by decide,by decide,
    proved.classified.translates,proved.classified.least.2⟩

private theorem walk :
    path = (List.range 2320).map fun i => X (398006+i) := by
  have h : LastFailure.Path band.word 398006 2320 path :=
    LastFailure.trace_sound seg398006 (by decide +kernel)
  have link (i : Nat) :
      TurmiteLean.Highways.Frontier.runFrom band.word TurmiteLean.Highways.blank i =
      TurmiteLean.Highways.orbit band.word i := by
    have e := TurmiteLean.Highways.Frontier.run_orbit band.word 0 i
    rw [Nat.zero_add] at e
    exact e
  apply List.ext_getElem
  · simp only [h.1,List.length_map,List.length_range]
  intro i hi _
  rw [List.getElem_map,List.getElem_range,h.2]
  exact (congrArg TurmiteLean.Highways.State.cell (link _)).symm.trans
    (physical band.word TurmiteLean.Highways.blank _).symm

private theorem first {t : Nat} (lo : 398006 ≤ t) (hi : t < 398006+2320) :
    18 ≤ (X t).1 ∧ (X t).1 ≤ 33 := by
  have chk : (path.all fun z => decide (18 ≤ z.1 ∧ z.1 ≤ 33)) = true := by decide +kernel
  rw [walk] at chk
  refine of_decide_eq_true (List.all_eq_true.mp chk _ ?_)
  exact List.mem_map.mpr ⟨t-398006,List.mem_range.mpr (by omega),congrArg X (by omega)⟩

private theorem tail {t : Nat} (ht : 398006 ≤ t) :
    let k : Int := ↑((t-398006)/2320)
    18+6*k ≤ (X t).1 ∧ (X t).1 ≤ 33+6*k := by
  let i := 398006+(t-398006)%2320
  have a := first (t:=i) (by unfold i;omega) (by unfold i;omega)
  have step : X t = shift (scale (6,-6) ((t-398006)/2320)) (X i) := by
    have eq := iterate plan.tr ((t-398006)/2320) i (by change 398006 ≤ i;unfold i;omega)
    exact (congrArg X (show t = i+2320*((t-398006)/2320) by unfold i;omega)).trans eq
  simp only [step,shift,scale]
  omega

/-- Section i has 54+6i ≤ x ≤ 59+6i. -/
theorem ready : Ready plan 9 4 := by
  constructor
  · change plan.Clear 407286
    refine ⟨by decide,fun t late u hu e => ?_⟩
    change u ≤ 398006+2320 at hu
    change X u = X t at e
    have a := tail (t:=t) (by omega)
    by_cases pre : u < 398006
    · have b := seg398006.bounded u pre
      rw [Replay.Frame.start] at b
      have upper : (X u).1 < 34 := b.2.1
      rw [e] at upper
      omega
    have b := tail (t:=u) (by omega)
    rw [e] at b
    omega
  · intro t lo hi
    have a := first (t:=t) lo hi
    change copyIndex (6,-6) (X t) + 4 ≤ 9
    simp only [copyIndex,show ¬ ((6:Int) = 0) by decide,ite_false]
    omega

def active : List Cell := [(0,-50),(0,-28),(2,-30),(4,-32)]
def allows (k : Cell) (a : Nat) := if k ∈ active then permitted a else a = 0

def keys := path.reverse.map (driftKey (6,-6))

theorem keys_eq : plan.keys = keys := by
  unfold keys
  rw [walk]
  rfl

theorem five {k : Cell} (key : k ∈ active) : plan.keys.count k = 5 := by
  have chk : (active.all fun z => decide (keys.count z = 5)) = true := by decide +kernel
  rw [keys_eq]
  exact of_decide_eq_true (List.all_eq_true.mp chk _ key)

theorem occurs {k : Cell} (key : k ∈ active) : k ∈ plan.keys :=
  List.count_pos_iff.mp (by rw [five key]; decide)

private theorem cover : Frequency.covers keys 6 (fun z => decide (z ∈ active)) = true :=
  by decide +kernel

theorem six {k : Cell} (hk : k ∈ plan.keys) (other : k ∉ active) :
    6 ≤ plan.keys.count k := by
  rw [keys_eq] at hk ⊢
  refine Nat.le_of_not_lt fun lt => other ?_
  exact of_decide_eq_true (Frequency.sound cover (List.count_pos_iff.mpr hk) lt)

theorem visits {k : Cell} (key : k ∈ active) (i j : Nat) :
    (∃ t, X t = site plan 9 i k ∧ rank X (site plan 9 i k) t = j) ↔ j < 5 := by
  rw [← five key]
  exact ready.frequency (occurs key) i j

theorem exact_phase {k : Cell} (hk : k ∈ plan.keys) (i a : Nat) :
    Fits w blank (site plan 9 i k) a ↔ allows k a := by
  rw [ready.fits hk]
  change (a < 16 ∧ Agrees w (plan.keys.count k) a) ↔ _
  by_cases key : k ∈ active
  · rw [allows,ite_eq_left key,five key,← Short62.phase_iff]
    have test : ∀ x : Fin 16, Short62.phase band 5 x.val = true ↔ permitted x.val := by decide +kernel
    refine ⟨fun h => (test ⟨a,h.1⟩).mp h.2,fun h => ?_⟩
    have lt : a < 16 := by unfold permitted at h;omega
    exact ⟨lt,(test ⟨a,lt⟩).mpr h⟩
  rw [allows,ite_eq_right key]
  constructor
  · rintro ⟨lt,ok⟩
    have b := six hk key
    have test : ∀ x : Fin 16, Short62.phase band 6 x.val = true → x.val = 0 :=
      by decide +kernel
    exact test ⟨a,lt⟩ ((Short62.phase_iff ..).mpr (fun j h => ok j (by omega)))
  rintro rfl
  exact ⟨by decide,fun j _ => by rw [Nat.zero_add]⟩

end AtlasFrontier.Short508.Choices
