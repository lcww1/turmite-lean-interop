import Clear100.Sharp

/-! The last site shared with the initial path disappears from the
nonzero support on the very move that gives the first clear cut. -/
namespace AtlasFrontier.Erasure
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open Mega56Handoff (grid cut)
open Mega100.Times (Prior X atCut)
open Clear100 (safe moved)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000
set_option Elab.async false
attribute [local irreducible] walk

def site : Cell := (-305,-191)
def below (z : Cell) := z.1 ≤ -305 ∧ z.2 ≤ -191
instance (z : Cell) : Decidable (below z) := by unfold below; infer_instance

theorem sw : Corner.Closed false false below := by
  intro z hz y hx hy
  simp [Corner.orient] at hx hy
  unfold below at *
  omega

theorem empty (z : Cell) (hz : below z) :
    read grid (cut 11 (by decide)).board z = 0 := by
  by_cases mem : grid.Inside z
  · have checked : (Clear100.inspection.cells.all fun x =>
        decide (below x → read grid (cut 11 (by decide)).board x = 0)) = true := by
      unfold below
      decide +kernel
    have inside : Clear100.inspection.Inside z := by
      change (⟨-317,-275,595,557,4⟩ : Replay.Frame).Inside z at mem
      simp only [below,Clear100.inspection,TurmiteLean.Highways.Frontier.Panel.Inside,
        Replay.Frame.Inside] at *
      omega
    exact of_decide_eq_true (List.all_eq_true.mp checked _ (Clear100.inspection.covers inside)) hz
  simp [SparseReplay.read,mem]

theorem visits : rank moved site 471 = 15 ∧ moved 471 = site := by decide +kernel

private theorem blank_history {n : Nat} (h : ∀ i, i < n → X i ≠ site) :
    rank X site n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rank,ite_eq_right (Ne.symm (h n (by omega)))]
    exact ih (fun i hi => h i (by omega))

variable (pre : Prior)
include pre

theorem clean : rank X site 102375435 = 0 := by
  have eq : walk (ant band) blank 102375435 = decode grid (cut 11 (by decide)) :=
    (atCut pre 11 (by decide)).from_blank.1
  have endpt : ¬ below (X 102375435) := by
    unfold X pos
    rw [eq]
    unfold below
    decide +kernel
  have zero : ∀ z, below z → ink (ant band) blank 102375435 z = 0 := by
    intro z hz
    rw [ink,eq]
    exact empty z hz
  apply blank_history
  intro i hi e
  exact sw.untouched Clear100.mixed (by unfold below; decide) endpt zero i hi
    (show below (X i) by rw [e];unfold below site;decide)

theorem since (i : Nat) : rank X site (102375435+i) = rank moved site i := by
  induction i with
  | zero => exact clean pre
  | succ i ih =>
    rw [← Nat.add_assoc,rank,rank,Clear100.moved_eq pre,ih]

theorem forever (t : Nat) (ht : 102375907 ≤ t) : rank X site t = 16 ∧
    ink (ant band) blank t site = 0 := by
  have count : rank X site t = 16 := by
    induction ht with
    | refl =>
      change rank X site (102375435+472) = 16
      rw [since pre]
      change rank moved site (471+1) = 16
      rw [rank,visits.2,ite_eq_left rfl,visits.1]
    | @step t h ih =>
      have ne : site ≠ X t := by
        intro e
        have p := Clear100.later pre _ h
        rw [← e] at p
        exact (by unfold safe site;decide : ¬ safe site) p
      rw [rank,ite_eq_right ne,ih]
  refine ⟨count,?_⟩
  rw [ink_rank (valid_blank _) (X := X) (fun _ _ => rfl),count]
  rfl

theorem disappears : X 102375906 = site ∧ rank X site 102375906 = 15 ∧
    ink (ant band) blank 102375906 site = 15 ∧
    ∀ t, 102375907 ≤ t → rank X site t = 16 ∧ ink (ant band) blank t site = 0 := by
  have n : rank X site 102375906 = 15 := (since pre 471).trans visits.1
  refine ⟨(Clear100.twice pre).2,n,?_,forever pre⟩
  rw [ink_rank (valid_blank _) (X := X) (fun _ _ => rfl),n]
  rfl
end AtlasFrontier.Erasure
