import PilotSixteen.SixteenData
import PilotSixteen.Margins
import TurmiteInterop.GuardedReplay
import Mega

/-! A second use of the endpoint. Four empty margins and four witnesses
certify the smallest rectangular enclosure of the support and of the
earlier positions. The general implication uses the mixed-word
history result to account for cells whose phase may have wrapped around. -/
namespace AtlasFrontier.PilotSixteen
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open Mega (zeroStrip zeroStrip_sound)
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false
attribute [local irreducible] walk

abbrev checkpoint := decode grid6 at16777216

theorem mixed : ∃ i, i < rule.turns.length ∧ letter rule 0 ≠ letter rule i :=
  ⟨2,by decide,by decide⟩

theorem region {s : Snapshot} {z : Cell}
    (nz : (decode grid6 s).symbols z ≠ 0) :
    -176 ≤ z.1 ∧ z.1 < 176 ∧ -192 ≤ z.2 ∧ z.2 < 176 := by
  have inBox : grid6.Inside z := by
    by_cases h : grid6.Inside z
    · exact h
    · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
  exact inBox

theorem west_strip : zeroStrip checkpoint (-176) (-192) 2 368 = true := by decide +kernel
theorem east_strip : zeroStrip checkpoint 155 (-192) 21 368 = true := by decide +kernel
theorem south_strip : zeroStrip checkpoint (-174) (-192) 329 16 = true := by decide +kernel
theorem north_strip : zeroStrip checkpoint (-174) 165 329 11 = true := by decide +kernel

theorem edges : checkpoint.symbols (-174,94) = 1 ∧ checkpoint.symbols (154,0) = 2 ∧
    checkpoint.symbols (22,-176) = 1 ∧ checkpoint.symbols (-19,164) = 1 := by
  decide +kernel

def Contains (f : Replay.Frame) := f.west ≤ -174 ∧ 154 < f.west+f.width ∧
  f.south ≤ -176 ∧ 164 < f.south+f.height

theorem support_iff (f : Replay.Frame) :
    (∀ z, checkpoint.symbols z ≠ 0 → f.Inside z) ↔ Contains f := by
  constructor
  · intro h
    obtain ⟨a,b,c,d⟩ := edges
    exact ⟨(h (-174,94) (by rw [a]; decide)).1,
      (h (154,0) (by rw [b]; decide)).2.1,
      (h (22,-176) (by rw [c]; decide)).2.2.1,
      (h (-19,164) (by rw [d]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside := region nz
    have a := mt (zeroStrip_sound west_strip z) nz
    have b := mt (zeroStrip_sound east_strip z) nz
    have c := mt (zeroStrip_sound south_strip z) nz
    have d := mt (zeroStrip_sound north_strip z) nz
    unfold Contains at bounds
    unfold Replay.Frame.Inside
    omega

theorem whole_path (h : walk rule blank 16777216 = checkpoint) (f : Replay.Frame)
    (hf : Contains f) : ∀ i, i ≤ 16777216 → f.Inside (pos rule blank i) := by
  apply (history_frame_iff mixed _ _).mpr
  rw [h]
  rintro z (rfl|rfl|nz)
  · unfold Contains at hf
    simp only [Replay.Frame.Inside]
    omega
  · change f.Inside (-114,2)
    unfold Contains at hf
    simp only [Replay.Frame.Inside]
    omega
  · exact (support_iff f).mpr hf z nz

theorem departures_iff (h : walk rule blank 16777216 = checkpoint) (f : Replay.Frame) :
    (∀ i, i < 16777216 → f.Inside (pos rule blank i)) ↔ Contains f := by
  refine ⟨?_,fun ok i hi => whole_path h f ok i (by omega)⟩
  intro bound
  apply (support_iff f).mp
  intro z nz
  apply Classical.byContradiction
  intro outside
  have eq := GuardedReplay.untouched (allow:=fun a => decide (f.Inside a)) (z:=z)
    (w:=rule) (s:=blank) (n:=16777216)
    (fun i hi => decide_eq_true (bound i hi)) (decide_eq_false outside)
  rw [h] at eq
  exact nz eq

theorem minimum (f : Replay.Frame) (h : Contains f) :
    329 ≤ f.width ∧ 341 ≤ f.height ∧
    (f.width % 16 = 0 → 336 ≤ f.width) ∧ (f.height % 16 = 0 → 352 ≤ f.height) := by
  unfold Contains at h
  omega

end AtlasFrontier.PilotSixteen
