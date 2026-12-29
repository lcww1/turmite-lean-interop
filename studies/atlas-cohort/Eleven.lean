import Eleven.Onsets
import Eleven.Mirror

/-! McNamara's positive witness at onset + 3 periods. In his CSV with
south-positive y the displacement is (−2,−2). Here y increases north. -/
namespace AtlasFrontier.Verified.LLLLLLLLRRR
open TurmiteLean.Highways
set_option autoImplicit false

def reported : Word := ⟨[.right,.right,.right,.right,.right,.right,.right,.right,
    .left,.left,.left],by decide⟩

theorem mcnamara :
    Rectangle reported (178 + 3*156) 156 (-2,2) ⟨-11,5,5,7⟩ :=
  Mirror.rectangle At646.certificate

/-- Reflect in the other direction to reuse the same certificate at the
literal Atlas start, including the conclusion at every intermediate time. -/
theorem returned :
    Rectangle band.word 646 156 (2,2) ⟨7,5,5,7⟩ :=
  Mirror.rectangle mcnamara

theorem mcnamara_events : Events 646 := returned.readings

end AtlasFrontier.Verified.LLLLLLLLRRR

namespace AtlasFrontier.Verified.LLLLLLLLRRR
open TurmiteInterop
set_option autoImplicit false

/-- The *actual* blank walk has least observational lag 156.
The other possibilities in 'result' vary the initial tape. -/
theorem least_observation :
    LeastLag (ObsPeriod (machine (ant band) 10) (encode blank 10)) 156 :=
  (least_period_iff (by decide) (valid_blank (ant band)) ⟨[],fun _ _ => rfl⟩ 156).mp
    classified.least

private theorem exact_state (t : Nat) :
    walk (ant band) blank t = PowerTransfer.state (track t) := by
  change walk (PowerTransfer.word band.word) (PowerTransfer.state TurmiteLean.Highways.blank) t = _
  rw [PowerTransfer.walk_eq,TurmiteLean.Highways.Memory.walk_blank]

theorem translates_iff (T : Nat) :
    Translates (ant band) blank T 156 (2,2) ↔ 178 ≤ T := by
  rw [← positions_iff]
  unfold Translates Positions pos
  simp only [exact_state,PowerTransfer.state,shift,TurmiteLean.Highways.Frontier.shift,
    Int.natCast_one,Int.one_mul]

private theorem sides {a b : TurmiteLean.Side} :
    PowerTransfer.side a = PowerTransfer.side b ↔ a = b := by
  cases a <;> cases b <;> simp [PowerTransfer.side]

theorem repeats_iff (T : Nat) :
    Repeats (ant band) blank T 156 (2,2) ↔ 179 ≤ T := by
  rw [← events_iff]
  unfold Repeats Events pos dir old
  simp only [exact_state,State.read,PowerTransfer.state,sides,shift,
    TurmiteLean.Highways.State.observe,TurmiteLean.Highways.State.read,
    TurmiteLean.Highways.Frontier.translate,TurmiteLean.Highways.Frontier.shift,
    Int.natCast_one,Int.one_mul,TurmiteLean.Highways.Reading.mk.injEq]

end AtlasFrontier.Verified.LLLLLLLLRRR

namespace AtlasFrontier.Verified.LLLLLLLLRRR
open TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

private theorem contains_departure {b : Zone} {T p : Nat} {a z : Packed} {W : Panel}
    (entry : b.Entry a (orbit b.word T)) (ok : b.replay p a = some z)
    (r : Rectangle b.word T p b.drift W) (x : TurmiteLean.Cell)
    (mem : x ∈ departures b p a) : W.Inside x := by
  rw [departures_eq entry ok] at mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  rw [run_orbit]
  exact r.inside j (List.mem_range.mp hj)

/-- Both opposite corners are departures. Even the smallest rectangle
containing all departures needs 30 cells at this earliest time. -/
theorem minimum_area_180 (W : Panel) (r : Rectangle band.word 180 156 (2,2) W) :
    (∀ z, At180.band.frame.Inside z → W.Inside z) ∧ 30 ≤ W.width * W.height := by
  have ok : At180.band.replay 156 At180.first = some At180.last := by decide +kernel
  have covers := contains_departure (b := At180.band) (T := 180) At180.entry ok r
  have lo := covers (1,0) (by decide +kernel)
  have hi := covers (5,5) (by decide +kernel)
  simp only [Panel.Inside] at lo hi
  constructor
  · intro z hz
    change Panel.Inside ⟨1,0,5,6⟩ z at hz
    simp only [Panel.Inside] at hz ⊢
    omega
  · exact Nat.mul_le_mul (show 5 ≤ W.width by omega) (show 6 ≤ W.height by omega)

/-- The cited 35-cell rectangle at the later clock is the bounding box. -/
theorem minimum_area_646 (W : Panel) (r : Rectangle band.word 646 156 (2,2) W) :
    (∀ z, At646.band.frame.Inside z → W.Inside z) ∧ 35 ≤ W.width * W.height := by
  have ok : At646.band.replay 156 At646.first = some At646.last := by decide +kernel
  have covers := contains_departure (b := At646.band) (T := 646) At646.entry ok r
  have lo := covers (7,5) (by decide +kernel)
  have hi := covers (11,11) (by decide +kernel)
  simp only [Panel.Inside] at lo hi
  constructor
  · intro z hz
    change Panel.Inside ⟨7,5,5,7⟩ z at hz
    simp only [Panel.Inside] at hz ⊢
    omega
  · exact Nat.mul_le_mul (show 5 ≤ W.width by omega) (show 7 ≤ W.height by omega)

end AtlasFrontier.Verified.LLLLLLLLRRR
