module

public import Twelve.Onsets
public import Eleven.Mirror

@[expose] public section


/-! McNamara's positive witness at onset + 3 periods. In his CSV with
south-positive y the displacement is (−1,−1). Here y increases north. -/
namespace AtlasFrontier.Verified.LLLLLRRLLRLL
open TurmiteLean.Highways
set_option autoImplicit false

def reported : Word := ⟨[.right,.right,.right,.right,.right,.left,.left,.right,
    .right,.left,.right,.right],by decide⟩

theorem mcnamara :
    Rectangle reported (162 + 3*74) 74 (-1,1) ⟨-7,1,4,7⟩ :=
  Mirror.rectangle At384.certificate

/-- Reflect in the other direction to reuse the same certificate at the
literal Atlas start, including the conclusion at every intermediate time. -/
theorem returned :
    Rectangle band.word 384 74 (1,1) ⟨4,1,4,7⟩ :=
  Mirror.rectangle mcnamara

theorem mcnamara_events : Events 384 := returned.readings

end AtlasFrontier.Verified.LLLLLRRLLRLL

namespace AtlasFrontier.Verified.LLLLLRRLLRLL
open TurmiteInterop
set_option autoImplicit false

/-- The *actual* blank walk has least observational lag 74.
The other possibilities in 'result' vary the initial tape. -/
theorem least_observation :
    LeastLag (ObsPeriod (machine (ant band) 11) (encode blank 11)) 74 :=
  (least_period_iff (by decide) (valid_blank (ant band)) ⟨[],fun _ _ => rfl⟩ 74).mp
    classified.least

private theorem exact_state (t : Nat) :
    walk (ant band) blank t = PowerTransfer.state (track t) := by
  change walk (PowerTransfer.word band.word) (PowerTransfer.state TurmiteLean.Highways.blank) t = _
  rw [PowerTransfer.walk_eq,TurmiteLean.Highways.Memory.walk_blank]

theorem translates_iff (T : Nat) :
    Translates (ant band) blank T 74 (1,1) ↔ 162 ≤ T := by
  rw [← positions_iff]
  unfold Translates Positions pos
  simp only [exact_state,PowerTransfer.state,shift,TurmiteLean.Highways.Frontier.shift,
    Int.natCast_one,Int.one_mul]

private theorem sides {a b : TurmiteLean.Side} :
    PowerTransfer.side a = PowerTransfer.side b ↔ a = b := by
  cases a <;> cases b <;> simp [PowerTransfer.side]

theorem repeats_iff (T : Nat) :
    Repeats (ant band) blank T 74 (1,1) ↔ 187 ≤ T := by
  rw [← events_iff]
  unfold Repeats Events pos dir old
  simp only [exact_state,State.read,PowerTransfer.state,sides,shift,
    TurmiteLean.Highways.State.observe,TurmiteLean.Highways.State.read,
    TurmiteLean.Highways.Frontier.translate,TurmiteLean.Highways.Frontier.shift,
    Int.natCast_one,Int.one_mul,TurmiteLean.Highways.Reading.mk.injEq]

end AtlasFrontier.Verified.LLLLLRRLLRLL

namespace AtlasFrontier.Verified.LLLLLRRLLRLL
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

private theorem minimum_box {W : Panel} {x y a b : Int}
    (west : W.Inside (x,a)) (south : W.Inside (b,y))
    (ne : W.Inside (x+3,y+6)) :
    (∀ z, Panel.Inside ⟨x,y,4,7⟩ z → W.Inside z) ∧ 28 ≤ W.width * W.height := by
  simp only [Panel.Inside] at west south ne
  constructor
  · intro z hz
    simp only [Panel.Inside] at hz ⊢
    omega
  · exact Nat.mul_le_mul (show 4 ≤ W.width by omega) (show 7 ≤ W.height by omega)

/-- Three departures force the full 4 × 7 box at the first successful start. -/
theorem minimum_area_223 (W : Panel) (r : Rectangle band.word 223 74 (1,1) W) :
    (∀ z, At223.band.frame.Inside z → W.Inside z) ∧ 28 ≤ W.width * W.height := by
  have ok : At223.band.replay 74 At223.first = some At223.last := by decide +kernel
  have covers := contains_departure (b := At223.band) (T := 223) At223.entry ok r
  exact minimum_box (covers (2,3) (by decide +kernel)) (covers (3,-1) (by decide +kernel))
    (covers (5,5) (by decide +kernel))

/-- McNamara's 28-cell box at the sampled start is likewise minimal. -/
theorem minimum_area_384 (W : Panel) (r : Rectangle band.word 384 74 (1,1) W) :
    (∀ z, At384.band.frame.Inside z → W.Inside z) ∧ 28 ≤ W.width * W.height := by
  have ok : At384.band.replay 74 At384.first = some At384.last := by decide +kernel
  have covers := contains_departure (b := At384.band) (T := 384) At384.entry ok r
  exact minimum_box (covers (4,2) (by decide +kernel)) (covers (5,1) (by decide +kernel))
    (covers (7,7) (by decide +kernel))

end AtlasFrontier.Verified.LLLLLRRLLRLL
