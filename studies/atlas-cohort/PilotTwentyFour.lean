import PilotTwentyFour.Joined
import PilotSixteen

/-! Extend the period-172 prefix. The late entrance remains conditional
on reaching the full tape at the beginning of the checked suffix. -/
namespace AtlasFrontier.PilotTwentyFour
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
set_option autoImplicit false
attribute [local irreducible] walk

abbrev checkpoint := decode grid5 at25165824

theorem reached : walk (ant band) blank 25165824 = checkpoint :=
  replay.from_blank.1

theorem inside (i : Nat) (hi : i < 25165824) : grid5.Inside (pos (ant band) blank i) :=
  replay.from_blank.2 i hi

theorem outside (z : Cell) (hz : ¬grid5.Inside z) : ink (ant band) blank 25165824 z = 0 := by
  unfold ink
  rw [reached]
  exact ite_eq_right hz

theorem pose : pos (ant band) blank 25165824 = (-132,-140) ∧
    dir (ant band) blank 25165824 = .south ∧ old (ant band) blank 25165824 = 4 := by
  unfold pos dir old
  rw [reached]
  decide +kernel

/-- A sharp test for any rectangle with edges on the fixed tile grid,
including ones smaller than the previous replay frame. -/
theorem aligned_iff (t : Nat) (lo : 16777216 ≤ t) (hi : t ≤ 25165824)
    (f : Replay.Frame) (hf : Aligned f) :
    (∀ i, i < t → f.Inside (pos (ant band) blank i)) ↔
    Anchor f ∧ Sub (least t) (layers f) := by
  constructor
  · intro bound
    have a : Anchor f := (PilotSixteen.exact_frame f).mp (fun i h => bound i (by omega))
    exact ⟨a,(aligned_test compact hi f hf a).mp bound⟩
  · rintro ⟨a,h⟩
    exact (aligned_test compact hi f hf a).mpr h

/-- Over all aligned choices, even if frames can shrink and shift. -/
theorem aligned_optimal (r : Nat → Replay.Frame)
    (ok : ∀ t ∈ endpoints, Aligned (r t) ∧
      ∀ i, i < t → (r t).Inside (pos (ant band) blank i)) :
    282332 ≤ cost (fun n => area (r n)) := by
  rw [← totals.2.2.1]
  apply cost_mono
  intro t ht
  obtain ⟨lo,hi⟩ := endpoint ht
  obtain ⟨aligned,bound⟩ := ok _ ht
  have a := ((aligned_iff t lo hi _ aligned).mp bound).1
  exact minimum_aligned compact hi aligned a bound

theorem final_dimensions (f : Replay.Frame) (hf : Aligned f)
    (ok : ∀ i, i < 25165824 → f.Inside (pos (ant band) blank i)) :
    f.west ≤ -208 ∧ 192 ≤ f.west+f.width ∧ f.south ≤ -208 ∧
    192 ≤ f.south+f.height ∧ 400 ≤ f.width ∧ 400 ≤ f.height := by
  obtain ⟨anchor,bounds⟩ := (aligned_iff 25165824 (by decide) (by decide) f hf).mp ok
  change Sub ⟨2,2,2,1⟩ (layers f) at bounds
  simp only [Sub,layers] at bounds
  omega

theorem future (i : Nat) :
    walk (ant band) blank (25165824+i) = walk (ant band) checkpoint i :=
  replay.resume i

theorem extends_pilot : walk (ant band) PilotSixteen.checkpoint 8388608 = checkpoint :=
  (PilotSixteen.future 8388608).symm.trans reached

abbrev Remaining := walk (ant band) checkpoint 75218944 =
  decode Bridge172.grid Bridge172.at100384768

theorem prior_iff : Bridge172.Prior ↔ Remaining := by
  unfold Bridge172.Prior Remaining
  rw [show 100384768 = 25165824 + 75218944 by decide,future]

theorem progress : PilotSixteen.Remaining ↔ Remaining :=
  PilotSixteen.prior_iff.symm.trans prior_iff

theorem conditional (rest : Remaining) : Classified band blank 100393112 172 1 true :=
  Bridge172.classified (prior_iff.mpr rest)

end AtlasFrontier.PilotTwentyFour
