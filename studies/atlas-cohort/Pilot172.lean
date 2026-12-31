import Pilot172.LLRRRLLLLLLRRLRL
import Bridge172
import ShortFrontier.Starts16

/-! The first 64 blocks of the period-172 candidate, from blank. The
separate terminal proof still requires equality after 6,063 more blocks. -/
namespace AtlasFrontier.Pilot172
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
open AtlasFrontier.Pilot172.LLRRRLLLLLLRRLRL (frame replay at1048576)
set_option autoImplicit false
attribute [local irreducible] walk

abbrev checkpoint := decode frame at1048576

/-- This includes every phase on the infinite lattice. -/
theorem reached : walk (ant band) blank 1048576 = checkpoint :=
  replay.from_blank.1

theorem inside (i : Nat) (hi : i < 1048576) : frame.Inside (pos (ant band) blank i) :=
  replay.from_blank.2 i hi

theorem outside (z : Cell) (hz : ¬frame.Inside z) : ink (ant band) blank 1048576 z = 0 := by
  unfold ink
  rw [reached]
  exact ite_eq_right hz

theorem pose : pos (ant band) blank 1048576 = (68,-48) ∧
    dir (ant band) blank 1048576 = .north ∧ old (ant band) blank 1048576 = 5 := by
  unfold pos dir old
  rw [reached]
  decide +kernel

theorem future (i : Nat) :
    walk (ant band) blank (1048576+i) = walk (ant band) checkpoint i :=
  replay.resume i

/-- Locate the existing 256-move certificate without importing the
complete schedule or the unrelated long control. -/
theorem same_row : Short.seedLLRRRLLLLLLRRLRL.row = Bridge172.row := rfl

theorem extends_seed : walk (ant band) (Short.grid.decode Short.seedLLRRRLLLLLLRRLRL.last)
    1048320 = checkpoint :=
  (Short.seedLLRRRLLLLLLRRLRL.proof.resume 1048320).symm.trans reached

/-- No condition on the intermediate frames. Only the final mathematical
state must agree with the one used at the beginning of the suffix. -/
abbrev Remaining := walk (ant band) checkpoint 99336192 =
  decode Bridge172.grid Bridge172.at100384768

theorem prior_iff : Bridge172.Prior ↔ Remaining := by
  unfold Bridge172.Prior Remaining
  rw [show 100384768 = 1048576 + 99336192 by decide,future]

theorem conditional (rest : Remaining) : Classified band blank 100393112 172 1 true :=
  Bridge172.classified (prior_iff.mpr rest)

end AtlasFrontier.Pilot172
