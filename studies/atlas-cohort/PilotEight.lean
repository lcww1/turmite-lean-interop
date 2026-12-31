import PilotEight.Joined
import Pilot172

/-! Extend the period-172 prefix. The late entrance remains conditional
on reaching the full tape at the beginning of the checked suffix. -/
namespace AtlasFrontier.PilotEight
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
set_option autoImplicit false
attribute [local irreducible] walk

abbrev checkpoint := decode grid5 at8388608

theorem reached : walk (ant band) blank 8388608 = checkpoint :=
  replay.from_blank.1

theorem inside (i : Nat) (hi : i < 8388608) : grid5.Inside (pos (ant band) blank i) :=
  replay.from_blank.2 i hi

theorem outside (z : Cell) (hz : ¬grid5.Inside z) : ink (ant band) blank 8388608 z = 0 := by
  unfold ink
  rw [reached]
  exact ite_eq_right hz

theorem pose : pos (ant band) blank 8388608 = (-76,-86) ∧
    dir (ant band) blank 8388608 = .north ∧ old (ant band) blank 8388608 = 7 := by
  unfold pos dir old
  rw [reached]
  decide +kernel

theorem future (i : Nat) :
    walk (ant band) blank (8388608+i) = walk (ant band) checkpoint i :=
  replay.resume i

theorem extends_pilot : walk (ant band) Pilot172.checkpoint 7340032 = checkpoint :=
  (Pilot172.future 7340032).symm.trans reached

abbrev Remaining := walk (ant band) checkpoint 91996160 =
  decode Bridge172.grid Bridge172.at100384768

theorem prior_iff : Bridge172.Prior ↔ Remaining := by
  unfold Bridge172.Prior Remaining
  rw [show 100384768 = 8388608 + 91996160 by decide,future]

theorem progress : Pilot172.Remaining ↔ Remaining :=
  Pilot172.prior_iff.symm.trans prior_iff

theorem conditional (rest : Remaining) : Classified band blank 100393112 172 1 true :=
  Bridge172.classified (prior_iff.mpr rest)

end AtlasFrontier.PilotEight
