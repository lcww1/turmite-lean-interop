import PilotSixteen.Joined
import PilotEight

/-! Extend the period-172 prefix. The late entrance remains conditional
on reaching the full tape at the beginning of the checked suffix. -/
namespace AtlasFrontier.PilotSixteen
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
set_option autoImplicit false
attribute [local irreducible] walk

theorem reached : walk (ant band) blank 16777216 = checkpoint :=
  replay.from_blank.1

theorem inside (i : Nat) (hi : i < 16777216) : grid6.Inside (pos (ant band) blank i) :=
  replay.from_blank.2 i hi

theorem outside (z : Cell) (hz : ¬grid6.Inside z) : ink (ant band) blank 16777216 z = 0 := by
  unfold ink
  rw [reached]
  exact ite_eq_right hz

theorem pose : pos (ant band) blank 16777216 = (-114,2) ∧
    dir (ant band) blank 16777216 = .north ∧ old (ant band) blank 16777216 = 13 := by
  unfold pos dir old
  rw [reached]
  decide +kernel

/-- For arbitrary locations and dimensions, including frames which
do not contain the earlier pilot frame. -/
theorem exact_frame (f : Replay.Frame) :
    (∀ i, i < 16777216 → f.Inside (pos (ant band) blank i)) ↔ Contains f :=
  departures_iff reached f

/-- The least rectangular whole-tile dimensions are attained by growing
only the west and north sides of the previous frame. -/
theorem least_tiles : Holds rule ⟨1,0,0,1⟩ 16777216 ∧
    (Margins.frame ⟨1,0,0,1⟩).width = 336 ∧ (Margins.frame ⟨1,0,0,1⟩).height = 352 ∧
    ∀ f : Replay.Frame, f.width % 16 = 0 → f.height % 16 = 0 →
      (∀ i, i < 16777216 → f.Inside (pos rule blank i)) → 336 ≤ f.width ∧ 352 ≤ f.height := by
  refine ⟨(evidence.attain 16777216 (by decide)).1,rfl,rfl,?_⟩
  intro f w h fits
  obtain ⟨_,_,wide,tall⟩ := minimum f ((exact_frame f).mp fits)
  exact ⟨wide w,tall h⟩

theorem future (i : Nat) :
    walk (ant band) blank (16777216+i) = walk (ant band) checkpoint i :=
  replay.resume i

theorem extends_pilot : walk (ant band) PilotEight.checkpoint 8388608 = checkpoint :=
  (PilotEight.future 8388608).symm.trans reached

abbrev Remaining := walk (ant band) checkpoint 83607552 =
  decode Bridge172.grid Bridge172.at100384768

theorem prior_iff : Bridge172.Prior ↔ Remaining := by
  unfold Bridge172.Prior Remaining
  rw [show 100384768 = 16777216 + 83607552 by decide,future]

theorem progress : PilotEight.Remaining ↔ Remaining :=
  PilotEight.prior_iff.symm.trans prior_iff

theorem conditional (rest : Remaining) : Classified band blank 100393112 172 1 true :=
  Bridge172.classified (prior_iff.mpr rest)

end AtlasFrontier.PilotSixteen
