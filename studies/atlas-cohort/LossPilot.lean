import LossPilot.Joined
import Lost260.Entrance

/-! Blank prefix for the period-264 example. The proposed entrance and
the additional exterior conditions used in Lost260 are still open. -/
namespace AtlasFrontier.LastFailure.Lost260.Pilot
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
attribute [local irreducible] walk TurmiteLean.Highways.orbit

abbrev checkpoint := decode grid at1048576

theorem reached : walk (ant band) blank 1048576 = checkpoint :=
  replay.from_blank.1

theorem inside (i : Nat) (hi : i < 1048576) : grid.Inside (pos (ant band) blank i) :=
  replay.from_blank.2 i hi

theorem outside (z : Cell) (hz : ¬grid.Inside z) : ink (ant band) blank 1048576 z = 0 := by
  unfold ink
  rw [reached]
  exact ite_eq_right hz

theorem pose : pos (ant band) blank 1048576 = (-14,-24) ∧
    dir (ant band) blank 1048576 = .north ∧ old (ant band) blank 1048576 = 0 := by
  unfold pos dir old
  rw [reached]
  decide +kernel

theorem future (i : Nat) :
    walk (ant band) blank (1048576+i) = walk (ant band) checkpoint i :=
  replay.resume i

def Remaining : Prop :=
  ∃ s, walk (ant band) checkpoint 41868909 = PowerTransfer.state s ∧ band.Entry start s

private theorem injective {x y : TurmiteLean.Highways.State}
    (e : PowerTransfer.state x = PowerTransfer.state y) : x = y := by
  cases x with | mk a b c =>
    cases y with | mk d f g =>
      cases b <;> cases f <;> simp [PowerTransfer.state, PowerTransfer.side] at e ⊢ <;> exact e

theorem entrance : Arrival 42917485 ↔ Remaining := by
  have h : walk (ant band) blank 42917485 =
      PowerTransfer.state (TurmiteLean.Highways.orbit band.word 42917485) := by
    rw [← TurmiteLean.Highways.Memory.walk_blank]
    exact PowerTransfer.walk_eq band.word TurmiteLean.Highways.blank _
  rw [show 42917485 = 1048576+41868909 by decide,future] at h
  constructor
  · exact fun a => ⟨_,h,a⟩
  rintro ⟨s,r,u⟩
  rwa [injective (r.symm.trans h)] at u

end AtlasFrontier.LastFailure.Lost260.Pilot
