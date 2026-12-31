import PilotEight.West
import PilotEight.Three
import PilotEight.Four
import PilotEight.Five
import PilotEight.Six
import PilotEight.Seven
import PilotEight.Eight

/-! The other six stages. Each joins the preceding complete state. -/
namespace AtlasFrontier.PilotEight
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem second : Segment grid1 rule initial at2352177 2352177 :=
  two.append leg2352177

theorem west1 : WestExit rule 1 2352177 40 :=
  west_of second rfl rfl

theorem three : Segment grid2 rule initial at3145728 3145728 :=
  (Continue.Padding.lift_segment second move2352177).append leg3145728

theorem third : Segment grid2 rule initial at3936457 3936457 :=
  three.append leg3936457

theorem west2 : WestExit rule 2 3936457 50 :=
  west_of third rfl rfl

theorem four : Segment grid3 rule initial at4194304 4194304 :=
  (Continue.Padding.lift_segment third move3936457).append leg4194304

theorem five : Segment grid3 rule initial at5242880 5242880 :=
  four.append leg5242880

theorem fourth : Segment grid3 rule initial at6157549 6157549 :=
  five.append leg6157549

theorem west3 : WestExit rule 3 6157549 6 :=
  west_of fourth rfl rfl

theorem six : Segment grid4 rule initial at6291456 6291456 :=
  (Continue.Padding.lift_segment fourth move6157549).append leg6291456

theorem seven : Segment grid4 rule initial at7340032 7340032 :=
  six.append leg7340032

theorem fifth : Segment grid4 rule initial at8292045 8292045 :=
  seven.append leg8292045

theorem west4 : WestExit rule 4 8292045 (-10) :=
  west_of fifth rfl rfl

theorem replay : Segment grid5 rule initial at8388608 8388608 :=
  (Continue.Padding.lift_segment fifth move8292045).append leg8388608

theorem profile (n : Nat) (hn : n ≤ 8388608) (k : Nat) :
    Fits rule k n ↔ radius n ≤ k :=
  exact_of west0 west1 west2 west3 west4 replay.from_blank.2 n hn k

theorem optimal (r : Nat → Nat) (valid : ∀ t ∈ endpoints, Fits rule (r t) t) :
    116092 ≤ capacity r := by
  have h : capacity radius = 116092 := totals.2.2.2.2.1
  rw [← h]
  apply optimal_of
  intro t ht
  have hi : t ≤ 8388608 := by
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp ht
    have := List.mem_range.mp h
    omega
  exact (profile _ hi _).mp (valid t ht)

theorem attained (t : Nat) (hi : t ≤ 8388608) : Fits rule (radius t) t :=
  (profile t hi _).mpr (Nat.le_refl _)

end AtlasFrontier.PilotEight
