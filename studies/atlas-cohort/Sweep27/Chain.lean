import Switch24
import Sweep27.ToPair
import Sweep27.AfterPair
import Sweep27.AfterThree
import Sweep27.ToThree
import Sweep27.EndSweep

/-! The states used by the loss tests are already in the main replay.
Only their last partial interval is computed a second time. -/
namespace AtlasFrontier.SwitchGuard.Losses
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

private theorem advance {a b : Snapshot} {t n : Nat}
    (first : walk word blank t = decode thin a) (next : Segment thin word a b n) :
    walk word blank (t+n) = decode thin b := by
  rw [← join,first,next.destination]

theorem stay : Guarded Returns24.pair thin word ToPair.at25165824 ToThree.at29136043 3970219 :=
  ((ToPair.checked.weaken (other:=Returns24.pair) (fun _ _ h => (Bool.and_eq_true_iff.mp h).1)).append
    AfterPair.checked).append (AfterThree.checked.append ToThree.checked)

theorem interval :
    Segment thin word TwentyFour.at25165824 EndSweep.at29136120 3970296 :=
  stay.segment.append EndSweep.checked

theorem finish : walk word blank 29136120 = decode thin EndSweep.at29136120 :=
  advance Switch24.checkpoint.1 interval

theorem avoid (i : Nat) (lo : 25165824 ≤ i) (hi : i < 29136043) :
    pos word blank i ≠ (446,395) ∧ pos word blank i ≠ (-246,521) := by
  have h := stay.inside (i-25165824) (by omega)
  change Returns24.pair (pos word (decode thin TwentyFour.at25165824) (i-25165824)) = true at h
  rw [← Switch24.checkpoint.1,pos,join,show 25165824+(i-25165824)=i by omega] at h
  exact of_decide_eq_true h

theorem avoidTwo (i : Nat) (lo : 25165824 ≤ i) (hi : i < 26110849) :
    pos word blank i ≠ (443,394) := by
  have h := ToPair.checked.inside (i-25165824) (by omega)
  change Returns24.three (pos word (decode thin TwentyFour.at25165824) (i-25165824)) = true at h
  rw [← Switch24.checkpoint.1,pos,join,show 25165824+(i-25165824)=i by omega] at h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem landingTwo : pos word blank 26110849 = (443,394) := by
  rw [pos,show 26110849 = 25165824+945025 by decide,advance Switch24.checkpoint.1 ToPair.checked.segment]
  rfl

theorem landingThree : pos word blank 29136043 = (446,395) := by
  rw [pos,show 29136043 = 25165824+3970219 by decide,advance Switch24.checkpoint.1 stay.segment]
  rfl

theorem state26087424 : walk word blank 26087424 = decode thin ToPair.at26087424 :=
  advance Switch24.checkpoint.1 (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append ToPair.block25182208.segment (Segment.append ToPair.block25198592.segment ToPair.block25214976.segment)) (Segment.append (Segment.append ToPair.block25231360.segment ToPair.block25247744.segment) (Segment.append ToPair.block25264128.segment ToPair.block25280512.segment))) (Segment.append (Segment.append (Segment.append ToPair.block25296896.segment ToPair.block25313280.segment) (Segment.append ToPair.block25329664.segment ToPair.block25346048.segment)) (Segment.append (Segment.append ToPair.block25362432.segment ToPair.block25378816.segment) (Segment.append ToPair.block25395200.segment ToPair.block25411584.segment)))) (Segment.append (Segment.append (Segment.append ToPair.block25427968.segment (Segment.append ToPair.block25444352.segment ToPair.block25460736.segment)) (Segment.append (Segment.append ToPair.block25477120.segment ToPair.block25493504.segment) (Segment.append ToPair.block25509888.segment ToPair.block25526272.segment))) (Segment.append (Segment.append (Segment.append ToPair.block25542656.segment ToPair.block25559040.segment) (Segment.append ToPair.block25575424.segment ToPair.block25591808.segment)) (Segment.append (Segment.append ToPair.block25608192.segment ToPair.block25624576.segment) (Segment.append ToPair.block25640960.segment ToPair.block25657344.segment))))) (Segment.append (Segment.append (Segment.append (Segment.append ToPair.block25673728.segment (Segment.append ToPair.block25690112.segment ToPair.block25706496.segment)) (Segment.append (Segment.append ToPair.block25722880.segment ToPair.block25739264.segment) (Segment.append ToPair.block25755648.segment ToPair.block25772032.segment))) (Segment.append (Segment.append (Segment.append ToPair.block25788416.segment ToPair.block25804800.segment) (Segment.append ToPair.block25821184.segment ToPair.block25837568.segment)) (Segment.append (Segment.append ToPair.block25853952.segment ToPair.block25870336.segment) (Segment.append ToPair.block25886720.segment ToPair.block25903104.segment)))) (Segment.append (Segment.append (Segment.append ToPair.block25919488.segment (Segment.append ToPair.block25935872.segment ToPair.block25952256.segment)) (Segment.append (Segment.append ToPair.block25968640.segment ToPair.block25985024.segment) (Segment.append ToPair.block26001408.segment ToPair.block26017792.segment))) (Segment.append (Segment.append (Segment.append ToPair.block26034176.segment ToPair.block26050560.segment) (Segment.append ToPair.block26066944.segment ToPair.block26083328.segment)) (Segment.append (Segment.append ToPair.part26084352.segment ToPair.part26085376.segment) (Segment.append ToPair.part26086400.segment ToPair.part26087424.segment))))))

theorem state26088448 : walk word blank 26088448 = decode thin ToPair.at26088448 :=
  advance state26087424 ToPair.part26088448.segment

theorem state26089472 : walk word blank 26089472 = decode thin ToPair.at26089472 :=
  advance state26088448 ToPair.part26089472.segment

theorem state26090496 : walk word blank 26090496 = decode thin ToPair.at26090496 :=
  advance state26089472 ToPair.part26090496.segment

theorem state26092544 : walk word blank 26092544 = decode thin ToPair.at26092544 :=
  advance state26090496 (Segment.append ToPair.part26091520.segment ToPair.part26092544.segment)

theorem state26093568 : walk word blank 26093568 = decode thin ToPair.at26093568 :=
  advance state26092544 ToPair.part26093568.segment

theorem state26094080 : walk word blank 26094080 = decode thin ToPair.at26094080 :=
  advance state26093568 ToPair.part26094080.segment

theorem state26094592 : walk word blank 26094592 = decode thin ToPair.at26094592 :=
  advance state26094080 ToPair.part26094592.segment

theorem state26095616 : walk word blank 26095616 = decode thin ToPair.at26095616 :=
  advance state26094592 ToPair.part26095616.segment

theorem state26096640 : walk word blank 26096640 = decode thin ToPair.at26096640 :=
  advance state26095616 ToPair.part26096640.segment

theorem state26098688 : walk word blank 26098688 = decode thin ToPair.at26098688 :=
  advance state26096640 (Segment.append ToPair.part26097664.segment ToPair.part26098688.segment)

theorem state26100736 : walk word blank 26100736 = decode thin ToPair.at26100736 :=
  advance state26098688 (Segment.append (Segment.append ToPair.part26099712.segment ToPair.part26099968.segment) (Segment.append ToPair.part26100224.segment (Segment.append ToPair.part26100480.segment ToPair.part26100736.segment)))

theorem state26105856 : walk word blank 26105856 = decode thin ToPair.at26105856 :=
  advance state26100736 (Segment.append (Segment.append ToPair.part26101760.segment ToPair.part26102784.segment) (Segment.append ToPair.part26103808.segment (Segment.append ToPair.part26104832.segment ToPair.part26105856.segment)))

theorem state26109952 : walk word blank 26109952 = decode thin ToPair.at26109952 :=
  advance state26105856 (Segment.append (Segment.append ToPair.part26106880.segment ToPair.part26107904.segment) (Segment.append ToPair.part26108928.segment ToPair.part26109952.segment))

theorem state27235201 : walk word blank 27235201 = decode thin AfterThree.at27235201 :=
  advance state26109952 (Segment.append (Segment.append (Segment.append (Segment.append ToPair.part26110849.segment AfterPair.checked.segment) (Segment.append AfterThree.block27175809.segment AfterThree.block27192193.segment)) (Segment.append (Segment.append AfterThree.block27208577.segment AfterThree.block27224961.segment) (Segment.append AfterThree.part27225985.segment AfterThree.part27227009.segment))) (Segment.append (Segment.append (Segment.append AfterThree.part27228033.segment AfterThree.part27229057.segment) (Segment.append AfterThree.part27230081.segment AfterThree.part27231105.segment)) (Segment.append (Segment.append AfterThree.part27232129.segment AfterThree.part27233153.segment) (Segment.append AfterThree.part27234177.segment AfterThree.part27235201.segment))))

theorem state29136043 : walk word blank 29136043 = decode thin EndSweep.at29136043 :=
  advance Switch24.checkpoint.1 stay.segment

end AtlasFrontier.SwitchGuard.Losses
