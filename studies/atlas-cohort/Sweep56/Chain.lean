import Switch56
import Sweep56.LastSouth

/-! The states used by the loss tests are already in the main replay.
Only their last partial interval is computed a second time. -/
namespace AtlasFrontier.SwitchGuard.Loss56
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

theorem interval :
    Segment thin word FiftySix.at58720256 LastSouth.at58750130 29874 :=
  LastSouth.checked

theorem finish : walk word blank 58750130 = decode thin LastSouth.at58750130 :=
  advance Switch56.checkpoint.1 interval

theorem state58720256 : walk word blank 58720256 = decode thin LastSouth.at58720256 :=
  Switch56.checkpoint.1

theorem state58724352 : walk word blank 58724352 = decode thin LastSouth.at58724352 :=
  advance state58720256 (Segment.append (Segment.append LastSouth.part58721280 LastSouth.part58722304) (Segment.append LastSouth.part58723328 LastSouth.part58724352))

theorem state58725376 : walk word blank 58725376 = decode thin LastSouth.at58725376 :=
  advance state58724352 LastSouth.part58725376

theorem state58726400 : walk word blank 58726400 = decode thin LastSouth.at58726400 :=
  advance state58725376 LastSouth.part58726400

theorem state58727424 : walk word blank 58727424 = decode thin LastSouth.at58727424 :=
  advance state58726400 LastSouth.part58727424

theorem state58728448 : walk word blank 58728448 = decode thin LastSouth.at58728448 :=
  advance state58727424 LastSouth.part58728448

theorem state58729472 : walk word blank 58729472 = decode thin LastSouth.at58729472 :=
  advance state58728448 LastSouth.part58729472

theorem state58731520 : walk word blank 58731520 = decode thin LastSouth.at58731520 :=
  advance state58729472 (Segment.append (Segment.append (Segment.append LastSouth.part58729728 LastSouth.part58729984) (Segment.append LastSouth.part58730240 LastSouth.part58730496)) (Segment.append (Segment.append LastSouth.part58730752 LastSouth.part58731008) (Segment.append LastSouth.part58731264 LastSouth.part58731520)))

theorem state58732544 : walk word blank 58732544 = decode thin LastSouth.at58732544 :=
  advance state58731520 LastSouth.part58732544

theorem state58733568 : walk word blank 58733568 = decode thin LastSouth.at58733568 :=
  advance state58732544 LastSouth.part58733568

theorem state58734592 : walk word blank 58734592 = decode thin LastSouth.at58734592 :=
  advance state58733568 LastSouth.part58734592

theorem state58737664 : walk word blank 58737664 = decode thin LastSouth.at58737664 :=
  advance state58734592 (Segment.append LastSouth.part58735616 (Segment.append LastSouth.part58736640 LastSouth.part58737664))

theorem state58739712 : walk word blank 58739712 = decode thin LastSouth.at58739712 :=
  advance state58737664 (Segment.append LastSouth.part58738688 LastSouth.part58739712)

theorem state58745856 : walk word blank 58745856 = decode thin LastSouth.at58745856 :=
  advance state58739712 (Segment.append (Segment.append (Segment.append (Segment.append LastSouth.part58739968 (Segment.append LastSouth.part58740224 LastSouth.part58740480)) (Segment.append LastSouth.part58740736 (Segment.append LastSouth.part58740992 LastSouth.part58741248))) (Segment.append (Segment.append LastSouth.part58741504 (Segment.append LastSouth.part58741760 LastSouth.part58742016)) (Segment.append LastSouth.part58742272 (Segment.append LastSouth.part58742528 LastSouth.part58742784)))) (Segment.append (Segment.append (Segment.append LastSouth.part58743040 (Segment.append LastSouth.part58743296 LastSouth.part58743552)) (Segment.append LastSouth.part58743808 (Segment.append LastSouth.part58744064 LastSouth.part58744320))) (Segment.append (Segment.append LastSouth.part58744576 (Segment.append LastSouth.part58744832 LastSouth.part58745088)) (Segment.append LastSouth.part58745344 (Segment.append LastSouth.part58745600 LastSouth.part58745856)))))

theorem state58749952 : walk word blank 58749952 = decode thin LastSouth.at58749952 :=
  advance state58745856 (Segment.append (Segment.append LastSouth.part58746880 LastSouth.part58747904) (Segment.append LastSouth.part58748928 LastSouth.part58749952))

end AtlasFrontier.SwitchGuard.Loss56
