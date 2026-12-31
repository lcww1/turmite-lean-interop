import Switch16

/-! Recover earlier Coda checkpoints without replaying any interval. -/
namespace AtlasFrontier.SwitchGuard.Sweep
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay Coda
set_option autoImplicit false
attribute [local irreducible] walk

private theorem advance {a b : Snapshot} {t n : Nat}
    (first : walk word blank t = decode thin a) (next : Guarded clear thin word a b n) :
    walk word blank (t+n) = decode thin b := by
  rw [← join,first,next.segment.destination]

theorem state17256448 : walk word blank 17256448 = decode thin at17256448 :=
  advance Switch16.checkpoint.1 (Guarded.append (Guarded.append (Guarded.append (Guarded.append (Guarded.append block16793600 block16809984) (Guarded.append block16826368 block16842752)) (Guarded.append (Guarded.append block16859136 block16875520) (Guarded.append block16891904 block16908288))) (Guarded.append (Guarded.append (Guarded.append block16924672 block16941056) (Guarded.append block16957440 block16973824)) (Guarded.append (Guarded.append block16990208 block17006592) (Guarded.append block17022976 block17039360)))) (Guarded.append (Guarded.append (Guarded.append (Guarded.append block17055744 block17072128) (Guarded.append block17088512 block17104896)) (Guarded.append (Guarded.append block17121280 block17137664) (Guarded.append block17154048 block17170432))) (Guarded.append (Guarded.append (Guarded.append block17186816 block17203200) (Guarded.append block17219584 block17235968)) (Guarded.append (Guarded.append block17252352 part17253376) (Guarded.append part17254400 (Guarded.append part17255424 part17256448))))))

theorem state17257472 : walk word blank 17257472 = decode thin at17257472 :=
  advance state17256448 part17257472

theorem state17258496 : walk word blank 17258496 = decode thin at17258496 :=
  advance state17257472 part17258496

theorem state17259520 : walk word blank 17259520 = decode thin at17259520 :=
  advance state17258496 part17259520

theorem state17260544 : walk word blank 17260544 = decode thin at17260544 :=
  advance state17259520 part17260544

theorem state17261568 : walk word blank 17261568 = decode thin at17261568 :=
  advance state17260544 part17261568

theorem state17263616 : walk word blank 17263616 = decode thin at17263616 :=
  advance state17261568 (Guarded.append part17262592 part17263616)

theorem state17265152 : walk word blank 17265152 = decode thin at17265152 :=
  advance state17263616 (Guarded.append part17264640 (Guarded.append part17264896 part17265152))

theorem state17265664 : walk word blank 17265664 = decode thin at17265664 :=
  advance state17265152 (Guarded.append part17265408 part17265664)

theorem state17266688 : walk word blank 17266688 = decode thin at17266688 :=
  advance state17265664 part17266688

theorem state17271808 : walk word blank 17271808 = decode thin at17271808 :=
  advance state17266688 (Guarded.append (Guarded.append part17267712 part17268736) (Guarded.append part17269760 (Guarded.append part17270784 part17271808)))

theorem state17275904 : walk word blank 17275904 = decode thin at17275904 :=
  advance state17271808 (Guarded.append (Guarded.append (Guarded.append (Guarded.append part17272064 part17272320) (Guarded.append part17272576 part17272832)) (Guarded.append (Guarded.append part17273088 part17273344) (Guarded.append part17273600 part17273856))) (Guarded.append (Guarded.append (Guarded.append part17274112 part17274368) (Guarded.append part17274624 part17274880)) (Guarded.append (Guarded.append part17275136 part17275392) (Guarded.append part17275648 part17275904))))

theorem state17276019 : walk word blank 17276019 = decode thin at17276019 :=
  advance state17275904 part17276019

end AtlasFrontier.SwitchGuard.Sweep
