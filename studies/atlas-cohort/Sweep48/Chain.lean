import Switch48
import Sweep48.FortyNine
import Sweep48.LastEast

/-! The states used by the loss tests are already in the main replay.
Only their last partial interval is computed a second time. -/
namespace AtlasFrontier.SwitchGuard.Loss48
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
    Segment thin word FortyEight.at50331648 LastEast.at52332729 2001081 :=
  FortyNine.checked.append LastEast.checked

theorem finish : walk word blank 52332729 = decode thin LastEast.at52332729 :=
  advance Switch48.checkpoint.1 interval

theorem state50331648 : walk word blank 50331648 = decode thin FortyNine.at50331648 :=
  Switch48.checkpoint.1

theorem state50333696 : walk word blank 50333696 = decode thin FortyNine.at50333696 :=
  advance state50331648 (Segment.append FortyNine.part50332672 FortyNine.part50333696)

theorem state50334720 : walk word blank 50334720 = decode thin FortyNine.at50334720 :=
  advance state50333696 FortyNine.part50334720

theorem state50335232 : walk word blank 50335232 = decode thin FortyNine.at50335232 :=
  advance state50334720 (Segment.append FortyNine.part50334976 FortyNine.part50335232)

theorem state50336000 : walk word blank 50336000 = decode thin FortyNine.at50336000 :=
  advance state50335232 (Segment.append FortyNine.part50335488 (Segment.append FortyNine.part50335744 FortyNine.part50336000))

theorem state50337536 : walk word blank 50337536 = decode thin FortyNine.at50337536 :=
  advance state50336000 (Segment.append (Segment.append FortyNine.part50336256 (Segment.append FortyNine.part50336512 FortyNine.part50336768)) (Segment.append FortyNine.part50337024 (Segment.append FortyNine.part50337280 FortyNine.part50337536)))

theorem state50339840 : walk word blank 50339840 = decode thin FortyNine.at50339840 :=
  advance state50337536 (Segment.append FortyNine.part50337792 (Segment.append FortyNine.part50338816 FortyNine.part50339840))

theorem state50340864 : walk word blank 50340864 = decode thin FortyNine.at50340864 :=
  advance state50339840 FortyNine.part50340864

theorem state50341888 : walk word blank 50341888 = decode thin FortyNine.at50341888 :=
  advance state50340864 FortyNine.part50341888

theorem state50347008 : walk word blank 50347008 = decode thin FortyNine.at50347008 :=
  advance state50341888 (Segment.append (Segment.append FortyNine.part50342912 FortyNine.part50343936) (Segment.append FortyNine.part50344960 (Segment.append FortyNine.part50345984 FortyNine.part50347008)))

theorem state50351104 : walk word blank 50351104 = decode thin FortyNine.at50351104 :=
  advance state50347008 (Segment.append (Segment.append FortyNine.part50348032 FortyNine.part50349056) (Segment.append FortyNine.part50350080 FortyNine.part50351104))

theorem state50352128 : walk word blank 50352128 = decode thin FortyNine.at50352128 :=
  advance state50351104 FortyNine.part50352128

theorem state51666944 : walk word blank 51666944 = decode thin LastEast.at51666944 :=
  advance state50352128 (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append FortyNine.part50353152 (Segment.append FortyNine.part50354176 FortyNine.part50354432)) (Segment.append FortyNine.part50354688 (Segment.append FortyNine.part50354944 FortyNine.part50355200))) (Segment.append (Segment.append FortyNine.part50355456 (Segment.append FortyNine.part50355712 FortyNine.part50355968)) (Segment.append (Segment.append FortyNine.part50356224 FortyNine.part50357248) (Segment.append FortyNine.part50358272 FortyNine.part50359296)))) (Segment.append (Segment.append (Segment.append FortyNine.part50360320 (Segment.append FortyNine.part50361344 FortyNine.part50362368)) (Segment.append FortyNine.part50363392 (Segment.append FortyNine.part50364416 FortyNine.block50380800))) (Segment.append (Segment.append FortyNine.block50397184 (Segment.append FortyNine.block50413568 FortyNine.block50429952)) (Segment.append (Segment.append FortyNine.block50446336 FortyNine.block50462720) (Segment.append FortyNine.block50479104 FortyNine.block50495488))))) (Segment.append (Segment.append (Segment.append (Segment.append FortyNine.block50511872 (Segment.append FortyNine.block50528256 FortyNine.block50544640)) (Segment.append FortyNine.block50561024 (Segment.append FortyNine.block50577408 FortyNine.block50593792))) (Segment.append (Segment.append FortyNine.block50610176 (Segment.append FortyNine.block50626560 FortyNine.block50642944)) (Segment.append (Segment.append FortyNine.block50659328 FortyNine.block50675712) (Segment.append FortyNine.block50692096 FortyNine.block50708480)))) (Segment.append (Segment.append (Segment.append FortyNine.block50724864 (Segment.append FortyNine.block50741248 FortyNine.block50757632)) (Segment.append FortyNine.block50774016 (Segment.append FortyNine.block50790400 FortyNine.block50806784))) (Segment.append (Segment.append FortyNine.block50823168 (Segment.append FortyNine.block50839552 FortyNine.block50855936)) (Segment.append (Segment.append FortyNine.block50872320 FortyNine.block50888704) (Segment.append FortyNine.block50905088 FortyNine.block50921472)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append FortyNine.block50937856 (Segment.append FortyNine.block50954240 FortyNine.block50970624)) (Segment.append FortyNine.block50987008 (Segment.append FortyNine.block51003392 FortyNine.block51019776))) (Segment.append (Segment.append FortyNine.block51036160 (Segment.append FortyNine.block51052544 FortyNine.block51068928)) (Segment.append (Segment.append FortyNine.block51085312 FortyNine.block51101696) (Segment.append FortyNine.block51118080 FortyNine.block51134464)))) (Segment.append (Segment.append (Segment.append FortyNine.block51150848 (Segment.append FortyNine.block51167232 FortyNine.block51183616)) (Segment.append FortyNine.block51200000 (Segment.append FortyNine.block51216384 FortyNine.block51232768))) (Segment.append (Segment.append FortyNine.block51249152 (Segment.append FortyNine.block51265536 FortyNine.block51281920)) (Segment.append (Segment.append FortyNine.block51298304 FortyNine.block51314688) (Segment.append FortyNine.block51331072 FortyNine.block51347456))))) (Segment.append (Segment.append (Segment.append (Segment.append FortyNine.block51363840 (Segment.append FortyNine.block51380224 LastEast.block51396608)) (Segment.append LastEast.block51412992 (Segment.append LastEast.block51429376 LastEast.block51445760))) (Segment.append (Segment.append LastEast.block51462144 (Segment.append LastEast.block51478528 LastEast.block51494912)) (Segment.append (Segment.append LastEast.block51511296 LastEast.block51527680) (Segment.append LastEast.block51544064 LastEast.block51560448)))) (Segment.append (Segment.append (Segment.append LastEast.block51576832 (Segment.append LastEast.block51593216 LastEast.block51609600)) (Segment.append (Segment.append LastEast.block51625984 LastEast.block51642368) (Segment.append LastEast.block51658752 LastEast.part51659776))) (Segment.append (Segment.append LastEast.part51660800 (Segment.append LastEast.part51661824 LastEast.part51662848)) (Segment.append (Segment.append LastEast.part51663872 LastEast.part51664896) (Segment.append LastEast.part51665920 LastEast.part51666944)))))))

theorem state52329472 : walk word blank 52329472 = decode thin LastEast.at52329472 :=
  advance state51666944 (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append LastEast.part51667968 (Segment.append LastEast.part51668992 LastEast.part51670016)) (Segment.append (Segment.append LastEast.part51671040 LastEast.part51672064) (Segment.append LastEast.part51673088 LastEast.part51674112))) (Segment.append (Segment.append (Segment.append LastEast.part51675136 LastEast.block51691520) (Segment.append LastEast.block51707904 LastEast.block51724288)) (Segment.append (Segment.append LastEast.block51740672 LastEast.block51757056) (Segment.append LastEast.block51773440 LastEast.block51789824)))) (Segment.append (Segment.append (Segment.append (Segment.append LastEast.block51806208 LastEast.block51822592) (Segment.append LastEast.block51838976 LastEast.block51855360)) (Segment.append (Segment.append LastEast.block51871744 LastEast.block51888128) (Segment.append LastEast.block51904512 LastEast.block51920896))) (Segment.append (Segment.append (Segment.append LastEast.block51937280 LastEast.block51953664) (Segment.append LastEast.block51970048 LastEast.block51986432)) (Segment.append (Segment.append LastEast.block52002816 LastEast.block52019200) (Segment.append LastEast.block52035584 LastEast.block52051968))))) (Segment.append (Segment.append (Segment.append (Segment.append LastEast.block52068352 (Segment.append LastEast.block52084736 LastEast.block52101120)) (Segment.append (Segment.append LastEast.block52117504 LastEast.block52133888) (Segment.append LastEast.block52150272 LastEast.block52166656))) (Segment.append (Segment.append (Segment.append LastEast.block52183040 LastEast.block52199424) (Segment.append LastEast.block52215808 LastEast.block52232192)) (Segment.append (Segment.append LastEast.block52248576 LastEast.block52264960) (Segment.append LastEast.block52281344 LastEast.block52297728)))) (Segment.append (Segment.append (Segment.append (Segment.append LastEast.block52314112 LastEast.part52315136) (Segment.append LastEast.part52316160 LastEast.part52317184)) (Segment.append (Segment.append LastEast.part52318208 LastEast.part52319232) (Segment.append LastEast.part52320256 LastEast.part52321280))) (Segment.append (Segment.append (Segment.append LastEast.part52322304 LastEast.part52323328) (Segment.append LastEast.part52324352 LastEast.part52325376)) (Segment.append (Segment.append LastEast.part52326400 LastEast.part52327424) (Segment.append LastEast.part52328448 LastEast.part52329472))))))

theorem state52330496 : walk word blank 52330496 = decode thin LastEast.at52330496 :=
  advance state52329472 LastEast.part52330496

theorem state52331520 : walk word blank 52331520 = decode thin LastEast.at52331520 :=
  advance state52330496 LastEast.part52331520

theorem state52332544 : walk word blank 52332544 = decode thin LastEast.at52332544 :=
  advance state52331520 LastEast.part52332544

end AtlasFrontier.SwitchGuard.Loss48
