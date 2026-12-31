import Switch40
import Sweep40.FortyOne
import Sweep40.LastWest

/-! The states used by the loss tests are already in the main replay.
Only their last partial interval is computed a second time. -/
namespace AtlasFrontier.SwitchGuard.Loss40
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
    Segment thin word Forty.at41943040 LastWest.at44072756 2129716 :=
  FortyOne.checked.append LastWest.checked

theorem finish : walk word blank 44072756 = decode thin LastWest.at44072756 :=
  advance Switch40.checkpoint.1 interval

theorem state44048384 : walk word blank 44048384 = decode thin LastWest.at44048384 :=
  advance Switch40.checkpoint.1 (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append FortyOne.checked LastWest.block43008000) (Segment.append LastWest.block43024384 LastWest.block43040768)) (Segment.append (Segment.append LastWest.block43057152 LastWest.block43073536) (Segment.append LastWest.block43089920 (Segment.append LastWest.block43106304 LastWest.block43122688)))) (Segment.append (Segment.append (Segment.append LastWest.block43139072 LastWest.block43155456) (Segment.append LastWest.block43171840 LastWest.block43188224)) (Segment.append (Segment.append LastWest.block43204608 LastWest.block43220992) (Segment.append LastWest.block43237376 (Segment.append LastWest.block43253760 LastWest.block43270144))))) (Segment.append (Segment.append (Segment.append (Segment.append LastWest.block43286528 LastWest.block43302912) (Segment.append LastWest.block43319296 LastWest.block43335680)) (Segment.append (Segment.append LastWest.block43352064 LastWest.block43368448) (Segment.append LastWest.block43384832 (Segment.append LastWest.block43401216 LastWest.block43417600)))) (Segment.append (Segment.append (Segment.append LastWest.block43433984 LastWest.block43450368) (Segment.append LastWest.block43466752 LastWest.block43483136)) (Segment.append (Segment.append LastWest.block43499520 LastWest.block43515904) (Segment.append LastWest.block43532288 (Segment.append LastWest.block43548672 LastWest.block43565056)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append LastWest.block43581440 LastWest.block43597824) (Segment.append LastWest.block43614208 LastWest.block43630592)) (Segment.append (Segment.append LastWest.block43646976 LastWest.block43663360) (Segment.append LastWest.block43679744 (Segment.append LastWest.block43696128 LastWest.block43712512)))) (Segment.append (Segment.append (Segment.append LastWest.block43728896 LastWest.block43745280) (Segment.append LastWest.block43761664 LastWest.block43778048)) (Segment.append (Segment.append LastWest.block43794432 LastWest.block43810816) (Segment.append LastWest.block43827200 (Segment.append LastWest.block43843584 LastWest.block43859968))))) (Segment.append (Segment.append (Segment.append (Segment.append LastWest.block43876352 LastWest.block43892736) (Segment.append LastWest.block43909120 LastWest.block43925504)) (Segment.append (Segment.append LastWest.block43941888 LastWest.block43958272) (Segment.append LastWest.block43974656 (Segment.append LastWest.block43991040 LastWest.block44007424)))) (Segment.append (Segment.append (Segment.append LastWest.block44023808 LastWest.block44040192) (Segment.append LastWest.part44041216 (Segment.append LastWest.part44042240 LastWest.part44043264))) (Segment.append (Segment.append LastWest.part44044288 LastWest.part44045312) (Segment.append LastWest.part44046336 (Segment.append LastWest.part44047360 LastWest.part44048384)))))))

theorem state44049408 : walk word blank 44049408 = decode thin LastWest.at44049408 :=
  advance state44048384 LastWest.part44049408

theorem state44051456 : walk word blank 44051456 = decode thin LastWest.at44051456 :=
  advance state44049408 (Segment.append LastWest.part44050432 LastWest.part44051456)

theorem state44053504 : walk word blank 44053504 = decode thin LastWest.at44053504 :=
  advance state44051456 (Segment.append LastWest.part44052480 LastWest.part44053504)

theorem state44054528 : walk word blank 44054528 = decode thin LastWest.at44054528 :=
  advance state44053504 LastWest.part44054528

theorem state44055552 : walk word blank 44055552 = decode thin LastWest.at44055552 :=
  advance state44054528 LastWest.part44055552

theorem state44060672 : walk word blank 44060672 = decode thin LastWest.at44060672 :=
  advance state44055552 (Segment.append (Segment.append LastWest.part44056576 LastWest.part44057600) (Segment.append LastWest.part44058624 (Segment.append LastWest.part44059648 LastWest.part44060672)))

theorem state44065536 : walk word blank 44065536 = decode thin LastWest.at44065536 :=
  advance state44060672 (Segment.append (Segment.append (Segment.append (Segment.append LastWest.part44061696 LastWest.part44061952) (Segment.append LastWest.part44062208 LastWest.part44062464)) (Segment.append (Segment.append LastWest.part44062720 LastWest.part44062976) (Segment.append LastWest.part44063232 LastWest.part44063488))) (Segment.append (Segment.append (Segment.append LastWest.part44063744 LastWest.part44064000) (Segment.append LastWest.part44064256 LastWest.part44064512)) (Segment.append (Segment.append LastWest.part44064768 LastWest.part44065024) (Segment.append LastWest.part44065280 LastWest.part44065536))))

theorem state44065792 : walk word blank 44065792 = decode thin LastWest.at44065792 :=
  advance state44065536 LastWest.part44065792

theorem state44066816 : walk word blank 44066816 = decode thin LastWest.at44066816 :=
  advance state44065792 LastWest.part44066816

theorem state44067840 : walk word blank 44067840 = decode thin LastWest.at44067840 :=
  advance state44066816 LastWest.part44067840

theorem state44069888 : walk word blank 44069888 = decode thin LastWest.at44069888 :=
  advance state44067840 (Segment.append LastWest.part44068864 LastWest.part44069888)

theorem state44072704 : walk word blank 44072704 = decode thin LastWest.at44072704 :=
  advance state44069888 (Segment.append (Segment.append (Segment.append LastWest.part44070912 LastWest.part44071168) (Segment.append LastWest.part44071424 LastWest.part44071680)) (Segment.append (Segment.append LastWest.part44071936 LastWest.part44072192) (Segment.append LastWest.part44072448 LastWest.part44072704)))

end AtlasFrontier.SwitchGuard.Loss40
