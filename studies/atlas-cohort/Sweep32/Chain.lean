import Switch32
import Sweep32.NorthwestPair

/-! The states used by the loss tests are already in the main replay.
Only their last partial interval is computed a second time. -/
namespace AtlasFrontier.SwitchGuard.Loss32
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
    Segment thin word ThirtyTwo.at33554432 NorthwestPair.at34465562 911130 :=
  NorthwestPair.checked

theorem finish : walk word blank 34465562 = decode thin NorthwestPair.at34465562 :=
  advance Switch32.checkpoint.1 interval

theorem state34442240 : walk word blank 34442240 = decode thin NorthwestPair.at34442240 :=
  advance Switch32.checkpoint.1 (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append NorthwestPair.block33570816 (Segment.append NorthwestPair.block33587200 NorthwestPair.block33603584)) (Segment.append (Segment.append NorthwestPair.block33619968 NorthwestPair.block33636352) (Segment.append NorthwestPair.block33652736 NorthwestPair.block33669120))) (Segment.append (Segment.append NorthwestPair.block33685504 (Segment.append NorthwestPair.block33701888 NorthwestPair.block33718272)) (Segment.append (Segment.append NorthwestPair.block33734656 NorthwestPair.block33751040) (Segment.append NorthwestPair.block33767424 NorthwestPair.block33783808)))) (Segment.append (Segment.append (Segment.append NorthwestPair.block33800192 (Segment.append NorthwestPair.block33816576 NorthwestPair.block33832960)) (Segment.append (Segment.append NorthwestPair.block33849344 NorthwestPair.block33865728) (Segment.append NorthwestPair.block33882112 NorthwestPair.block33898496))) (Segment.append (Segment.append NorthwestPair.block33914880 (Segment.append NorthwestPair.block33931264 NorthwestPair.block33947648)) (Segment.append (Segment.append NorthwestPair.block33964032 NorthwestPair.block33980416) (Segment.append NorthwestPair.block33996800 NorthwestPair.block34013184))))) (Segment.append (Segment.append (Segment.append (Segment.append NorthwestPair.block34029568 (Segment.append NorthwestPair.block34045952 NorthwestPair.block34062336)) (Segment.append (Segment.append NorthwestPair.block34078720 NorthwestPair.block34095104) (Segment.append NorthwestPair.block34111488 NorthwestPair.block34127872))) (Segment.append (Segment.append NorthwestPair.block34144256 (Segment.append NorthwestPair.block34160640 NorthwestPair.block34177024)) (Segment.append (Segment.append NorthwestPair.block34193408 NorthwestPair.block34209792) (Segment.append NorthwestPair.block34226176 NorthwestPair.block34242560)))) (Segment.append (Segment.append (Segment.append NorthwestPair.block34258944 (Segment.append NorthwestPair.block34275328 NorthwestPair.block34291712)) (Segment.append (Segment.append NorthwestPair.block34308096 NorthwestPair.block34324480) (Segment.append NorthwestPair.block34340864 NorthwestPair.block34357248))) (Segment.append (Segment.append (Segment.append NorthwestPair.block34373632 NorthwestPair.block34390016) (Segment.append NorthwestPair.block34406400 NorthwestPair.block34422784)) (Segment.append (Segment.append NorthwestPair.block34439168 NorthwestPair.part34440192) (Segment.append NorthwestPair.part34441216 NorthwestPair.part34442240))))))

theorem state34443264 : walk word blank 34443264 = decode thin NorthwestPair.at34443264 :=
  advance state34442240 NorthwestPair.part34443264

theorem state34444288 : walk word blank 34444288 = decode thin NorthwestPair.at34444288 :=
  advance state34443264 NorthwestPair.part34444288

theorem state34447104 : walk word blank 34447104 = decode thin NorthwestPair.at34447104 :=
  advance state34444288 (Segment.append (Segment.append (Segment.append NorthwestPair.part34445312 NorthwestPair.part34445568) (Segment.append NorthwestPair.part34445824 NorthwestPair.part34446080)) (Segment.append (Segment.append NorthwestPair.part34446336 NorthwestPair.part34446592) (Segment.append NorthwestPair.part34446848 NorthwestPair.part34447104)))

theorem state34447360 : walk word blank 34447360 = decode thin NorthwestPair.at34447360 :=
  advance state34447104 NorthwestPair.part34447360

theorem state34448384 : walk word blank 34448384 = decode thin NorthwestPair.at34448384 :=
  advance state34447360 NorthwestPair.part34448384

theorem state34454528 : walk word blank 34454528 = decode thin NorthwestPair.at34454528 :=
  advance state34448384 (Segment.append (Segment.append NorthwestPair.part34449408 (Segment.append NorthwestPair.part34450432 NorthwestPair.part34451456)) (Segment.append NorthwestPair.part34452480 (Segment.append NorthwestPair.part34453504 NorthwestPair.part34454528)))

theorem state34458624 : walk word blank 34458624 = decode thin NorthwestPair.at34458624 :=
  advance state34454528 (Segment.append (Segment.append NorthwestPair.part34455552 NorthwestPair.part34456576) (Segment.append NorthwestPair.part34457600 NorthwestPair.part34458624))

theorem state34459648 : walk word blank 34459648 = decode thin NorthwestPair.at34459648 :=
  advance state34458624 NorthwestPair.part34459648

theorem state34460928 : walk word blank 34460928 = decode thin NorthwestPair.at34460928 :=
  advance state34459648 (Segment.append NorthwestPair.part34460672 NorthwestPair.part34460928)

theorem state34461184 : walk word blank 34461184 = decode thin NorthwestPair.at34461184 :=
  advance state34460928 NorthwestPair.part34461184

theorem state34462720 : walk word blank 34462720 = decode thin NorthwestPair.at34462720 :=
  advance state34461184 (Segment.append (Segment.append NorthwestPair.part34461440 (Segment.append NorthwestPair.part34461696 NorthwestPair.part34461952)) (Segment.append NorthwestPair.part34462208 (Segment.append NorthwestPair.part34462464 NorthwestPair.part34462720)))

theorem state34464768 : walk word blank 34464768 = decode thin NorthwestPair.at34464768 :=
  advance state34462720 (Segment.append NorthwestPair.part34463744 NorthwestPair.part34464768)

end AtlasFrontier.SwitchGuard.Loss32
