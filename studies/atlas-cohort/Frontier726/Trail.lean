import ShortFrontier.Seed
import TurmiteInterop.LocalReplay
import TurmiteInterop.MovingReplay
import TurmiteInterop.ReplayTile

/-! A replay tree counts translated blocks and the number of footprint
entries inspected. A reused leaf needs a checked source and a nonzero
translation. Every leaf carries its actual duration. -/
namespace AtlasFrontier.Short.Through726
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

def wide : Replay.Frame := widen grid 2 2 1 1

inductive Trail (w : Word) : Snapshot → Snapshot → Nat → Nat → Nat → Prop where
  | direct {a b : Snapshot} {n : Nat} (done : Segment wide w a b n) :
      Trail w a b n 0 0
  | translated {a b c d : Snapshot} {sites : List Cell} {v : Cell}
      (src : LocalReplay.sourceCheck wide w a 16 b sites = true)
      (moved : v ≠ (0,0))
      (ok : LocalReplay.check wide (decode wide a) (decode wide b) sites v c d = true) :
      Trail w c d 16 1 sites.length
  | append {a b c : Snapshot} {m n i j k l : Nat}
      (first : Trail w a b m i j) (second : Trail w b c n k l) :
      Trail w a c (m+n) (i+k) (j+l)

theorem Trail.sound {w : Word} {a b : Snapshot} {n i j : Nat} (t : Trail w a b n i j) :
    Segment wide w a b n := by
  induction t with
  | direct done => exact done
  | @translated _ _ _ _ _ v src _ ok =>
    exact LocalReplay.certify (v := v) (LocalReplay.source src) ok
  | append _ _ ih jh => exact ih.append jh

structure Track where
  row : Record
  start : Snapshot
  last : Snapshot
  hits : Nat
  footprint : Nat
  checked : Trail (ant row.band) start last 3840 hits footprint

end AtlasFrontier.Short.Through726
