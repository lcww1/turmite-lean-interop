import Frontier726.Opening
import TurmiteInterop.IntervalReplay
import TurmiteInterop.ReplayTile

/-! A trail checks one complete destination per 256 moves. Its indices
count intervals, source occurrences, translated blocks, their total
duration and the number of intervals containing at least one hit. -/
namespace AtlasFrontier.Short.Through876
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.IntervalReplay
open Through726 (Opening)
set_option autoImplicit false

def wide : Replay.Frame := widen grid 2 2 2 2

inductive Trail (w : Word) : Snapshot → Snapshot → Nat → Nat → Nat → Nat → Nat → Prop where
  | interval {a b : Snapshot} {ps : List (Part w)}
      (ok : IntervalReplay.check wide w a 256 b ps = true) :
      Trail w a b 1 (seeded ps) (hits ps) (reused ps) (if hits ps > 0 then 1 else 0)
  | append {a b c : Snapshot} {m n i j k l s t u v : Nat}
      (left : Trail w a b m i j s u) (right : Trail w b c n k l t v) :
      Trail w a c (m+n) (i+k) (j+l) (s+t) (u+v)

theorem Trail.sound {w : Word} {a b : Snapshot} {n i j s u : Nat}
    (t : Trail w a b n i j s u) : Segment wide w a b (n*256) := by
  induction t with
  | interval ok => exact IntervalReplay.certify ok
  | append _ _ ih jh =>
    rw [Nat.add_mul]
    exact ih.append jh

structure Track where
  row : Record
  start : Snapshot
  last : Snapshot
  sources : Nat
  hits : Nat
  reused : Nat
  active : Nat
  checked : Trail (ant row.band) start last 31 sources hits reused active

structure Extended where
  seed : Opening
  track : Track
  exact_row : seed.row = track.row
  seam : liftTile 2 2 2 seed.last = track.start

theorem Extended.proof (x : Extended) :
    Segment wide (ant x.seed.row.band) initial x.track.last 8192 := by
  have head := of_tile 2 2 2 2 rfl rfl x.seed.proof
  rw [x.seam,x.exact_row] at head
  rw [x.exact_row]
  exact head.append x.track.checked.sound

end AtlasFrontier.Short.Through876
