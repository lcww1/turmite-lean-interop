import ShortFrontier.Seed
import TurmiteInterop.SeedTransfer

/-! A new spelling can borrow a 256-move opening from a different
spelling if the final phases account for every increment and both
words agree on all phases that could have been read. -/
namespace AtlasFrontier.Short.Through726
open TurmiteInterop TurmiteInterop.Replay
set_option autoImplicit false

inductive Opening where
  | direct (s : Seed)
  | borrow (s : Seed) (r : Record) (k : Nat) (sites : List Cell)
      (different : s.row.spelling ≠ r.spelling)
      (ok : SeedTransfer.check grid (ant s.row.band) (ant r.band) s.last 256 k sites = true)

def Opening.origin : Opening → Seed
  | .direct s | .borrow s .. => s

def Opening.row : Opening → Record
  | .direct s => s.row
  | .borrow _ r .. => r

def Opening.last (x : Opening) := x.origin.last

def Opening.borrowed : Opening → Bool
  | .direct _ => false
  | .borrow .. => true

theorem Opening.proof (x : Opening) : grid.Segment (ant x.row.band) initial x.last 256 := by
  cases x with
  | direct s => exact s.proof
  | borrow s r k sites _ ok => exact SeedTransfer.certify s.proof ok

theorem Opening.agree (x : Opening) {i : Nat} (le : i ≤ 256) :
    walk (ant x.row.band) blank i = walk (ant x.origin.row.band) blank i := by
  cases x with
  | direct => rfl
  | borrow s r k sites _ ok => exact SeedTransfer.sound s.proof ok le

end AtlasFrontier.Short.Through726
