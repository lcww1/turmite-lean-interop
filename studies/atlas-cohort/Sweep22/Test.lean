import TurmiteInterop.CornerCertificate
import TurmiteInterop.MovingReplay

/-! Test a single extreme at the landing of a short replay. Two virtual
points cover the parts of the frame strictly behind it on either axis.
The points need not have been reached. -/
namespace AtlasFrontier.Sweep22
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay
set_option autoImplicit false

def canopy (sx sy : Bool) (z : Cell) (n : Int) : Marks :=
  [(z,0), ((z.1 + (if sx then -1 else 1), if sy then n else -n),0),
   ((if sx then n else -n,z.2 + (if sy then -1 else 1)),0)]

def test (f : Replay.Frame) (w : Word) (sx sy : Bool) (z : Cell)
    (a : Snapshot) (steps : Nat) : Bool :=
  match MovingReplay.run f w steps a with
  | none => false
  | some b =>
    let m := canopy sx sy z 1024
    b.cell == z && m.covers sx sy (0,0) && m.tiles sx sy f b.board

end AtlasFrontier.Sweep22
