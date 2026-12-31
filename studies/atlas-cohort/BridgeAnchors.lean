import Continue.Bridge
import Mega88.Guard

/-! Verify a frame exit starting at an arbitrary checkpoint. Two local
proofs suffice, together with the padding check and the exit position.
Times in Crossing are relative to the supplied checkpoint. -/
namespace AtlasFrontier.BridgeAnchors
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

structure Crossing (g : Replay.Frame) (p : Continue.Padding) (w : Word)
    (a c : Snapshot) (m n : Nat) (z : Cell) : Prop where
  inside : ∀ i, i < m → p.source.Inside (pos w (decode p.source a) i)
  landing : pos w (decode p.source a) m = z
  outside : ¬ p.source.Inside z
  guard : ∀ i, i < m+n → g.Inside (pos w (decode p.source a) i)
  endpoint : walk w (decode p.source a) (m+n) = decode p.target c

/-- Glue guarded proofs across a frame change. There is no requirement
that the old frame contain the first landing outside it. -/
theorem cross {g : Replay.Frame} {p : Continue.Padding} {w : Word}
    {a b d c : Snapshot} {m n : Nat} {z : Cell}
    (left : Mega88.Guarded g p.source w a b m)
    (same : p.check b d = true)
    (right : Mega88.Guarded g p.target w d c n)
    (exit : b.cell = z) (out : ¬ p.source.Inside z) :
    Crossing g p w a c m n z := by
  have resume (k : Nat) :
      walk w (decode p.source a) (m+k) = walk w (decode p.target d) k := by
    induction k with
    | zero => exact left.segment.destination.trans (Continue.Padding.decode_eq same).symm
    | succ k ih => exact congrArg (step w) ih
  refine ⟨left.segment.bounded,?_,out,?_,(resume n).trans right.segment.destination⟩
  · exact (congrArg State.cell left.segment.destination).trans exit
  intro i hi
  by_cases early : i < m
  · exact left.inside i early
  unfold pos
  rw [show i = m+(i-m) by omega,resume]
  exact right.inside (i-m) (by omega)

end AtlasFrontier.BridgeAnchors
