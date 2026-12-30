import Frontier.Resume
import TurmiteInterop.ReplayCut
import Sparse.LR

/-! Match a frontier entrance inside a verified sparse block.

The observation window may be wider than the final frame. Its finite
target list is queried on the actual decoded board. The LR application
uses the original 1,024-spaced snapshots through 9,216 but no terminal
snapshot or entrance theorem from that replay.
-/
namespace AtlasFrontier.Handoff
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- Exact endpoint observations, allowing partial tiles and exterior targets. -/
def test (r : Record) (w : Window) (f : Replay.Frame) (a : Snapshot) : Bool :=
  decide (a.cell = r.start.cell) && decide (a.heading = PowerTransfer.side r.start.face) &&
    (w.targets r.band).all fun z =>
      decide (read f a.board z = (r.band.expand r.start).symbols z)

variable {r : Record} {w : Window} {f g : Replay.Frame} {a b c : Snapshot} {k m n : Nat}

/-- A proved segment supplies the missing write bound for the suffix.
The remaining obligation is equivalent to a finite comparison. -/
theorem remaining_iff (s : Segment f (ant r.band) a b n) (sub : coversFrame w f) :
    Remaining r w (decode f a) n ↔ test r w f b = true := by
  unfold Remaining
  rw [s.destination]
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨_,pos,face,field⟩
    exact ⟨⟨pos,face⟩,field⟩
  · rintro ⟨⟨posEq,face⟩,field⟩
    refine ⟨?_,posEq,face,field⟩
    intro i lt
    have h := s.bounded i lt
    unfold coversFrame at sub
    unfold Replay.Frame.Inside at h
    unfold TurmiteLean.Highways.Frontier.Panel.Inside
    omega

/-- Cut anywhere inside the verified terminal block, including at either end. -/
theorem through_cut (s : Segment f (ant r.band) a b m)
    (room : (ant r.band).turns.length ≤ 2^f.bits) (le : n ≤ m) (sub : coversFrame w f) :
    Remaining r w (decode f a) n ↔ test r w f (ReplayCut.checkpoint s room le) = true :=
  remaining_iff (ReplayCut.cut s room le).2.1 sub

/-- Join an earlier blank prefix to the terminal block. A change of
frame or encoding at the join is allowed if the states agree everywhere. -/
theorem entry (prefixProof : Segment g (ant r.band) initial c k)
    (s : Segment f (ant r.band) a b m)
    (same : decode g c = decode f a) (room : (ant r.band).turns.length ≤ 2^f.bits)
    (early : k ≤ r.clock) (late : r.clock-k ≤ m)
    (sub : coversFrame w g) (inside : coversFrame w f)
    (done : w.finished r.band = true)
    (pass : test r w f (ReplayCut.checkpoint s room late) = true) :
    r.Hit := by
  apply resume_from prefixProof.from_blank.2 prefixProof.resume sub early done
  rw [same]
  exact (through_cut s room late inside).mpr pass

namespace LR
open Verified.LR (band grid window evidence cutoff)
open Sparse.LR (at1024 at2048 at3072 at4096 at5120 at6144 at7168 at8192 at9216)

def row := record 9977 evidence

theorem part1024 : Segment grid (ant band) initial at1024 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part2048 : Segment grid (ant band) at1024 at2048 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part3072 : Segment grid (ant band) at2048 at3072 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part4096 : Segment grid (ant band) at3072 at4096 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part5120 : Segment grid (ant band) at4096 at5120 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part6144 : Segment grid (ant band) at5120 at6144 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part7168 : Segment grid (ant band) at6144 at7168 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part8192 : Segment grid (ant band) at7168 at8192 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part9216 : Segment grid (ant band) at8192 at9216 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem start : Segment grid (ant band) initial at9216 9216 :=
  Segment.append
    ((part1024.append part2048).append (part3072.append part4096))
    ((part5120.append part6144).append (part7168.append (part8192.append part9216)))

def at10095 : Snapshot := ⟨(20,7),.east,(.node 0x266067a049a08de01170eef02d48bb7c2d3c036c03000b3d12e716920c0c0600 (.node 0xdab2ff5406c4099406659e133c3186100000000000000000000000000000000 (.node 0x0 (.node 0x1000000010000000100010000000000000000000000000000000000000000 .empty .empty) (.node 0x1000100000000 .empty .empty)) (.node 0x4c111c84f65b720733ef5818603dff4fcff9b771ad43f829d9449f6347916885 (.node 0xffcc0026000d012101c020d9ec523a83a791dbf56d1f88a7c4c1 .empty .empty) .empty)) (.node 0xcd5002400240012000c00000000000000000000000000000000000000000000 (.node 0xd9a0de20904069303d88a844e204210830982cf4b8c4a1889a48ff18bd8024a0 (.node 0x4000c000cc008e00d500d10076008580a0c0 .empty .empty) .empty) (.node 0xc56e331b914aab09e16b6a5df734646700bc0cb112fd20fa20b7211e2c621f4c (.node 0x33004f00e300a40cd4748829cd2ecb823ed8bc75ab145b9006 .empty .empty) .empty)))⟩

theorem endBlock : Segment grid (ant band) at9216 at10095 879 :=
  MovingReplay.certify (by decide +kernel)

theorem first_exit :
    (∀ t, t < 10095 → grid.Inside (pos (ant band) blank t)) ∧
    pos (ant band) blank 10095 = (20,7) ∧ ¬ grid.Inside (pos (ant band) blank 10095) := by
  have chain : Segment grid (ant band) initial at10095 10095 := start.append endBlock
  refine ⟨chain.from_blank.2,?_⟩
  unfold pos
  rw [chain.from_blank.1]
  decide +kernel

abbrev cut (n : Nat) (h : n ≤ 879) := ReplayCut.checkpoint endBlock (by decide) h

/-- The natural final block ends with its head outside the frame. -/
theorem horizon (n : Nat) :
    (MovingReplay.run grid (ant band) n initial).isSome = true ↔ n ≤ 10095 := by
  rw [ReplayCut.succeeds_iff (by decide), SparseReplay.start]
  constructor
  · intro all
    apply Nat.le_of_not_lt
    intro h
    exact first_exit.2.2 (all _ (by omega))
  exact fun le i lt => first_exit.1 i (by omega)

theorem matched : test row window grid (cut 761 (by decide)) = true := by decide +kernel

theorem remainder : Remaining row window (decode grid at9216) 761 :=
  (through_cut (r := row) endBlock (by decide) (by decide) (by decide)).mpr matched

theorem hit : row.Hit :=
  entry (r := row) start endBlock rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) cutoff matched

theorem classified : Classified band blank 9977 104 1 false := row.from_blank hit

theorem rigid : Rigid band blank 104 := classified.outcome

/-- Recover the same entrance by replaying only the final eleven moves
from a different, nonuniform checkpoint. -/
theorem last11 : Segment grid (ant band) (cut 750 (by decide)) (cut 761 (by decide)) 11 :=
  ReplayCut.suffix (ReplayCut.cut endBlock (by decide) (by decide : 761 ≤ 879)).2.1
    (by decide : 750 ≤ 761) (ReplayCut.cut endBlock (by decide) (by decide : 750 ≤ 879)).2.1

theorem last_remainder : Remaining row window (decode grid (cut 750 (by decide))) 11 :=
  (remaining_iff (r := row) last11 (by decide)).mpr matched

theorem recut :
    MovingReplay.check grid (ant band) (cut 750 (by decide)) 11 (cut 761 (by decide)) = true ∧
    MovingReplay.check grid (ant band) (cut 750 (by decide)) 10 (cut 761 (by decide)) = false :=
  by decide +kernel

/-- The clocks immediately before and after the entrance fail. -/
theorem neighbors :
    test row window grid (cut 760 (by decide)) = false ∧
    test row window grid (cut 762 (by decide)) = false := by decide +kernel

/-- An active mark matters. The same edit at a site off the sweep is
invisible to the entrance test, although the actual tape differs. -/
theorem marks :
    let t := cut 761 (by decide)
    let changed := {t with board := put grid t.board (15,10) 0}
    let off := {t with board := put grid t.board (0,0) 0}
    test row window grid changed = false ∧
      test row window grid off = true ∧
      read grid off.board (0,0) ≠ read grid t.board (0,0) := by decide +kernel

/-- Separate regression check against the earlier terminal trie.
Neither the suffix proof nor the classification uses this comparison. -/
theorem agrees : cut 761 (by decide) = Sparse.LR.at9977 := by decide +kernel

end LR
end AtlasFrontier.Handoff
