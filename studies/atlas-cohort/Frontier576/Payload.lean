import Frontier576.Profile
import TurmiteInterop.CheckpointAccounting

/-! Count values directly in the certificates as well as by the cost model. -/
namespace AtlasFrontier.Short.Through576
open TurmiteInterop.CheckpointReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem direct :
    extended.map (fun x => supplied x.parts) = proposed.map (fun p => charge p.1 p.2) ∧
    (extended.map (fun x => supplied x.parts)).sum = 1072 := by decide +kernel

open TurmiteInterop TurmiteInterop.SparseReplay

private def clean : Board → Bool
  | .empty => true
  | .node v l r => clean l && clean r && decide (¬(v = 0 ∧ l = .empty ∧ r = .empty))

private theorem pruned (b : Board) : clean b = true ↔ b.Pruned := by
  induction b with
  | empty => simp [clean,Board.Pruned]
  | node _ _ _ hl hr => simp only [clean,Board.Pruned,Bool.and_eq_true,decide_eq_true_eq,hl,hr,and_assoc]

theorem starts_pruned (x : Extended) (mem : x ∈ extended) : x.start.board.Pruned := by
  have h : extended.all (fun e => clean e.start.board) = true := by decide +kernel
  exact (pruned _).mp (List.all_eq_true.mp h x mem)

/-- Every placement has a successful encoding, including all 21 legal ones. -/
theorem available (x : Extended) (mem : x ∈ extended) (ys : List Bool) (len : ys.length = 7) :
    ∃ ds, layout ds = ys ∧
      CheckpointReplay.chain wide (ant x.seed.row.band) x.start 256 ds = true :=
  realize (starts_pruned x mem) x.checked ys (len.trans x.length.symm)

/-- The exhibited encoding wins against all actual legal replays at these boundaries. -/
theorem least_payload (x : Extended) (mem : x ∈ extended) {ds : List Checkpoint}
    (other : CheckpointReplay.chain wide (ant x.seed.row.band) x.start 256 ds = true)
    (legal : Legal (layout ds)) (len : ds.length = 7) :
    supplied x.parts ≤ supplied ds ∧
    (supplied x.parts = supplied ds → patches (layout x.parts) ≤ patches (layout ds)) := by
  have here : measure x ∈ proposed := exact_prices ▸ List.mem_map_of_mem mem
  exact best_chain (starts_pruned x mem) x.checked (List.all_eq_true.mp optimal_all _ here)
    other legal (len.trans x.length.symm)

end AtlasFrontier.Short.Through576
