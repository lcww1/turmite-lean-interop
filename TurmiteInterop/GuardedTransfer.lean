module

public import TurmiteInterop.GuardedReplay

/-!
# Transport a guarded replay to a partially specified tape

Agreement is required on the allowed cells in the storage frame. No
constraint is placed on the rest of the target tape. In particular the
source may be obtained by deleting even nonzero tiles of the target.
-/
@[expose] public section
namespace TurmiteInterop.GuardedReplay
open SparseReplay
set_option autoImplicit false

/-- The whole pose and the specified part of the field agree. -/
structure Agree (R : Cell → Prop) (a b : State) : Prop where
  cell : a.cell = b.cell
  heading : a.heading = b.heading
  field : ∀ z, R z → a.symbols z = b.symbols z

variable {R : Cell → Prop} {s t : State} {w : Word} {n : Nat}

theorem Agree.step (h : Agree R s t) (mem : R s.cell) :
    Agree R (TurmiteInterop.step w s) (TurmiteInterop.step w t) := by
  have eq : s.read = t.read := (h.field _ mem).trans (congrArg t.symbols h.cell)
  refine ⟨?_,?_,?_⟩
  · simp only [TurmiteInterop.step,eq,h.heading,h.cell]
  · simp only [TurmiteInterop.step,eq,h.heading]
  · intro z hz
    simp only [TurmiteInterop.step,eq,h.cell,h.field z hz]

theorem Agree.walk (h : Agree R s t) (ok : ∀ i, i < n → R (pos w s i)) :
    Agree R (TurmiteInterop.walk w s n) (TurmiteInterop.walk w t n) := by
  induction n with
  | zero => exact h
  | succ i ih => exact (ih (fun j hj => ok j (by omega))).step (ok i (by omega))

variable {allow : Cell → Bool} {f : Replay.Frame} {a b : Snapshot}

def region (allow : Cell → Bool) (f : Replay.Frame) (z : Cell) :=
  f.Inside z ∧ allow z = true

/-- Preserve both the arbitrary target's departure guard and the endpoint
phases on all allowed cells. Nothing is inferred about its other digits. -/
theorem Guarded.transfer (checked : Guarded allow f w a b n)
    (same : Agree (region allow f) (SparseReplay.decode f a) t) :
    Agree (region allow f) (SparseReplay.decode f b) (walk w t n) ∧
    ∀ i, i < n → region allow f (pos w t i) := by
  have safe (i : Nat) (hi : i < n) : region allow f (pos w (SparseReplay.decode f a) i) :=
    ⟨checked.segment.bounded i hi,checked.inside i hi⟩
  refine ⟨checked.segment.destination ▸ same.walk safe,?_⟩
  intro i hi
  have eq := (same.walk (n:=i) (w:=w) (fun j hj => safe j (by omega))).cell
  rw [pos,← eq]
  exact safe i hi

/-- A list of keys suffices if it covers every allowed cell in the frame.
The target is allowed to have arbitrary other tiles. -/
theorem agree_tiles {c : Snapshot} (keys : List Nat)
    (cover : ∀ z, region allow f z → tile f z ∈ keys)
    (pose : a.cell = c.cell ∧ a.heading = c.heading)
    (ok : (keys.all fun k => decide (a.board.lookup k = c.board.lookup k)) = true) :
    Agree (region allow f) (SparseReplay.decode f a) (SparseReplay.decode f c) := by
  refine ⟨pose.1,pose.2,?_⟩
  intro z hz
  have eq := of_decide_eq_true (List.all_eq_true.mp ok _ (cover z hz))
  simp only [SparseReplay.decode,SparseReplay.read,hz.1,ite_true,eq]

end TurmiteInterop.GuardedReplay
