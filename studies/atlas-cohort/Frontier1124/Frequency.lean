import Frontier876.Index

/-! Each log entry identifies two actual blank walk events and their
instructions in a checked sequence. The counts omit the seed itself.
Candidate selection and timing are external to these theorems. -/
namespace AtlasFrontier.Short.Through1124.Frequency
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.IntervalReplay
open Through876
set_option autoImplicit false
set_option maxRecDepth 65536

inductive Checked (g : Replay.Frame) (w : Word) : Snapshot → Snapshot → Plans w → Prop where
  | one {a b : Snapshot} {p : List (Part w)}
      (ok : IntervalReplay.check g w a 256 b p = true) : Checked g w a b [p]
  | join {a b c : Snapshot} {u v : Plans w}
      (l : Checked g w a b u) (r : Checked g w b c v) : Checked g w a c (u++v)

variable {g : Replay.Frame}

theorem Checked.segment {w : Word} {a b : Snapshot} {ps : Plans w} (c : Checked g w a b ps) :
    Segment g w a b (ps.length * 256) := by
  induction c with
  | one ok => exact IntervalReplay.certify ok
  | join _ _ l r => rw [List.length_append,Nat.add_mul]; exact l.append r

structure Edge (w : Word) (plans : Plans w) where
  earlier : Nat
  later : Nat
  delta : Cell
  sites : Nat
  different : Nat
  nonzero : delta ≠ (0,0)
  times : 256 ≤ earlier ∧ earlier+16 ≤ later ∧ later+16 ≤ 256 + plans.length*256
  bound : ∃ x y xs, ∃ c : TurnReplay.Certificate w x y 16 xs,
    instruction plans earlier = some (.turnSeed c) ∧
    instruction plans later = some (.turnHit delta c) ∧ xs.length = sites
  poses : ∀ k, k ≤ 16 →
    pos w blank (later+k) = shift delta (pos w blank (earlier+k)) ∧
    dir w blank (later+k) = dir w blank (earlier+k)
  letters : ∀ k, k < 16 →
    letter w (old w blank (later+k)) = letter w (old w blank (earlier+k))
  count : Reads.unequal w (walk w blank earlier) (walk w blank later) 16 = different

variable {w : Word} {a b : Snapshot} {x y : State} {xs : List TurnReplay.Entry}
  {plan : List (Part w)} {ds : List Nat} {m i : Nat}
  {proof : TurnReplay.Certificate w x y 16 xs}

theorem seed_event (pre : Segment g w initial a m)
    (ok : IntervalReplay.check g w a 256 b plan = true)
    (j k : Nat) (whereAt : plan = plan.take j ++ .turnSeed proof :: plan.drop (j+1))
    (time : duration (plan.take j) = k) :
    Event w blank (m+k) (.turnSeed proof) :=
  event_of_cut pre.from_blank.1 ok ⟨_,_,whereAt,time.symm⟩

def link (plans : Plans w) (earlier : Event w blank i (.turnSeed proof))
    (pre : Segment g w initial a m)
    (ok : Reads.check g w a 256 b plan ds = true)
    (v : Cell) (j later d : Nat)
    (atSeed : instruction plans i = some (.turnSeed proof))
    (atHit : instruction plans later = some (.turnHit v proof))
    (whereAt : plan = plan.take j ++ .turnHit v proof :: plan.drop (j+1))
    (time : m + duration (plan.take j) = later)
    (picked : ds[Reads.turnHits (plan.take j)]? = some d)
    (moved : v ≠ (0,0)) (ordered : 256 ≤ i ∧ i+16 ≤ later ∧ later+16 ≤ 256 + plans.length*256) :
    Edge w plans := by
  have h : Event w blank (m+duration (plan.take j)) (.turnHit v proof) :=
    event_of_cut pre.from_blank.1 (Reads.checked ok) ⟨_,_,whereAt,rfl⟩
  have count := Reads.paired (left := plan.take j) (right := plan.drop (j+1))
    (v := v) pre.from_blank.1 ok whereAt earlier picked
  rw [time] at h count
  exact ⟨i,later,v,xs.length,d,moved,ordered,⟨_,_,_,proof,atSeed,atHit,rfl⟩,
    fun _ => observed_turn earlier h,
    fun _ => observed_instruction earlier h,count⟩

/-- A log for any minimum number of uses. The two membership tests rule
out unused seeds and unregistered sources. All target spans are disjoint. -/
structure Certified (g : Replay.Frame) (w : Word) (a b : Snapshot)
    (plans : Plans w) (edges : List (Edge w plans)) (minimum : Nat) : Prop where
  start : Segment g w initial a 256
  checked : Checked g w a b plans
  exact_hits : times plans = edges.map Edge.later
  disjoint : (edges.map Edge.later).Pairwise (fun x y => x+16 ≤ y)
  distinct : (seedTimes plans).Nodup
  used : (seedTimes plans).all (edges.map Edge.earlier).contains = true
  registered : (edges.map Edge.earlier).all (seedTimes plans).contains = true
  cutoff : (seedTimes plans).all (fun t => decide (minimum ≤ (edges.map Edge.earlier).count t)) = true

variable {ps : Plans w} {edges : List (Edge w ps)} {minimum : Nat}

theorem Certified.replay (h : Certified g w a b ps edges minimum) :
    Segment g w initial b (256 + ps.length * 256) :=
  h.start.append h.checked.segment

theorem Certified.frequent (h : Certified g w a b ps edges minimum)
    {t : Nat} (seed : t ∈ seedTimes ps) : minimum ≤ (edges.map Edge.earlier).count t :=
  of_decide_eq_true (List.all_eq_true.mp h.cutoff t seed)

def turnsLeft (w : Word) (s : State) : Bool :=
  (List.range 16).all fun k => decide (letter w (old w s k) = .left)

theorem source_turns (earlier : Event w blank i (.turnSeed proof)) (h : turnsLeft w x = true)
    (k : Nat) (hk : k < 16) : letter w (old w blank (i+k)) = .left := by
  have after : walk w blank (i+k) = walk w (walk w blank i) k := by
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (step w) ih
  have read : old w blank (i+k) = old w x k := by
    unfold old
    rw [after]
    exact (proof.base.observation earlier.turnSeed_match hk).2.2
  rw [read]
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))

end AtlasFrontier.Short.Through1124.Frequency
