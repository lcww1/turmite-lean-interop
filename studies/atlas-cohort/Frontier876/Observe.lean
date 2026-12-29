import TurmiteInterop.IntervalReplay

/-!
# What a seed and a translated hit say about the actual walk

An event can be obtained from any checked interval and its start on
the walk. Two events can come from different intervals, frames or walks.
Sharing a source means using the same indexed certificate. The offsets
are physical move counts, independent of the chosen partition.
-/
namespace AtlasFrontier.Short.Through876
open TurmiteInterop TurmiteInterop.IntervalReplay TurmiteInterop.SparseReplay
set_option autoImplicit false

variable {w : Word} {s r x y : State} {i j k m n : Nat} {v : Cell}
  {sites : List Cell} {entries : List TurnReplay.Entry}
  {g : Replay.Frame} {a b : Snapshot} {p : Part w} {parts : List (Part w)}

/-- A part begins at offset i in the supplied interval. -/
def Occurs (parts : List (Part w)) (i : Nat) (p : Part w) : Prop :=
  ∃ left right, parts = left ++ p :: right ∧ i = duration left

/-- The operation succeeds at this actual state of the infinite walk. -/
def Event (w : Word) (s : State) (i : Nat) (p : Part w) : Prop :=
  ∃ g a b, walk w s i = SparseReplay.decode g a ∧
    IntervalReplay.apply g w a p = some b

private theorem after (w : Word) (s : State) (i k : Nat) :
    walk w s (i+k) = walk w (walk w s i) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step w) ih

private theorem split_run (g : Replay.Frame) (w : Word) (a : Snapshot)
    (left right : List (Part w)) :
    IntervalReplay.run g w a (left ++ right) =
      (IntervalReplay.run g w a left).bind (fun mid => IntervalReplay.run g w mid right) := by
  induction left generalizing a with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append,IntervalReplay.run]
    cases IntervalReplay.apply g w a p with
    | none => rfl
    | some c => exact ih c

/-- Obtain a local event without supplying the states around it. -/
theorem event_of_check (ok : IntervalReplay.check g w a n b parts = true)
    (atPart : Occurs parts i p) : Event w (SparseReplay.decode g a) i p := by
  obtain ⟨left,right,rfl,rfl⟩ := atPart
  have done := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  rw [split_run] at done
  cases first : IntervalReplay.run g w a left with
  | none => simp [first] at done
  | some c =>
    have rest : IntervalReplay.run g w c (p :: right) = some b := by simpa [first] using done
    rw [IntervalReplay.run] at rest
    cases step : IntervalReplay.apply g w c p with
    | none => simp [step] at rest
    | some d => exact ⟨g,c,d,(IntervalReplay.run_sound first).destination,step⟩

/-- Lift a local event to its absolute time on an arbitrary walk. -/
theorem event_of_cut (start : walk w s m = SparseReplay.decode g a)
    (ok : IntervalReplay.check g w a n b parts = true)
    (atPart : Occurs parts i p) : Event w s (m+i) p := by
  obtain ⟨f,c,d,eq,h⟩ := event_of_check ok atPart
  exact ⟨f,c,d,by rw [after,start,eq],h⟩

private theorem exact_match {allowed : Bool}
    (ok : exactStep g a x y sites v allowed = some b) :
    LocalReplay.Match x (SparseReplay.decode g a) sites v := by
  have h := (exactStep_iff.mp ok).2
  simp only [LocalReplay.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    LocalReplay.fits] at h
  exact ⟨h.1.1.1,h.1.1.2,fun z mem => (h.1.2 z mem).2.1⟩

variable {src : LocalReplay.Certificate w x y n sites}
  {turn : TurnReplay.Certificate w x y n entries}

theorem Event.seed_match (e : Event w s i (.seed src)) :
    LocalReplay.Match x (walk w s i) sites (0,0) := by
  obtain ⟨_,_,_,eq,ok⟩ := e
  rw [eq]
  exact exact_match ok

theorem Event.turnSeed_match (e : Event w s i (.turnSeed turn)) :
    LocalReplay.Match x (walk w s i) (entries.map Prod.fst) (0,0) := by
  obtain ⟨_,_,_,eq,ok⟩ := e
  rw [eq]
  exact exact_match ok

theorem Event.exactHit_match (e : Event w s i (.exactHit v src)) :
    LocalReplay.Match x (walk w s i) sites v := by
  obtain ⟨_,_,_,eq,ok⟩ := e
  rw [eq]
  exact exact_match ok

theorem Event.turnHit_match (e : Event w s i (.turnHit v turn)) :
    TurnReplay.Match w x (walk w s i) entries v := by
  obtain ⟨_,_,_,eq,ok⟩ := e
  rw [eq]
  exact TurnReplay.match_of_check (turnHit_iff.mp ok).2

private theorem seed_pose (h : LocalReplay.Match x (walk w s i) sites (0,0))
    (src : LocalReplay.Certificate w x y n sites) (le : k ≤ n) :
    pos w s (i+k) = pos w x k ∧ dir w s (i+k) = dir w x k := by
  unfold pos dir
  rw [after,src.prefix h le]
  simp [LocalReplay.splice,shift]

/-- All positions and incoming headings agree up to translation, including
the final landing. The two intervals may start on distinct tapes. -/
theorem observed_exact (seed : Event w s i (.seed src))
    (hit : Event w r j (.exactHit v src)) (le : k ≤ n) :
    pos w r (j+k) = shift v (pos w s (i+k)) ∧ dir w r (j+k) = dir w s (i+k) := by
  obtain ⟨cell,heading⟩ := seed_pose seed.seed_match src le
  rw [cell,heading]
  unfold pos dir
  rw [after,src.prefix hit.exactHit_match le]
  exact ⟨rfl,rfl⟩

/-- Only departures are guaranteed to have matching reads. -/
theorem observed_read (seed : Event w s i (.seed src))
    (hit : Event w r j (.exactHit v src)) (lt : k < n) :
    old w r (j+k) = old w s (i+k) := by
  unfold old
  rw [after,after w s]
  exact (src.observation hit.exactHit_match lt).2.2.trans
    (src.observation seed.seed_match lt).2.2.symm

/-- A turn-only hit gives the same pose conclusion, even if phases differ. -/
theorem observed_turn (seed : Event w s i (.turnSeed turn))
    (hit : Event w r j (.turnHit v turn)) (le : k ≤ n) :
    pos w r (j+k) = shift v (pos w s (i+k)) ∧ dir w r (j+k) = dir w s (i+k) := by
  obtain ⟨cell,heading⟩ := seed_pose seed.turnSeed_match turn.base le
  rw [cell,heading]
  have h := turn.prefix hit.turnHit_match le
  unfold pos dir
  rw [after]
  exact ⟨h.cell,h.heading⟩

theorem observed_instruction (seed : Event w s i (.turnSeed turn))
    (hit : Event w r j (.turnHit v turn)) (lt : k < n) :
    letter w (old w r (j+k)) = letter w (old w s (i+k)) := by
  have next := (observed_turn seed hit (k := k+1) lt).2
  rw [Nat.add_succ,Nat.add_succ,next_dir,next_dir w s,
    (observed_turn seed hit (Nat.le_of_lt lt)).2] at next
  exact Itinerary.turn_inj next

end AtlasFrontier.Short.Through876
