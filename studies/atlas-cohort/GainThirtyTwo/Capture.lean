import GainThirtyTwo.Tiles

/-! A terminal checker for a block of moves. Intermediate updates retain
the usual sparse board. Only the pose and 37 phases leave the checker.
The supplied 85-move block tests the implementation independently of any
claim about its starting state being reached from blank. -/
namespace AtlasFrontier.GainThirtyTwo.Projection
open TurmiteInterop TurmiteInterop.SparseReplay GainTwentyFour GainTwentyFour.Columns
open GainSixteen (destination)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
attribute [local irreducible] walk

structure Reading where
  head : Probe.Pose
  code : Nat
  deriving DecidableEq

def view (s : State) : Reading := ⟨Probe.pose s,stamp s⟩

def Reading.accepts (r : Reading) := decide (r.head = top) && acceptsWord r.code

/-- Discard the endpoint tape instead of comparing it to a supplied tape. -/
def capture (f : Replay.Frame) (a : Snapshot) (n : Nat) : Option Reading :=
  (GuardedReplay.loop allow f w n (MovingReplay.Cursor.start a)).map (view ∘ decode f)

def threeTiles (a : Snapshot) (n : Nat) : Option Reading :=
  (GuardedReplay.loop allow destination w n (MovingReplay.Cursor.start a)).map fun b =>
    ⟨⟨b.cell,b.heading⟩,(extract b.board).word⟩

theorem equivalent (a : Snapshot) (n : Nat) : threeTiles a n = capture destination a n := by
  unfold threeTiles capture
  cases GuardedReplay.loop allow destination w n (MovingReplay.Cursor.start a) with
  | none => rfl
  | some b => simp only [Option.map_some,extract_word]; rfl

theorem sound {f : Replay.Frame} {a : Snapshot} {n : Nat} {r : Reading}
    (ok : capture f a n = some r) :
    Permitted (decode f a) n ∧ view (walk w (decode f a) n) = r := by
  unfold capture at ok
  cases h : GuardedReplay.loop allow f w n (MovingReplay.Cursor.start a) with
  | none => simp [h] at ok
  | some b =>
    have good : GuardedReplay.Guarded allow f w a b n := GuardedReplay.sound h
    refine ⟨good.inside,?_⟩
    rw [good.segment.destination]
    simpa only [h,Option.map_some,Option.some.injEq,Function.comp_apply] using ok

theorem allowed_iff {k t : Nat} (le : k ≤ t) (ok : Permitted blank k) :
    Permitted (GainSixteen.Ray.state k) (t-k) ↔ Permitted blank t := by
  have offset (i : Nat) : pos w (GainSixteen.Ray.state k) i = pos w blank (k+i) :=
    congrArg State.cell (GainSixteen.Ray.join k i).symm
  constructor
  · intro suffix i hi
    by_cases first : i < k
    · exact ok i first
    have later := suffix (i-k) (by omega)
    rw [offset,show k+(i-k)=i by omega] at later
    exact later
  intro all i hi
  rw [offset]
  exact all (k+i) (by omega)

theorem permitted_tail {k t n : Nat} {s : State}
    (length : k+n = t) (endAt : GainSixteen.Ray.state k = s) (ok : Permitted blank k) :
    Permitted s n ↔ Permitted blank t := by
  have h := allowed_iff (by omega : k ≤ t) ok
  rwa [endAt,show t-k=n by omega] at h

theorem valid_at {t : Nat} {s : State} (endAt : GainSixteen.Ray.state t = s) : Valid w s := by
  rw [← endAt]
  exact valid_walk (valid_blank w) t

theorem view_iff {t : Nat} {s u : State}
    (before : GainSixteen.Ray.state t = s) (after : GainSixteen.Ray.state t = u) :
    Probe.pose s = top ∧ Digits s ∧ Right s ↔ (view u).accepts = true := by
  have lt (z : Cell) : s.symbols z < 8 := Nat.lt_trans (valid_at before z) (by decide)
  rw [← after,before]
  simp only [Reading.accepts,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr Iff.rfl (accepted_iff lt).symm

def expected : Reading := ⟨top,observed⟩

theorem demo : capture GainOnly.pad.target GainOnly.late 85 = some expected :=
  by decide +kernel

theorem succeeds : expected.accepts = true := by decide +kernel

end AtlasFrontier.GainThirtyTwo.Projection
