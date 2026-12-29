import Frontier876.Reads
import Frontier876.Trail

/-! Link the operations of a checked interval to the original blank walk.
The two starts may be inside the same interval. No interior full board
is required as input for the observation or the read count. -/
namespace AtlasFrontier.Short.Through876
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.IntervalReplay
set_option autoImplicit false

structure Translation (w : Word) where
  earlier : Nat
  later : Nat
  delta : Cell
  sites : Nat
  different : Nat
  nonzero : delta ≠ (0,0)
  times : 256 ≤ earlier ∧ earlier+16 ≤ later ∧ later+16 ≤ 8192
  poses : ∀ k, k ≤ 16 →
    pos w blank (later+k) = shift delta (pos w blank (earlier+k)) ∧
    dir w blank (later+k) = dir w blank (earlier+k)
  letters : ∀ k, k < 16 →
    letter w (old w blank (later+k)) = letter w (old w blank (earlier+k))
  count : Reads.unequal w (walk w blank earlier) (walk w blank later) 16 = different

variable {w : Word} {a b : Snapshot} {x y : State} {xs : List TurnReplay.Entry}
  {plan : List (Part w)} {ds : List Nat} {m i : Nat}
  {proof : TurnReplay.Certificate w x y 16 xs}

theorem seed_event (pre : Segment wide w initial a m)
    (ok : IntervalReplay.check wide w a 256 b plan = true)
    (j k : Nat) (whereAt : plan = plan.take j ++ .turnSeed proof :: plan.drop (j+1))
    (time : duration (plan.take j) = k) :
    Event w blank (m+k) (.turnSeed proof) :=
  event_of_cut pre.from_blank.1 ok ⟨_,_,whereAt,time.symm⟩

def link (earlier : Event w blank i (.turnSeed proof))
    (pre : Segment wide w initial a m)
    (ok : Reads.check wide w a 256 b plan ds = true)
    (v : Cell) (j later d : Nat)
    (whereAt : plan = plan.take j ++ .turnHit v proof :: plan.drop (j+1))
    (time : m + duration (plan.take j) = later)
    (picked : ds[Reads.turnHits (plan.take j)]? = some d)
    (moved : v ≠ (0,0)) (ordered : 256 ≤ i ∧ i+16 ≤ later ∧ later+16 ≤ 8192) :
    Translation w := by
  have h : Event w blank (m+duration (plan.take j)) (.turnHit v proof) :=
    event_of_cut pre.from_blank.1 (Reads.checked ok) ⟨_,_,whereAt,rfl⟩
  have count := Reads.paired (left := plan.take j) (right := plan.drop (j+1))
    (v := v) pre.from_blank.1 ok whereAt earlier picked
  rw [time] at h count
  exact ⟨i,later,v,xs.length,d,moved,ordered,fun _ => observed_turn earlier h,
    fun _ => observed_instruction earlier h,count⟩

structure Log where
  track : Track
  blocks : List (Translation (ant track.row.band))
  number : blocks.length = track.hits
  ordered : (blocks.map Translation.later).Pairwise (fun a b => a+16 ≤ b)

end AtlasFrontier.Short.Through876
