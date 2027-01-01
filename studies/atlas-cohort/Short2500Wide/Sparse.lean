import TurmiteInterop.MovingReplay
import Short350.Pieces

/-! Boundary and inventory checks on the same sparse snapshots as the replay.
The inventory only needs a panel containing all potential on-sweep differences.
Partition it into strips for independently reducible comparisons of the two boards. -/
namespace AtlasFrontier.Short2500Wide.Sparse
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier TurmiteInterop.SparseReplay
open LastFailure Rectangle Short62
set_option autoImplicit false
attribute [local irreducible] orbit

variable {b : Zone} {f : TurmiteInterop.Replay.Frame} {a c : Snapshot} {i p n : Nat}

theorem state_at (seg : Segment f (ant b) initial a i) :
    (orbit b.word i).cell = a.cell ∧ PowerTransfer.side (orbit b.word i).heading = a.heading ∧
    (orbit b.word i).symbols = read f a.board := by
  have endpt := seg.from_blank.1
  change TurmiteInterop.walk (PowerTransfer.word b.word) (PowerTransfer.state blank) i = _ at endpt
  rw [PowerTransfer.walk_eq,Memory.walk_blank] at endpt
  exact ⟨congrArg TurmiteInterop.State.cell endpt,congrArg TurmiteInterop.State.heading endpt,
    congrArg TurmiteInterop.State.symbols endpt⟩

private theorem inj {x y : Side} (e : PowerTransfer.side x = PowerTransfer.side y) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem moved (u : Segment f (ant b) initial a i) (v : Segment f (ant b) initial c (i+p))
    (test : c.cell = shift b.drift 1 a.cell ∧ c.heading = a.heading) :
    Aligned b p i ∧ SameHead b p i := by
  obtain ⟨x,g,_⟩ := state_at u
  obtain ⟨y,k,_⟩ := state_at v
  exact ⟨by unfold Aligned; rw [x,y]; exact test.1,inj (by rw [g,k]; exact test.2)⟩

/-- Reduce the finite interior of the pose check in lockstep. -/
def pairs (b : Zone) (f : TurmiteInterop.Replay.Frame) : Nat → Snapshot → Snapshot → Bool
  | 0, _, _ => true
  | k+1, x, y =>
    decide (y.cell = shift b.drift 1 x.cell ∧ y.heading = x.heading) &&
    match advance f (ant b) x, advance f (ant b) y with
    | some u, some v => pairs b f k u v
    | _, _ => false

theorem paired (early : Segment f (ant b) initial a i)
    (late : Segment f (ant b) initial c (i+p)) (ok : pairs b f n a c = true) :
    ∀ t, i ≤ t → t < i+n → Aligned b p t ∧ SameHead b p t := by
  induction n generalizing i a c with
  | zero => intro t; omega
  | succ n ih =>
    rw [pairs,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro t lo hi
    rcases Nat.eq_or_lt_of_le lo with rfl|lt
    · exact moved early late ok.1
    cases ha : advance f (ant b) a with
    | none => simp [ha] at ok
    | some x =>
      cases hc : advance f (ant b) c with
      | none => simp [ha,hc] at ok
      | some y =>
        have u := early.append (run_sound (by simp [run,ha] : run f (ant b) 1 a = some x))
        have v := late.append (run_sound (by simp [run,hc] : run f (ant b) 1 c = some y))
        rw [Nat.add_right_comm i p 1] at v
        exact ih u v (by simpa [ha,hc] using ok.2) t lt (by omega)

theorem misaligned (u : Segment f (ant b) initial a i) (v : Segment f (ant b) initial c (i+p))
    (test : c.cell ≠ shift b.drift 1 a.cell) : ¬ Aligned b p i := by
  unfold Aligned
  rw [(state_at u).1,(state_at v).1]
  exact test

theorem first (u : Segment f (ant b) initial a i) (v : Segment f (ant b) initial c (i+p))
    (test : c.cell = shift b.drift 1 a.cell ∧ c.heading ≠ a.heading) :
    Aligned b p i ∧ ¬ SameHead b p i := by
  refine ⟨?_,fun e => test.2 ?_⟩
  · unfold Aligned
    rw [(state_at u).1,(state_at v).1]
    exact test.1
  unfold SameHead at e
  rw [← (state_at v).2.1,← (state_at u).2.1,e]

theorem different (u : Segment f (ant b) initial a i) (v : Segment f (ant b) initial c (i+p))
    (test : (decode f c).read ≠ (decode f a).read) : ¬ Seen b p i := by
  intro h
  obtain ⟨x,_,z⟩ := state_at u
  obtain ⟨y,_,r⟩ := state_at v
  apply test
  have e : (orbit b.word (i+p)).read = (orbit b.word i).read := congrArg Reading.symbol h
  unfold State.read at e
  rw [x,y,z,r] at e
  exact e

def record {q : Claim} {P : Panel} (e : Proved q ∧ Hull q.word q.obs q.lag P)
    (h : Side) (prev : Segment f (ant q.band) initial a (q.obs-1))
    (start : Segment f (ant q.band) initial c q.obs) (head : PowerTransfer.side h = c.heading) :
    Record :=
  ⟨q,a.cell,h,P,e.1,(state_at prev).1,inj ((state_at start).2.1.trans head.symm),e.2⟩

variable {d : Cell} {B P : Panel} {D E : List Cell} {j k : Nat}

/-- Compare each pair of cells in a strip, in column-major order. -/
def strip (f : TurmiteInterop.Replay.Frame) (a c : Snapshot) (d : Cell) (P : Panel)
    (i n : Nat) :=
  (List.range n).flatMap fun x : Nat =>
    ((List.range P.height).map fun y : Nat => (P.west+↑(i+x),P.south+↑y)).filter fun z =>
      decide (read f c.board (shift d 1 z) ≠ read f a.board z)

theorem stack (top : strip f a c d P i j = D) (bot : strip f a c d P (i+j) k = E) :
    strip f a c d P i (j+k) = D ++ E := by
  rw [← top,← bot]
  simp [strip,List.range_add,List.flatMap_map,Nat.add_assoc]

theorem inventory (early : Segment f (ant b) initial a i)
    (late : Segment f (ant b) initial c (i+p))
    (eq : strip f a c b.drift P 0 P.width = D)
    (covers : ∀ z, Sweep B b.drift z →
      f.Inside z ∨ f.Inside (shift b.drift 1 z) → P.Inside z) :
    Inventory b.word i p b.drift B D := by
  intro z hz
  rw [(state_at early).2.2,(state_at late).2.2,← eq]
  simp only [strip,List.mem_flatMap,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  refine ⟨fun ⟨_,_,_,bad⟩ => bad,fun bad => ?_⟩
  have reach : f.Inside z ∨ f.Inside (shift b.drift 1 z) := by
    by_cases here : f.Inside z
    · exact Or.inl here
    right
    apply Classical.byContradiction
    intro off
    exact bad ((ite_eq_right off).trans (ite_eq_right here).symm)
  have hit := covers z hz reach
  simp only [Panel.Inside] at hit
  refine ⟨(z.1-P.west).toNat,by omega,⟨(z.2-P.south).toNat,by omega,?_⟩,bad⟩
  apply Prod.ext <;> simp only <;> omega

end AtlasFrontier.Short2500Wide.Sparse
