import GainSeventyTwo.Flux
import TurmiteInterop.SparseReplay

/-! Finite comparisons at two known positions of a walk. The predicate
can inspect the two complete states. The sparse steps are checked from
the supplied snapshots, then transported to the original walk. -/
namespace AtlasFrontier.GainFinish
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
attribute [local irreducible] walk

section
variable {f g : Replay.Frame} {a b : Snapshot} {u : Word} {m n k : Nat}

def compareAt (u : Word) (f : Replay.Frame) (a : Snapshot) (g : Replay.Frame) (b : Snapshot)
    (k : Nat) (check : Nat → State → State → Bool) : Bool :=
  (List.range k).all fun i =>
    match run f u i a, run g u i b with
    | some x, some y => check i (decode f x) (decode g y)
    | _, _ => false

theorem compare_sound (first : Segment f u initial a m) (second : Segment g u initial b n)
    {check : Nat → State → State → Bool} (ok : compareAt u f a g b k check = true)
    {i : Nat} (lt : i < k) :
    check i (walk u blank (m+i)) (walk u blank (n+i)) = true := by
  have pass := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  cases h : run f u i a with
  | none => simp [h] at pass
  | some x =>
    cases e : run g u i b with
    | none => simp [h,e] at pass
    | some y =>
      rw [first.resume,second.resume,(run_sound h).destination,(run_sound e).destination]
      simpa only [h,e] using pass

end

/-- A valid cyclic word walk can be rewound without recording its path.
Step back along the incoming heading and undo one increment before
using the recovered phase to undo the turn. -/
def previous (u : Word) (s : State) : State :=
  let z := neighbour s.cell (GainSeventyTwo.Flux.opposite s.heading)
  let c := s.symbols z
  let old := if c = 0 then u.turns.length - 1 else c - 1
  let h := match letter u old with
    | .left => Parity.turnRight s.heading
    | .right => Parity.turnLeft s.heading
  ⟨z,h,fun p => if p = z then old else s.symbols p⟩

private theorem prior_phase {a l : Nat} (valid : a < l) :
    (if (a+1)%l = 0 then l-1 else (a+1)%l-1) = a := by
  by_cases eq : a+1 = l
  · rw [eq,Nat.mod_self,ite_eq_left rfl]
    omega
  rw [Nat.mod_eq_of_lt (by omega : a+1 < l),ite_eq_right (by omega)]
  omega

theorem previous_step {u : Word} {s : State} (valid : Valid u s) :
    previous u (step u s) = s := by
  have back (z : Cell) (d : Side) : neighbour (neighbour z d) (GainSeventyTwo.Flux.opposite d) = z := by
    cases d <;> simp [neighbour,GainSeventyTwo.Flux.opposite]
  have turn (r : Rotor) (d : Side) :
      (match r with
       | .left => Parity.turnRight (Parity.turn r d)
       | .right => Parity.turnLeft (Parity.turn r d)) = d := by
    cases r <;> cases d <;> rfl
  have phase : s.read < u.turns.length := valid _
  simp only [previous,step,back,ite_true,prior_phase phase]
  change (⟨s.cell,_,_⟩ : State) = _
  have pose := turn (letter u s.read) s.heading
  unfold letter at pose ⊢
  rw [pose]
  have tape : (fun z => if z = s.cell then s.read else
      if z = s.cell then (s.read+1)%u.turns.length else s.symbols z) = s.symbols := by
    funext z
    by_cases h : z = s.cell <;> simp [h,State.read]
  rw [tape]

private theorem decrement {a l : Nat} (valid : a < l) :
    (if a = 0 then l-1 else a-1) < l ∧
      ((if a = 0 then l-1 else a-1)+1)%l = a := by
  split
  · rw [show l-1+1=l by omega,Nat.mod_self]
    omega
  rw [show a-1+1=a by omega,Nat.mod_eq_of_lt valid]
  omega

theorem previous_valid {u : Word} {s : State} (valid : Valid u s) :
    Valid u (previous u s) := by
  intro z
  simp only [previous]
  split
  · exact (decrement (valid _)).1
  exact valid z

theorem step_previous {u : Word} {s : State} (valid : Valid u s) :
    step u (previous u s) = s := by
  let z := neighbour s.cell (GainSeventyTwo.Flux.opposite s.heading)
  have back : neighbour z s.heading = s.cell := by
    unfold z
    cases s.heading <;> simp [neighbour,GainSeventyTwo.Flux.opposite]
  have turn : Parity.turn (letter u (previous u s).read) (previous u s).heading = s.heading := by
    simp only [previous,State.read,ite_true,letter]
    have invert (a : Rotor) (h : Side) :
        Parity.turn a (match a with
          | .left => Parity.turnRight h
          | .right => Parity.turnLeft h) = h := by
      cases a <;> cases h <;> rfl
    exact invert _ _
  have tape : (fun p => if p = z then ((previous u s).read+1)%u.turns.length else
      (previous u s).symbols p) = s.symbols := by
    funext p
    by_cases same : p = z
    · subst p
      simp only [previous,State.read,z,ite_true]
      exact (decrement (valid _)).2
    simpa only [ite_eq_right same] using
      (show (previous u s).symbols p = s.symbols p by
        change (if p = z then _ else s.symbols p) = _
        exact ite_eq_right same)
  unfold letter at turn
  unfold step
  dsimp only
  rw [turn,show (previous u s).cell = z from rfl,back,tape]

def rewind (u : Word) : Nat → State → State
  | 0, s => s
  | k+1, s => rewind u k (previous u s)

theorem rewind_walk {u : Word} {s : State} (valid : Valid u s) (t k : Nat) :
    rewind u k (walk u s (t+k)) = walk u s t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,TurmiteInterop.walk.eq_def,rewind,previous_step (valid_walk valid _)]
    exact ih

theorem walk_rewind {u : Word} {s : State} (valid : Valid u s) (n : Nat) :
    walk u (rewind u n s) n = s := by
  induction n generalizing s with
  | zero => rw [walk.eq_def]; rfl
  | succ n ih =>
    rw [walk.eq_def,rewind]
    exact (congrArg (step u) (ih (previous_valid valid))).trans (step_previous valid)

/-- For valid states a forward claim is equivalent to an exact reverse replay. -/
theorem rewind_iff {u : Word} {s t : State} (before : Valid u s) (after : Valid u t) (n : Nat) :
    walk u s n = t ↔ rewind u n t = s := by
  constructor
  · rintro rfl
    have h := rewind_walk before 0 n
    rw [Nat.zero_add,show walk u s 0 = s by rw [walk.eq_def]] at h
    exact h
  intro h
  rw [← h]
  exact walk_rewind after n

/-- Start a comparison before the two stored snapshots. Only the earlier
indices need the inverse transition. -/
def around (u : Word) (f : Replay.Frame) (a : Snapshot) (g : Replay.Frame) (b : Snapshot)
    (past count : Nat) (check : Nat → State → State → Bool) : Bool :=
  ((List.range (min past count)).all fun i =>
    check i (rewind u (past-i) (decode f a)) (rewind u (past-i) (decode g b))) &&
    compareAt u f a g b (count-past) (fun i => check (past+i))

theorem around_sound {f g : Replay.Frame} {a b : Snapshot} {u : Word} {m n past count : Nat}
    (first : Segment f u initial a (m+past)) (second : Segment g u initial b (n+past))
    {check : Nat → State → State → Bool} (ok : around u f a g b past count check = true)
    {i : Nat} (lt : i < count) :
    check i (walk u blank (m+i)) (walk u blank (n+i)) = true := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  by_cases before : i < past
  · have h := List.all_eq_true.mp left i (List.mem_range.mpr (by omega : i < min past count))
    rw [← first.from_blank.1,← second.from_blank.1,show m+past = m+i+(past-i) by omega,
      show n+past = n+i+(past-i) by omega,rewind_walk (valid_blank u),
      rewind_walk (valid_blank u)] at h
    exact h
  have h := compare_sound first second right (i := i-past) (by omega)
  rwa [Nat.add_assoc,Nat.add_assoc,Nat.add_sub_of_le (by omega : past ≤ i)] at h

end AtlasFrontier.GainFinish
