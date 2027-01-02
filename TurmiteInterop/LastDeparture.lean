module

public import TurmiteInterop.Onset
public import TurmiteInterop.GuardedTransfer

/-! Merlin's last-departure criterion. Reverse steps act on the complete valid
tape. No restriction is placed on the size of its finite support. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Onset
open Itinerary GuardedReplay

variable {w : Word} {s : State} {p t k : Nat} {v : Cell}

def Last (w : Word) (s : State) (t : Nat) : Prop :=
  ∀ i, t < i → pos w s i ≠ pos w s t

def opposite : Side → Side
  | .north => .south
  | .east => .west
  | .south => .north
  | .west => .east

def undoTurn : Rotor → Side → Side
  | .right => Parity.turnLeft
  | .left => Parity.turnRight

private theorem unturn (r : Rotor) (h : Side) : undoTurn r (Parity.turn r h) = h := by
  cases r <;> cases h <;> rfl

private theorem redo (r : Rotor) (h : Side) : Parity.turn r (undoTurn r h) = h := by
  cases r <;> cases h <;> rfl

def previous (n x : Nat) := if x = 0 then n-1 else x-1

private theorem previous_inc {n x : Nat} (lt : x < n) :
    previous n ((x+1)%n) = x := by
  by_cases h : x+1 = n
  · rw [h,Nat.mod_self]; simp [previous]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [previous]

private theorem inc_previous {n x : Nat} (lt : x < n) :
    (previous n x + 1)%n = x := by
  unfold previous
  split
  · rw [show n-1+1=n by omega,Nat.mod_self]; omega
  · rw [show x-1+1=x by omega,Nat.mod_eq_of_lt lt]

/-- The incoming direction and next position force the preceding cell.
The read phase there also differs, even for noninjective turn tables. -/
theorem entry_boundary (entry : ObservationStart w s p v (t+1)) :
    pos w s (t+p) = shift v (pos w s t) ∧ old w s (t+p) ≠ old w s t := by
  obtain ⟨z,h,_⟩ := entry.1 (t+1) (by omega)
  have back := preceding z h
  refine ⟨back,fun eq => ?_⟩
  rw [show t+1+p = t+p+1 by omega, next_dir, next_dir w s t, eq] at h
  have same := congrArg (undoTurn (letter w (old w s t))) h
  rw [unturn,unturn] at same
  have := entry.2 t (by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · exact ⟨back,same,eq⟩
    · exact entry.1 i lt)
  omega

/-- A paired return would read the unhealed mismatch. -/
theorem last_of_entry (ok : Valid w s) (entry : ObservationStart w s p v (t+1)) :
    Last w s t := by
  obtain ⟨back,ne⟩ := entry_boundary entry
  let z := pos w s t
  have mismatch (i : Nat) (hi : t+1 ≤ i) :
      ink w s (i+p) (shift v z) ≠ ink w s i z := by
    induction hi with
    | refl =>
      rw [show t+1+p = t+p+1 by omega,next_ink,next_ink w s t,back]
      simp only [z,ite_true]
      intro e
      have eq := congrArg (previous w.turns.length) e
      rw [previous_inc (read_valid ok _),previous_inc (read_valid ok _)] at eq
      exact ne eq
    | @step i hi ih =>
      obtain ⟨a,_,b⟩ := entry.1 i hi
      rw [show i+1+p = i+p+1 by omega,next_ink,next_ink w s i,a]
      have miss : z ≠ pos w s i := by
        intro e
        apply ih
        change ink w s (i+p) (pos w s (i+p)) = ink w s i (pos w s i) at b
        rwa [a,← e] at b
      rw [ite_eq_right miss, ite_eq_right (fun eq => miss (shift_injective v eq))]
      exact ih
  intro i hi hit
  obtain ⟨a,_,b⟩ := entry.1 i hi
  apply mismatch i hi
  change ink w s (i+p) (pos w s (i+p)) = ink w s i (pos w s i) at b
  rwa [a,hit] at b

private theorem back_cell (z : Cell) (h : Side) :
    neighbour (neighbour z h) (opposite h) = z := by
  cases h <;> simp [neighbour,opposite]

private theorem forward_cell (z : Cell) (h : Side) :
    neighbour (neighbour z (opposite h)) h = z := by
  cases h <;> simp [neighbour,opposite]

/-- Install a chosen read phase and reconstruct the required incoming heading. -/
def prepare (w : Word) (s : State) (z : Cell) (out : Side) (a : Nat) : State :=
  ⟨z, undoTurn (letter w a) out, fun c => if c = z then a else s.symbols c⟩

private theorem prepare_read (w : Word) (s : State) (z : Cell) (out : Side) (a : Nat) :
    (prepare w s z out a).read = a := by simp [State.read,prepare]

private theorem prepare_step (w : Word) (s : State) (z : Cell) (out : Side) (a : Nat) :
    step w (prepare w s z out a) =
    ⟨neighbour z out,out,fun c => if c = z then (a+1)%w.turns.length else s.symbols c⟩ := by
  simp only [step,prepare_read]
  have h := redo (letter w a) out
  unfold letter at h
  simp only [prepare,letter,h]
  congr 1
  funext c
  by_cases e : c = z <;> simp [e]

private theorem prepare_valid (ok : Valid w s) (z : Cell) (out : Side)
    {a : Nat} (lt : a < w.turns.length) : Valid w (prepare w s z out a) := by
  intro c
  simp only [prepare]
  split
  · exact lt
  · exact ok c

private theorem prepare_painted (paint : Painted s) (w : Word) (z : Cell) (out : Side)
    (a : Nat) : Painted (prepare w s z out a) := by
  obtain ⟨cs,h⟩ := paint
  refine ⟨z::cs,fun c hc => ?_⟩
  simp only [List.mem_cons,not_or] at hc
  simp [prepare,hc.1,h c hc.2]

def reverseStep (w : Word) (s : State) : State :=
  let z := neighbour s.cell (opposite s.heading)
  prepare w s z s.heading (previous w.turns.length (s.symbols z))

theorem step_reverse (ok : Valid w s) : step w (reverseStep w s) = s := by
  unfold reverseStep
  dsimp only
  rw [prepare_step,forward_cell,inc_previous (ok _)]
  congr 1
  funext c
  split <;> simp_all

theorem reverse_step (ok : Valid w s) : reverseStep w (step w s) = s := by
  let h := Parity.turn (letter w s.read) s.heading
  change prepare w (step w s) (neighbour (neighbour s.cell h) (opposite h)) h
    (previous w.turns.length ((step w s).symbols
      (neighbour (neighbour s.cell h) (opposite h)))) = s
  rw [back_cell]
  have eq : (step w s).symbols s.cell = (s.read+1)%w.turns.length := by simp [step]
  rw [eq,previous_inc (show s.read < w.turns.length from ok s.cell)]
  simp only [prepare,h,unturn]
  congr 1
  funext c
  by_cases e : c = s.cell <;> simp [e,State.read,step]

def rewind (w : Word) (s : State) : Nat → State
  | 0 => s
  | i+1 => reverseStep w (rewind w s i)

theorem join (w : Word) (s : State) (m n : Nat) :
    walk w (walk w s m) n = walk w s (m+n) := by
  induction n with
  | zero => rfl
  | succ i ih => exact congrArg (step w) ih

theorem rewind_spec (ok : Valid w s) (paint : Painted s) (k : Nat) :
    Valid w (rewind w s k) ∧ Painted (rewind w s k) ∧ walk w (rewind w s k) k = s := by
  induction k with
  | zero => exact ⟨ok,paint,rfl⟩
  | succ k ih =>
    obtain ⟨valid,finite,back⟩ := ih
    rw [rewind]
    refine ⟨prepare_valid valid _ _ ?_,prepare_painted finite _ _ _ _,?_⟩
    · have h := valid (neighbour (rewind w s k).cell (opposite (rewind w s k).heading))
      unfold previous
      split <;> omega
    · rw [Nat.add_comm k,← join]
      change walk w (step w (reverseStep w (rewind w s k))) k = s
      rwa [step_reverse valid]

/-- Cut the given trajectory at the chosen departure before calling construct. -/
def construct (w : Word) (s : State) (a k : Nat) :=
  rewind w (prepare w s s.cell (step w s).heading a) k

def Matches (w : Word) (s r : State) (k : Nat) : Prop :=
  ∀ i, 0 < i → pos w r (k+i) = pos w s i ∧ dir w r (k+i) = dir w s i ∧
    old w r (k+i) = old w s i

private theorem unaffected (last : Last w s 0) (a : Nat) :
    Matches w s (prepare w s s.cell (step w s).heading a) 0 := by
  let r := prepare w s s.cell (step w s).heading a
  have same : Agree (fun c => c ≠ s.cell) (step w s) (step w r) := by
    unfold r
    rw [prepare_step]
    exact ⟨rfl,rfl,fun c hc => by simp [step,hc]⟩
  intro i hi
  rw [Nat.zero_add]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
  have g : Agree (fun c => c ≠ s.cell) (walk w s (1+n)) (walk w r (1+n)) := by
    rw [← join,← join w r]
    apply same.walk
    intro j _
    exact (show pos w (walk w s 1) j ≠ s.cell by
      rw [pos,join]; exact last _ (by omega))
  refine ⟨g.cell.symm,g.heading.symm,?_⟩
  change (walk w r (1+n)).symbols (walk w r (1+n)).cell = _
  rw [← g.cell]
  exact (g.field _ (last _ (by omega))).symm

/-- Exact observation entry and agreement with the designated continuation.
An alternative phase is an explicit hypothesis (impossible for a one-letter word). -/
theorem construct_entry (ok : Valid w s) (paint : Painted s) (hp : 0 < p)
    (rep : Repeats w s 0 p v) (last : Last w s 0) {a : Nat}
    (lt : a < w.turns.length) (ne : a ≠ s.read) (k : Nat) :
    let r := construct w s a k
    Valid w r ∧ Painted r ∧ Matches w s r k ∧
      walk w r k = prepare w s s.cell (step w s).heading a ∧
      ObservationStart w r p v (k+1) := by
  let r := construct w s a k
  have spec := rewind_spec (prepare_valid ok s.cell (step w s).heading lt)
    (prepare_painted paint _ _ _ _) k
  have atK : walk w r k = _ := spec.2.2
  have follow : Matches w s r k := by
    intro i hi
    simp only [pos,dir,old,← join w r k,atK]
    simpa only [Nat.zero_add] using unaffected last a i hi
  refine ⟨spec.1,spec.2.1,follow,atK,?_,?_⟩
  · change Repeats w r (k+1) p v
    intro t ht
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ t by omega)
    have hi : 0 < i := by omega
    obtain ⟨x,y,z⟩ := follow i hi
    obtain ⟨b,c,d⟩ := follow (i+p) (by omega)
    rw [Nat.add_assoc,b,c,d,x,y,z]
    exact rep i (by omega)
  · change ∀ B, Repeats w r B p v → k+1 ≤ B
    intro B h
    apply Nat.lt_of_not_ge
    intro early
    have eq := (h k early).2.2
    rw [(follow p hp).2.2] at eq
    change old w s p = (walk w r k).read at eq
    rw [atK,prepare_read] at eq
    have e := (rep 0 (Nat.le_refl _)).2.2
    rw [Nat.zero_add] at e
    exact ne (eq.symm.trans e)

/-- An opposite turn forces an opposite incoming direction. An equal turn
leaves the pose intact. The two alternatives need not coincide with phase equality. -/
theorem entry_heading (hp : 0 < p) (rep : Repeats w s 0 p v) {a : Nat} {r : State}
    (follow : Matches w s r k) (atK : walk w r k = prepare w s s.cell (step w s).heading a) :
    dir w r k = if letter w a = letter w s.read then dir w r (k+p)
      else opposite (dir w r (k+p)) := by
  have e := (rep 0 (Nat.le_refl _)).2.1
  rw [Nat.zero_add] at e
  rw [(follow p hp).2.1,e,dir,atK]
  change undoTurn (letter w a) (Parity.turn (letter w s.read) s.heading) =
    if letter w a = letter w s.read then s.heading else opposite s.heading
  cases letter w a <;> cases letter w s.read <;> cases s.heading <;> rfl

theorem position_of_entry (entry : ObservationStart w s p v (k+1))
    (diff : dir w s k ≠ dir w s (k+p)) :
    PositionStart w s p v k ∧ PoseStart w s p v (k+1) := by
  have tail : Poses w s (k+1) p v := fun i hi => ⟨(entry.1 i hi).1,(entry.1 i hi).2.1⟩
  exact ⟨⟨extend_position tail, fun B tr => Nat.le_of_not_gt fun early =>
    diff (moved_heading tr early).symm⟩, tail, fun B h =>
    Nat.lt_of_not_ge fun early => diff (h k early).2.symm⟩

theorem construct_opposite (ok : Valid w s) (paint : Painted s) (hp : 0 < p)
    (rep : Repeats w s 0 p v) (last : Last w s 0) {a : Nat}
    (lt : a < w.turns.length) (diff : letter w a ≠ letter w s.read) (k : Nat) :
    let r := construct w s a k
    PositionStart w r p v k ∧ PoseStart w r p v (k+1) ∧ ObservationStart w r p v (k+1) := by
  obtain ⟨_,_,follow,atK,entry⟩ := construct_entry ok paint hp rep last lt
    (fun e => diff (congrArg (letter w) e)) k
  have eq := entry_heading hp rep follow atK
  rw [ite_eq_right diff] at eq
  have never (h : Side) : opposite h ≠ h := by cases h <;> decide
  obtain ⟨a,b⟩ := position_of_entry entry (eq ▸ never _)
  exact ⟨a,b,entry⟩

theorem construct_binary (ok : Valid binary s) (paint : Painted s) (hp : 0 < p)
    (rep : Repeats binary s 0 p v) (last : Last binary s 0) (k : Nat) :
    let r := construct binary s (1-s.read) k
    PositionStart binary r p v k ∧ PoseStart binary r p v (k+1) ∧
      ObservationStart binary r p v (k+1) := by
  have h : s.read < 2 := ok s.cell
  have lt : 1-s.read < binary.turns.length := show 1-s.read < 2 by omega
  exact construct_opposite ok paint hp rep last lt
    (fun e => by have := separates_binary _ _ lt h e; omega) k

theorem construct_same_turn (ok : Valid w s) (paint : Painted s) (hp : 0 < p)
    (rep : Repeats w s 0 p v) (last : Last w s 0) {a : Nat}
    (lt : a < w.turns.length) (ne : a ≠ s.read) (same : letter w a = letter w s.read)
    (k : Nat) : Poses w (construct w s a k) k p v := by
  obtain ⟨_,_,follow,atK,entry⟩ := construct_entry ok paint hp rep last lt ne k
  have eq := entry_heading hp rep follow atK
  rw [ite_eq_left same] at eq
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl|lt
  · exact ⟨(entry_boundary entry).1,eq.symm⟩
  · exact ⟨(entry.1 i lt).1,(entry.1 i lt).2.1⟩

/-- A cut inside a realised tail inherits the repetition and the last-site test. -/
theorem cut {N : Nat} (rep : Repeats w s N p v) (ht : N ≤ t) :
    Repeats w (walk w s t) 0 p v ∧ (Last w (walk w s t) 0 ↔ Last w s t) := by
  constructor
  · intro i _
    simp only [pos,dir,old,join,← Nat.add_assoc]
    exact rep (t+i) (by omega)
  · simp only [Last,pos,join,Nat.add_zero]
    constructor
    · intro h i hi
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hi)
      exact h j (by omega)
    · exact fun h i hi => h _ (by omega)

/-- Classification for a fixed continuation, in its original spatial frame.
Only the observations strictly after the altered departure are prescribed. -/
theorem realizable_iff (ok : Valid w s) (paint : Painted s) (hp : 0 < p)
    (rep : Repeats w s 0 p v) (k : Nat) :
    (∃ r, Valid w r ∧ Painted r ∧ Matches w s r k ∧ ObservationStart w r p v (k+1)) ↔
    Last w s 0 ∧ ∃ a, a < w.turns.length ∧ a ≠ s.read := by
  constructor
  · rintro ⟨r,valid,_,follow,entry⟩
    obtain ⟨z,ne⟩ := entry_boundary entry
    obtain ⟨atP,_,readP⟩ := rep 0 (Nat.le_refl _)
    rw [Nat.zero_add] at atP readP
    rw [(follow p hp).1,atP] at z
    rw [(follow p hp).2.2,readP] at ne
    refine ⟨?_,old w r k,read_valid valid k,Ne.symm ne⟩
    intro i hi hit
    apply last_of_entry valid entry (k+i) (by omega)
    exact ((follow i hi).1.trans hit).trans (shift_injective v z)
  · rintro ⟨last,a,lt,ne⟩
    obtain ⟨valid,finite,follow,_,entry⟩ := construct_entry ok paint hp rep last lt ne k
    exact ⟨_,valid,finite,follow,entry⟩

/-- For binary RL every positive exact observation onset has an opposite
incoming pair immediately before it, including at the initial clock. -/
theorem binary_boundary (ok : Valid binary s) (entry : ObservationStart binary s p v (t+1)) :
    dir binary s (t+p) = opposite (dir binary s t) := by
  have ne := (entry_boundary entry).2
  have diff : letter binary (old binary s (t+p)) ≠ letter binary (old binary s t) :=
    fun eq => ne (separates_binary _ _ (read_valid ok _) (read_valid ok _) eq)
  have h := (entry.1 (t+1) (by omega)).2.1
  rw [show t+1+p = t+p+1 by omega,next_dir,next_dir binary s t] at h
  have opp (a b : Rotor) (x y : Side) (d : a ≠ b)
      (e : Parity.turn a x = Parity.turn b y) : x = opposite y := by
    cases a <;> cases b <;> cases x <;> cases y <;>
      first | rfl | exact False.elim (d rfl) | contradiction
  exact opp _ _ _ _ diff h

theorem binary_onsets (ok : Valid binary s) (entry : ObservationStart binary s p v (t+1)) :
    PositionStart binary s p v t ∧ PoseStart binary s p v (t+1) := by
  apply position_of_entry entry
  rw [binary_boundary ok entry]
  cases dir binary s t <;> decide

/-- At the clock two moves before entry the discrepancy is exactly two
unit steps along the earlier member's incoming heading. -/
theorem two_steps (ok : Valid binary s) (entry : ObservationStart binary s p v (t+1+1)) :
    let h := dir binary s (t+1)
    pos binary s (t+p) = neighbour (neighbour (shift v (pos binary s t)) h) h := by
  have back := (entry_boundary entry).1
  have opp := binary_boundary ok entry
  rw [show t+1+p=t+p+1 by omega] at back opp
  rw [next_pos,next_pos binary s t,opp,← shift_neighbour] at back
  dsimp only
  rw [← back,forward_cell]

end TurmiteInterop.Onset
