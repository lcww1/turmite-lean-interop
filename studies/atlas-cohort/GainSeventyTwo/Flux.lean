import GainSixtyFour.Axis

/-! Count incidences of the four edges during visits to a cell. Each
interior edge gives the same count at its two ends. At sites entered
horizontally, a right turn uses exactly one of west and north, whereas
a left turn uses both or neither. -/
namespace AtlasFrontier.GainSeventyTwo.Flux
open TurmiteInterop Itinerary
open GainSixtyFour.Axis (alternates horizontal)
set_option autoImplicit false
set_option maxHeartbeats 1600000

def opposite : Side → Side
  | .north => .south
  | .east => .west
  | .south => .north
  | .west => .east

def incoming (z : Cell) (d : Side) (p : Cell) (a : Side) : Nat :=
  if z = p ∧ opposite d = a then 1 else 0

def outgoing (z : Cell) (d : Side) (p : Cell) (b : Side) : Nat :=
  if z = p ∧ d = b then 1 else 0

def use (w : Word) (s : State) (z : Cell) (d : Side) : Nat → Nat
  | 0 => 0
  | n+1 => use w s z d n + incoming z d (pos w s n) (dir w s n)
                          + outgoing z d (pos w s n) (dir w s (n+1))

private theorem endpoints (z p : Cell) (d b : Side) :
    outgoing z d p b = incoming (neighbour z d) (opposite d) (neighbour p b) b ∧
    outgoing (neighbour z d) (opposite d) p b = incoming z d (neighbour p b) b := by
  cases d <;> cases b <;> simp [outgoing,incoming,opposite,neighbour,Prod.ext_iff] <;>
    split <;> split <;> omega

theorem shared (w : Word) (s : State) (z : Cell) (d : Side) (n : Nat) :
    let y := neighbour z d
    let r := opposite d
    use w s z d n + incoming z d (pos w s n) (dir w s n) +
        incoming y r s.cell s.heading =
      use w s y r n + incoming y r (pos w s n) (dir w s n) +
        incoming z d s.cell s.heading := by
  dsimp only
  induction n with
  | zero =>
    change 0 + incoming z d s.cell s.heading + _ = 0 + incoming _ _ s.cell s.heading + _
    omega
  | succ n ih =>
    rw [use,use,next_pos]
    obtain ⟨a,b⟩ := endpoints z (pos w s n) d (dir w s (n+1))
    omega

theorem same (w : Word) (s : State) (z : Cell) (d : Side) (n : Nat)
    (a : z ≠ s.cell) (b : neighbour z d ≠ s.cell)
    (c : z ≠ (walk w s n).cell) (e : neighbour z d ≠ (walk w s n).cell) :
    use w s z d n = use w s (neighbour z d) (opposite d) n := by
  simpa [incoming,pos,a,b,c,e] using shared w s z d n

private theorem each (z p : Cell) (a : Side) (t : Rotor) :
    let b := Parity.turn t a
    let k := fun d => incoming z d p a + outgoing z d p b
    (k .west + k .east = if z = p then 1 else 0) ∧
    (k .north + k .south = if z = p then 1 else 0) := by
  by_cases eq : z = p <;> cases a <;> cases t <;>
    simp [eq,incoming,outgoing,opposite,Parity.turn,Parity.turnLeft,Parity.turnRight]

theorem axes (w : Word) (s : State) (z : Cell) (n : Nat) :
    use w s z .west n + use w s z .east n = rank (pos w s) z n ∧
    use w s z .north n + use w s z .south n = rank (pos w s) z n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h := each z (pos w s n) (dir w s n) (letter w (old w s n))
    dsimp only at h
    rw [use,use,use,use,rank,next_dir]
    split <;> rename_i eq <;> simp only [eq,ite_true,ite_false] at h ih ⊢ <;> omega

/-- Count right turns over the first k visits, from any valid phase. -/
def rights (w : Word) (phase : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => rights w phase k +
      if letter w ((phase+k)%w.turns.length) = .right then 1 else 0

private theorem parity (w : Word) (s : State)
    (init : horizontal s.heading = decide ((s.cell.1+s.cell.2)%2 = 1)) (n : Nat) :
    horizontal (dir w s n) = decide (((pos w s n).1+(pos w s n).2)%2 = 1) := by
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [alternates,ih,next_pos]
    cases dir w s (n+1) <;> rw [Bool.eq_iff_iff] <;>
      simp only [neighbour,Bool.not_eq_true',decide_eq_false_iff_not] <;>
      refine ⟨fun h => decide_eq_true (by omega),fun h => ?_⟩ <;>
      have := of_decide_eq_true h <;> omega

/-- West and north incidence constraints at a horizontally entered cell.
The parity condition records that every left turn there uses zero or two
of those edges. No restriction on the path endpoints is needed. -/
theorem turns {w : Word} {s : State} (valid : Valid w s)
    (init : horizontal s.heading = decide ((s.cell.1+s.cell.2)%2 = 1))
    {z : Cell} (odd : (z.1+z.2)%2 = 1) (n : Nat) :
    let a := use w s z .west n
    let b := use w s z .north n
    let k := rank (pos w s) z n
    let r := rights w (s.symbols z) k
    b ≤ a+r ∧ a+b+r ≤ 2*k ∧ (a+b)%2 = r%2 ∧ r ≤ a+b := by
  dsimp only
  induction n with
  | zero => simp [use,rights,rank]
  | succ n ih =>
    rw [use,use,rank]
    by_cases eq : z = pos w s n
    · have h := parity w s init n
      rw [← eq,odd] at h
      rw [ite_eq_left eq,rights,next_dir,read_rank valid rfl n,← eq]
      cases hd : dir w s n <;> cases letter w ((s.symbols z + rank (pos w s) z n)%w.turns.length) <;>
        simp [incoming,outgoing,opposite,Parity.turn,Parity.turnLeft,Parity.turnRight,horizontal,hd] at h ⊢ <;>
        omega
    simp [incoming,outgoing,eq,ih]

/-- With both the west and the north edge unused, every turn at z
must have the same sense. This prevents an unnoticed complete cycle
for any nonconstant word. -/
theorem corner {w : Word} {s : State} (valid : Valid w s)
    (init : horizontal s.heading = decide ((s.cell.1+s.cell.2)%2 = 1))
    {z : Cell} {n : Nat} (west : use w s z .west n = 0) (north : use w s z .north n = 0) :
    ∀ k, k < rank (pos w s) z n →
      letter w ((s.symbols z + k)%w.turns.length) =
        if (z.1+z.2)%2 = 1 then .left else .right := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    rw [use] at west north
    intro k lt
    by_cases earlier : k < rank (pos w s) z n
    · exact ih (by omega) (by omega) k earlier
    rw [rank] at lt
    split at lt
    next eq =>
      have h := parity w s init n
      rw [← eq] at h
      rw [show k = rank (pos w s) z n by omega]
      rw [next_dir,read_rank valid rfl n,← eq] at west north
      cases hd : dir w s n <;>
        cases ht : letter w ((s.symbols z + rank (pos w s) z n)%w.turns.length) <;>
        simp [incoming,outgoing,opposite,Parity.turn,Parity.turnLeft,Parity.turnRight,horizontal,
          hd,ht] at h west north ⊢ <;> simp_all
    next => omega

end AtlasFrontier.GainSeventyTwo.Flux
