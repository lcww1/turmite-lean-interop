module

public import TurmiteInterop.CornerHistory

/-! Recover exact departure counts at extreme sites from a single snapshot.
The first three steps also supply a predecessor for the origin. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
set_option autoImplicit false

variable {w : Word} {T k : Nat} {sx sy : Bool} {z : Cell}

/-- The first change of turn occurs at index k. -/
structure FirstChange (w : Word) (k : Nat) : Prop where
  lt : k < w.turns.length
  first : ∀ j, j < k → letter w j = letter w 0
  change : letter w 0 ≠ letter w k

theorem FirstChange.mixed (c : FirstChange w k) :
    ∃ i, i < w.turns.length ∧ letter w 0 ≠ letter w i := ⟨k,c.lt,c.change⟩

/-- After three steps the head has reached the site directly south of the
origin. This is exactly the virtual predecessor for a north-facing start. -/
theorem predecessor (w : Word) : pos w blank 3 = (0,-1) := by
  change (step w (step w (step w blank))).cell = _
  cases h : letter w 0 <;> unfold letter at h <;>
    simp [step,State.read,blank,h,Parity.turn,Parity.turnLeft,Parity.turnRight,neighbour]

private theorem first_move (w : Word) : pos w blank 1 ≠ pos w blank 0 := by
  rw [show 1 = 0+1 from rfl,next_pos]
  cases dir w blank (0+1) <;> simp [neighbour,pos,walk,blank]

private theorem early (w : Word) (z : Cell) (short : T < 3) :
    rank (pos w blank) z T ≤ 1 := by
  have ne := first_move w
  have casesT : T = 0 ∨ T = 1 ∨ T = 2 := by omega
  rcases casesT with rfl|rfl|rfl
  · exact Nat.zero_le _
  · rw [rank,rank]; split <;> omega
  · rw [rank,rank,rank]
    by_cases e : z = pos w blank 1
    · rw [e,ite_eq_left rfl,ite_eq_right ne]; omega
    · rw [ite_eq_right e]; split <;> omega

/-- The two outward neighbours of a site are missing. Farther points,
including points which dominate z, are allowed. -/
def Exposed (sx sy : Bool) (P : Cell → Prop) (z : Cell) :=
  ¬ P (z.1 + (if sx then 1 else -1),z.2) ∧
  ¬ P (z.1,z.2 + (if sy then 1 else -1))

theorem Extreme.exposed {P : Cell → Prop} (e : Extreme sx sy P z) :
    Exposed sx sy P z := by
  constructor <;> intro h <;>
    have eq := e.2 _ h (by cases sx <;> cases sy <;> simp [Beyond,orient] <;> omega) <;>
    cases sx <;> cases sy <;> simp [Prod.ext_iff] at eq <;> omega

private theorem avoid_near {a : Cell} {P : Cell → Prop} (away : Exposed sx sy P z)
    (seen : P a) (near : ∃ d, neighbour a d = z ∨ neighbour z d = a) :
    excluded sx sy z a := by
  have x : a ≠ (z.1 + (if sx then 1 else -1),z.2) := fun e => away.1 (e ▸ seen)
  have y : a ≠ (z.1,z.2 + (if sy then 1 else -1)) := fun e => away.2 (e ▸ seen)
  intro hx hy hlt
  obtain ⟨d,eq|eq⟩ := near <;>
    cases d <;> cases sx <;> cases sy <;>
    simp [neighbour,Prod.ext_iff,level,orient] at eq x y hx hy hlt <;> omega

/-- A site with two missing outward neighbours has only one
possible turn at each departure, once three moves are available. -/
theorem forced_before (enough : 3 ≤ T)
    (away : Exposed sx sy (Reached w T) z)
    (i : Nat) (hi : i < T) (atZ : pos w blank i = z) :
    letter w (old w blank i) = forcedTurn sx sy z := by
  have prev : ∃ a, neighbour a (dir w blank i) = z ∧ excluded sx sy z a := by
    cases i with
    | zero =>
      exact ⟨(0,-1),by rw [← atZ]; simp [dir,pos,walk,blank,neighbour],avoid_near away ⟨3,enough,predecessor w⟩ ⟨.north, Or.inl (by rw [← atZ]; simp [pos,walk,blank,neighbour])⟩⟩
    | succ j =>
      have prev := (next_pos w blank j).symm.trans atZ
      exact ⟨_,prev,avoid_near away ⟨j,by omega,rfl⟩ ⟨_,Or.inl prev⟩⟩
  obtain ⟨a,arrive,out⟩ := prev
  apply forced arrive _ out
  · have move := next_pos w blank i
    rw [next_dir,atZ] at move
    rw [← move]
    exact avoid_near away ⟨i+1,hi,rfl⟩ ⟨_, Or.inr move.symm⟩
  · rw [axis_at,atZ]

private theorem mono (X : Nat → Cell) (z : Cell) {i j : Nat} (le : i ≤ j) :
    rank X z i ≤ rank X z j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; split <;> omega

/-- Any opposite letter suffices for a bound. No condition is needed on
the first or last head position, nor even that z has been reached. -/
theorem departure_bound (lt : k < w.turns.length) (ne : letter w 0 ≠ letter w k)
    (away : Exposed sx sy (Reached w T) z) :
    rank (pos w blank) z T ≤ k := by
  have posk : 0 < k := Nat.pos_of_ne_zero (fun h => ne (h ▸ rfl))
  by_cases short : T < 3
  · exact Nat.le_trans (early w z short) posk
  apply Nat.le_of_not_lt
  intro many
  have same (j : Nat) (le : j ≤ k) : letter w j = forcedTurn sx sy z := by
    obtain ⟨i,atZ,r⟩ := occurs_rank (Nat.lt_of_le_of_lt le many)
    have before : i < T := Nat.lt_of_not_ge fun h => by
      have := mono (pos w blank) z h
      omega
    have f := forced_before (by omega) away i before atZ
    rw [read_rank (valid_blank w) rfl,atZ,r,show blank.symbols z = 0 from rfl,
        Nat.zero_add,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le lt)] at f
    exact f
  exact ne ((same 0 (by omega)).trans (same k (by omega)).symm)

/-- T counts completed moves. The current landing contributes no new
departure. This also covers an extreme origin or an extreme head. -/
theorem FirstChange.local_count (c : FirstChange w k)
    (e : Exposed sx sy (Reached w T) z) :
    rank (pos w blank) z T = ink w blank T z ∧ rank (pos w blank) z T ≤ k := by
  have lim := departure_bound c.lt c.change e
  refine ⟨?_,lim⟩
  rw [ink_rank (valid_blank w) (X := pos w blank) (fun _ _ => rfl),
      show blank.symbols z = 0 from rfl,Nat.zero_add,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt lim c.lt)]

/-- At every extreme of the visible snapshot the stored digit counts
all departures, without reduction modulo the length of the word. -/
theorem FirstChange.exact (c : FirstChange w k)
    (e : Extreme sx sy (Visible (walk w blank T)) z) :
    rank (pos w blank) z T = ink w blank T z ∧ rank (pos w blank) z T ≤ k :=
  c.local_count ((extreme_iff c.mixed T sx sy z).mpr e).exposed

theorem positive_rank (hit : Reached w T z) (off : pos w blank T ≠ z) :
    0 < rank (pos w blank) z T := by
  obtain ⟨i,hi,eq⟩ := hit
  have lt : i < T := Nat.lt_of_le_of_ne hi (fun e => off (e ▸ eq))
  rw [rank_filter,List.length_pos_iff_exists_mem]
  exact ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr lt,beq_iff_eq.mpr eq⟩⟩

/-- A reached zero away from the head must have at least one reached
neighbour in every adjacent pair of compass directions. -/
theorem FirstChange.neighbour (c : FirstChange w k) (hit : Reached w T z)
    (off : pos w blank T ≠ z) (zero : ink w blank T z = 0)
    (s : Bool) (no : ¬ Reached w T (z.1 + (if sx then 1 else -1),z.2)) :
    Reached w T (z.1,z.2 + (if s then 1 else -1)) := by
  apply Classical.byContradiction
  intro missing
  have eq := (c.local_count (z:=z) (sx:=sx) (sy:=s) ⟨no,missing⟩).1
  have := positive_rank hit off
  omega

/-- An interval of zeros beside an unvisited column, excluding the head,
is either entirely unvisited or entirely reached. The adjacent column
is a condition on the history, not just on terminal digits. -/
theorem FirstChange.column (c : FirstChange w k) (sx : Bool) (x lo hi : Int)
    (boundary : ∀ y, lo ≤ y → y ≤ hi →
      pos w blank T ≠ (x,y) ∧ ink w blank T (x,y) = 0 ∧
      ¬ Reached w T (x + (if sx then 1 else -1),y))
    {a b : Int} (aa : lo ≤ a) (ab : a ≤ hi) (ba : lo ≤ b) (bb : b ≤ hi) :
    Reached w T (x,a) ↔ Reached w T (x,b) := by
  suffices go : ∀ n : Nat, ∀ u v : Int, lo ≤ u → u ≤ hi → lo ≤ v → v ≤ hi →
      u-v ≤ n → v-u ≤ n → Reached w T (x,u) → Reached w T (x,v) by
    exact ⟨go (hi-lo).toNat a b aa ab ba bb (by omega) (by omega),
      go (hi-lo).toNat b a ba bb aa ab (by omega) (by omega)⟩
  intro n
  induction n with
  | zero =>
    intro u v _ _ _ _ _ _ hit
    rwa [show v = u by omega]
  | succ n ih =>
    intro u v ul uh vl vh _ _ hit
    obtain ⟨off,zero,out⟩ := boundary u ul uh
    rcases Int.lt_trichotomy u v with lt|eq|gt
    · exact ih (u+1) v (by omega) (by omega) vl vh (by omega) (by omega)
        (c.neighbour (sx:=sx) hit off zero true out)
    · exact eq ▸ hit
    · exact ih (u+ -1) v (by omega) (by omega) vl vh (by omega) (by omega)
        (c.neighbour (sx:=sx) hit off zero false out)

end TurmiteInterop.Itinerary.Corner
