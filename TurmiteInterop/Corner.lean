module

public import TurmiteInterop.VisitCount

/-! Detect hidden visits from a zero final field. At a visited site most
extreme in a chosen corner direction, only two neighbours are possible.
The incoming axis is fixed by parity, so all visits force the same turn.
A full cycle of a word containing both letters cannot have this property. -/

@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
set_option autoImplicit false

/-- Zero for a vertical incoming edge, one for a horizontal one. -/
def axis : Side → Int
  | .north | .south => 0
  | .east | .west => 1

theorem axis_at (w : Word) (t : Nat) :
    axis (dir w blank t) = ((pos w blank t).1 + (pos w blank t).2) % 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [next_pos,next_dir]
    cases h : dir w blank t <;> cases letter w (old w blank t) <;>
      simp only [h,axis,Parity.turn,Parity.turnLeft,Parity.turnRight,neighbour] at ih ⊢ <;>
      omega

/-- Choose an increasing or decreasing coordinate. -/
def orient (s : Bool) (x : Int) := if s then -x else x

/-- Closure towards a corner. Use false for west or south, true for east
or north. The set may be a union of quadrants pointing the same way. -/
def Closed (sx sy : Bool) (R : Cell → Prop) : Prop :=
  ∀ z, R z → ∀ y : Cell, orient sx y.1 ≤ orient sx z.1 → orient sy y.2 ≤ orient sy z.2 → R y

def level (sx sy : Bool) (z : Cell) := orient sx z.1 + orient sy z.2

private theorem bottom (X : Nat → Cell) (R : Cell → Prop) (f : Cell → Int) {T : Nat}
    (yes : ∃ t, t < T ∧ R (X t)) :
    ∃ z, R z ∧ (∃ t, t < T ∧ X t = z) ∧ ∀ u, u < T → R (X u) → f z ≤ f (X u) := by
  induction T with
  | zero => obtain ⟨_,h,_⟩ := yes; omega
  | succ T ih =>
    by_cases old : ∃ t, t < T ∧ R (X t)
    · obtain ⟨z,hz,⟨t,ht,eq⟩,low⟩ := ih old
      by_cases last : R (X T) ∧ f (X T) < f z
      · refine ⟨X T,last.1,⟨T,by omega,rfl⟩,?_⟩
        intro u hu hit
        by_cases final : u = T
        · subst u; omega
        exact Int.le_trans (Int.le_of_lt last.2) (low u (by omega) hit)
      refine ⟨z,hz,⟨t,by omega,eq⟩,?_⟩
      intro u hu hit
      by_cases final : u = T
      · subst u
        exact Int.le_of_not_gt (fun smaller => last ⟨hit,smaller⟩)
      exact low u (by omega) hit
    obtain ⟨t,ht,hit⟩ := yes
    have only : ∀ u, u < T+1 → R (X u) → u = T := by
      intro u hu mem
      by_cases e : u = T
      · exact e
      exact False.elim (old ⟨u,by omega,mem⟩)
    refine ⟨X t,hit,⟨t,ht,rfl⟩,?_⟩
    intro u hu mem
    rw [only u hu mem,only t ht hit]
    exact Int.le_refl _

def excluded (sx sy : Bool) (z a : Cell) : Prop :=
  orient sx a.1 ≤ orient sx z.1 → orient sy a.2 ≤ orient sy z.2 →
    level sx sy a < level sx sy z → False

def forcedTurn (sx sy : Bool) (z : Cell) : Rotor :=
  if ((z.1+z.2)%2 = 0 ↔ sx = sy) then .left else .right

theorem forced {sx sy : Bool} {a z : Cell} {h : Side} {r : Rotor}
    (arrive : neighbour a h = z) (par : axis h = (z.1 + z.2) % 2)
    (before : excluded sx sy z a)
    (after : excluded sx sy z (neighbour z (Parity.turn r h))) :
    r = forcedTurn sx sy z := by
  subst z
  cases sx <;> cases sy <;> cases h <;> cases r <;>
    simp [axis,neighbour,Parity.turn,Parity.turnLeft,Parity.turnRight,
      excluded,level,orient,forcedTurn] at * <;> omega

private theorem occurrence {X : Nat → Cell} {z : Cell} {T j : Nat}
    (lt : j < rank X z T) : ∃ t, t < T ∧ X t = z ∧ rank X z t = j := by
  induction T with
  | zero => simp [rank] at lt
  | succ t ih =>
    rw [rank] at lt
    split at lt
    next hit =>
      by_cases last : rank X z t = j
      · exact ⟨t,by omega,hit.symm,last⟩
      obtain ⟨u,hu,hz,hj⟩ := ih (by omega)
      exact ⟨u,by omega,hz,hj⟩
    next =>
      obtain ⟨u,hu,hz,hj⟩ := ih lt
      exact ⟨u,by omega,hz,hj⟩

/-- For a mixed word from blank, a zero field in a corner-closed region
certifies absence of visits if the initial and final positions lie outside.
No assumption about the size of the region or duration of the walk is needed. -/
theorem Closed.untouched {sx sy : Bool} {w : Word} {T : Nat} {R : Cell → Prop}
    (down : Closed sx sy R)
    (mixed : ∃ i, i < w.turns.length ∧ letter w 0 ≠ letter w i)
    (start : ¬R (0,0)) (finish : ¬R (pos w blank T))
    (zero : ∀ z, R z → ink w blank T z = 0) :
    ∀ t, t < T → ¬R (pos w blank t) := by
  intro t ht mem
  obtain ⟨z,hz,⟨a,ha,arr⟩,low⟩ := bottom (pos w blank) R (level sx sy) ⟨t,ht,mem⟩
  have away (u : Nat) (hu : u ≤ T) : excluded sx sy z (pos w blank u) := by
    intro x y lt
    have hit := down z hz _ x y
    by_cases e : u = T
    · exact finish (e ▸ hit)
    have := low u (by omega) hit
    omega
  have same (u : Nat) (hu : u < T) (eq : pos w blank u = z) :
      letter w (old w blank u) = forcedTurn sx sy z := by
    cases u with
    | zero => rw [← eq] at hz; exact (start hz).elim
    | succ u =>
      apply forced (a := pos w blank u) (h := dir w blank (u+1))
      · exact (next_pos w blank u).symm.trans eq
      · rw [axis_at,eq]
      · exact away u (by omega)
      · have out := next_pos w blank (u+1)
        rw [next_dir,eq] at out
        rw [← out]
        exact away _ (by omega)
  have touched : 0 < rank (pos w blank) z T := by
    rw [rank_filter,List.length_pos_iff_exists_mem]
    exact ⟨a,List.mem_filter.mpr ⟨List.mem_range.mpr ha,beq_iff_eq.mpr arr⟩⟩
  have cycled : w.turns.length ≤ rank (pos w blank) z T := by
    have h := ink_rank (valid_blank w) (X := pos w blank) (t := T) (fun _ _ => rfl) z
    rw [zero z hz,show blank.symbols z = 0 from rfl,Nat.zero_add] at h
    exact Nat.le_of_dvd touched (Nat.dvd_of_mod_eq_zero h.symm)
  have constant (j : Nat) (hj : j < w.turns.length) :
      letter w j = forcedTurn sx sy z := by
    obtain ⟨u,hu,atZ,rankZ⟩ := occurrence (Nat.lt_of_lt_of_le hj cycled)
    have h := same u hu atZ
    rw [read_rank (valid_blank w) rfl,atZ,show blank.symbols z = 0 from rfl,
      Nat.zero_add,rankZ,Nat.mod_eq_of_lt hj] at h
    exact h
  obtain ⟨i,hi,ne⟩ := mixed
  exact ne ((constant 0 (by omega)).trans (constant i hi).symm)

/-- A finite-time test for intersection with a quadrant or a union of
quadrants oriented the same way. It compares existence, not sitewise equality. -/
theorem Closed.hit_iff {sx sy : Bool} {w : Word} {T : Nat} {R : Cell → Prop}
    (down : Closed sx sy R)
    (mixed : ∃ i, i < w.turns.length ∧ letter w 0 ≠ letter w i)
    (start : ¬R (0,0)) (finish : ¬R (pos w blank T)) :
    (∃ t, t < T ∧ R (pos w blank t)) ↔ ∃ z, R z ∧ ink w blank T z ≠ 0 := by
  constructor
  · rintro ⟨t,lt,hit⟩
    apply Classical.byContradiction
    intro no
    exact down.untouched mixed start finish
      (fun z mem => Classical.byContradiction fun ne => no ⟨z,mem,ne⟩) t lt hit
  · rintro ⟨z,hz,mark⟩
    have h := ink_rank (valid_blank w) (X := pos w blank) (t := T) (fun _ _ => rfl) z
    rw [show blank.symbols z = 0 from rfl,Nat.zero_add] at h
    have seen : 0 < rank (pos w blank) z T := by
      by_cases hit : rank (pos w blank) z T = 0
      · rw [hit,Nat.zero_mod] at h
        exact (mark h).elim
      omega
    obtain ⟨t,ht,eq,_⟩ := occurrence seen
    exact ⟨t,ht,eq.symm ▸ hz⟩

end TurmiteInterop.Itinerary.Corner
