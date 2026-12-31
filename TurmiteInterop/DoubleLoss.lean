module

public import TurmiteInterop.CornerOrders

/-! When two extreme sites disappear on one step, the landing is
forced by the two coordinates. The three-move case is sharp. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {w : Word} {sx sy : Bool} {t : Nat} {a c : Cell}

/-- In each coordinate take the more extreme of the two values.
Smaller oriented coordinates are farther out. -/
def Outer (sx sy : Bool) (a c d : Cell) : Prop :=
  orient sx d.1 = min (orient sx a.1) (orient sx c.1) ∧
  orient sy d.2 = min (orient sy a.2) (orient sy c.2)

/-- Two specified sites are present at clock t and lost on the next landing. -/
def Joint (w : Word) (sx sy : Bool) (a c : Cell) (t : Nat) : Prop :=
  Extreme sx sy (Reached w t) a ∧ Extreme sx sy (Reached w t) c ∧
  ¬ Extreme sx sy (Reached w (t+1)) a ∧ ¬ Extreme sx sy (Reached w (t+1)) c

theorem Joint.departure (h : Joint w sx sy a c t) (ne : a ≠ c) :
    pos w blank t = a ∨ pos w blank t = c := by
  by_cases hit : pos w blank t = a
  · exact Or.inl hit
  exact Or.inr (Classical.byContradiction fun away =>
    ne (h.1.unique_remote h.2.1 hit away h.2.2.1 h.2.2.2).symm)

private theorem from_here {b d : Cell} (entry :
    ColumnEntry sx sy c b d ∨ RowEntry sx sy c b d) : Outer sx sy b c d := by
  rcases entry with ⟨p,q,r,s⟩ | ⟨p,q,r,s⟩ <;>
    unfold Outer <;> simp only [← q,r] at * <;> omega

theorem Joint.outer (h : Joint w sx sy a c t) (ne : a ≠ c) :
    Outer sx sy a c (pos w blank (t+1)) := by
  rcases h.departure ne with hit | hit
  · have m := from_here ((h.2.1.away_iff (hit ▸ ne : pos w blank t ≠ c)).mp h.2.2.2)
    rwa [hit] at m
  · have m := from_here ((h.1.away_iff (hit ▸ ne.symm : pos w blank t ≠ a)).mp h.2.2.1)
    rw [hit] at m
    unfold Outer at *
    omega

theorem Extreme.together_iff (e : Extreme sx sy (Reached w t) a)
    (f : Extreme sx sy (Reached w t) c) (ne : a ≠ c) :
    Joint w sx sy a c t ↔ Outer sx sy a c (pos w blank (t+1)) := by
  refine ⟨fun j => j.outer ne,fun o => ⟨e,f,?_,?_⟩⟩
  · apply e.loss_iff.mpr
    have b : Beyond sx sy c (pos w blank (t+1)) := by unfold Beyond; unfold Outer at o; omega
    refine ⟨by unfold Beyond; unfold Outer at o; omega, fun hit => ne (f.2 _ e.1 ?_)⟩
    rwa [hit] at b
  · apply f.loss_iff.mpr
    have b : Beyond sx sy a (pos w blank (t+1)) := by unfold Beyond; unfold Outer at o; omega
    refine ⟨by unfold Beyond; unfold Outer at o; omega, fun hit => ne (e.2 _ f.1 ?_).symm⟩
    rwa [hit] at b

/-- The displaced site away from the departure was last visited at
least three moves before the joint landing. -/
theorem Joint.gap (h : Joint w sx sy a c t) (ne : a ≠ c) (off : pos w blank t ≠ a)
    {i : Nat} (le : i ≤ t) (hit : pos w blank i = a) : i + 3 ≤ t + 1 := by
  have now := (h.departure ne).resolve_left off
  have diff : i ≠ t := by rintro rfl; exact off hit
  have notNext : t ≠ i+1 := by
    rintro rfl
    have step := now
    rw [next_pos,hit] at step
    have tie : a.1 = c.1 ∨ a.2 = c.2 := by
      rw [← step]
      cases dir w blank (i+1) <;> simp [neighbour]
    have b : Beyond sx sy a c ∨ Beyond sx sy c a := by
      rcases tie with v|v <;> unfold Beyond <;> rw [v] <;> omega
    exact b.elim (fun v => ne (h.1.2 _ h.2.1.1 v).symm) (fun v => ne (h.2.1.2 _ h.1.1 v))
  omega


/-- Different extremes must differ in both coordinates. -/
theorem Extreme.separated (e : Extreme sx sy (Reached w t) a)
    (f : Extreme sx sy (Reached w t) c) (ne : a ≠ c) :
    a.1 ≠ c.1 ∧ a.2 ≠ c.2 := by
  have p : ¬ Beyond sx sy a c := fun b => ne (e.2 _ f.1 b).symm
  have q : ¬ Beyond sx sy c a := fun b => ne (f.2 _ e.1 b)
  unfold Beyond at p q
  constructor <;> intro h <;> rw [h] at p q <;> omega

/-- The side parallel to the losing step has length one. -/
theorem Joint.unit_side (h : Joint w sx sy a c t) (ne : a ≠ c) :
    (a.1 - c.1).natAbs = 1 ∨ (a.2 - c.2).natAbs = 1 := by
  rcases h.departure ne with hit|hit
  · have step := (h.2.1.away_iff (hit ▸ ne : pos w blank t ≠ c)).mp h.2.2.2
    rw [hit] at step
    cases sx <;> cases sy <;> simp [RowEntry,ColumnEntry,orient] at step <;> omega
  · have step := (h.1.away_iff (hit ▸ ne.symm : pos w blank t ≠ a)).mp h.2.2.1
    rw [hit] at step
    cases sx <;> cases sy <;> simp [RowEntry,ColumnEntry,orient] at step <;> omega

private theorem diagonal (w : Word) (t : Nat) :
    ((pos w blank (t+2)).1 - (pos w blank t).1).natAbs = 1 ∧
    ((pos w blank (t+2)).2 - (pos w blank t).2).natAbs = 1 := by
  rw [next_pos,next_dir w blank (t+1),next_pos]
  cases dir w blank (t+1) <;> cases letter w (old w blank (t+1)) <;>
    simp [neighbour,Parity.turn,Parity.turnLeft,Parity.turnRight] <;> omega

private theorem inner {b d : Cell} (o : Outer sx sy a c d)
    (p : b.1 = a.1 ∨ b.2 = a.2) (q : b.1 = c.1 ∨ b.2 = c.2)
    (apart : (d.1 - b.1).natAbs = 1)
    (x : ¬ Beyond sx sy a c) (y : ¬ Beyond sx sy c a) :
    ¬ Beyond sx sy a b ∧ ¬ Beyond sx sy c b := by
  cases sx <;> cases sy <;> simp only [Outer,Beyond,orient,Bool.false_eq_true,↓reduceIte] at *
    <;> omega

private theorem shares (w : Word) (t : Nat) :
    (pos w blank (t+1)).1 = (pos w blank t).1 ∨
    (pos w blank (t+1)).2 = (pos w blank t).2 := by
  rw [next_pos]
  cases dir w blank (t+1) <;> simp [neighbour]

private theorem survives {z : Cell} (e : Extreme sx sy (Reached w t) z)
    (no : ¬ Beyond sx sy z (pos w blank (t+1)))
    (old : Reached w t (pos w blank (t+2))) : Extreme sx sy (Reached w (t+2)) z := by
  have one : Extreme sx sy (Reached w (t+1)) z :=
    Classical.byContradiction fun h => no (e.loss_iff.mp h).1
  obtain ⟨i,le,hit⟩ := old
  exact Classical.byContradiction fun h => (one.replacement h).1 ⟨i,by omega,hit⟩

/-- The sharp case of the three-move bound. With both extremes
present at the first visit under consideration, only the second and
third landings need be tested. -/
theorem Extreme.third_iff (e : Extreme sx sy (Reached w t) a)
    (f : Extreme sx sy (Reached w t) c) (ne : a ≠ c) (atA : pos w blank t = a) :
    Joint w sx sy a c (t+2) ↔
      pos w blank (t+2) = c ∧ Outer sx sy a c (pos w blank (t+3)) := by
  have unit := diagonal w t
  rw [atA] at unit
  constructor
  · intro j
    refine ⟨(j.departure ne).resolve_left ?_,j.outer ne⟩
    intro h
    rw [h] at unit
    omega
  · rintro ⟨atC,o⟩
    rw [atC] at unit
    have p := shares w t
    have q := shares w (t+1)
    rw [atA] at p
    rw [atC] at q
    have safe := inner o p (q.imp Eq.symm Eq.symm) (diagonal w (t+1)).1
      (fun b => ne (e.2 _ f.1 b).symm) (fun b => ne (f.2 _ e.1 b))
    have old : Reached w t (pos w blank (t+2)) := atC.symm ▸ f.1
    exact ((survives e safe.1 old).together_iff (survives f safe.2 old) ne).mpr o

/-- The whole update for the losing order, including the replacement.
The other three orders are unchanged by Extreme.unchanged. -/
theorem Joint.update (j : Joint w sx sy a c t) (ne : a ≠ c) (y : Cell) :
    Extreme sx sy (Reached w (t+1)) y ↔ y = pos w blank (t+1) ∨
      (Extreme sx sy (Reached w t) y ∧ y ≠ a ∧ y ≠ c) := by
  constructor
  · intro e
    rcases e.old_or_new with ⟨hit,_⟩ | old
    · exact Or.inl hit
    · exact Or.inr ⟨old, fun h => j.2.2.1 (h ▸ e),fun h => j.2.2.2 (h ▸ e)⟩
  · rintro (rfl | ⟨e,na,nc⟩)
    · exact (j.1.replacement j.2.2.1).2
    · apply Classical.byContradiction
      intro lost
      rcases j.departure ne with h|h
      · exact nc (j.2.1.unique_remote e (h ▸ ne : pos w blank t ≠ c)
          (fun eq => na (eq.symm.trans h)) j.2.2.2 lost)
      · exact na (j.1.unique_remote e (h ▸ ne.symm : pos w blank t ≠ a)
          (fun eq => nc (eq.symm.trans h)) j.2.2.1 lost)

/-- A visit to the remote site determines the departure count at the
other site from the parity of the interval ending on the joint landing.
An odd interval forces saturation at the first change of letter.
An even one forces a first arrival. The initial three moves are excluded. -/
theorem Joint.count {k i : Nat} (j : Joint w sx sy a c t) (ne : a ≠ c)
    (off : pos w blank t ≠ a) (change : FirstChange w k) (enough : 3 ≤ t)
    (le : i ≤ t) (hit : pos w blank i = a) :
    rank (pos w blank) c t = if (t+1-i)%2 = 1 then k else 0 := by
  have now := (j.departure ne).resolve_left off
  have turn : letter w 0 = forcedTurn sx sy a :=
    Classical.byContradiction fun bad => off (new_head enough j.1 bad).1
  have first := (axis_at w i).symm.trans (axis_clock w i)
  have last := (axis_at w t).symm.trans (axis_clock w t)
  rw [hit] at first
  rw [now] at last
  have same : forcedTurn sx sy a = forcedTurn sx sy c ↔ (t+1-i)%2 = 1 := by
    unfold forcedTurn
    by_cases q : sx = sy <;> simp [q] <;> split <;> split <;> simp <;> omega
  split
  next odd =>
    have forced := turn.trans (same.mpr odd)
    obtain ⟨digit,cap⟩ := change.local_count j.2.1.exposed
    have read : old w blank t = rank (pos w blank) c t := by
      change ink w blank t (pos w blank t) = _
      rw [now,← digit]
    have bad := (j.2.1.here_iff (by omega) now).mp j.2.2.2
    rw [read,← forced] at bad
    exact Nat.le_antisymm cap (Nat.le_of_not_lt fun lt => bad (change.first _ lt))
  next even =>
    have no := (new_head enough j.2.1 (fun eq => even (same.mp (turn.symm.trans eq)))).2
    apply Nat.eq_zero_of_not_pos
    rw [rank_filter,List.length_pos_iff_exists_mem]
    rintro ⟨u,h⟩
    obtain ⟨lt,eq⟩ := List.mem_filter.mp h
    exact no u (List.mem_range.mp lt) (beq_iff_eq.mp eq)

theorem Joint.at_head (j : Joint w sx sy a c t) (ne : a ≠ c) :
    Extreme sx sy (Reached w t) (pos w blank t) ∧
      ¬ Extreme sx sy (Reached w (t+1)) (pos w blank t) := by
  rcases j.departure ne with h|h
  · rw [h]; exact ⟨j.1,j.2.2.1⟩
  · rw [h]; exact ⟨j.2.1,j.2.2.2⟩

theorem Joint.next_read (j : Joint w sx sy a c t) : old w blank (t+1) = 0 := by
  have fresh := (j.1.replacement j.2.2.1).1
  have zero : rank (pos w blank) (pos w blank (t+1)) (t+1) = 0 := by
    apply Nat.eq_zero_of_not_pos
    rw [rank_filter,List.length_pos_iff_exists_mem]
    rintro ⟨i,h⟩
    obtain ⟨lt,hit⟩ := List.mem_filter.mp h
    exact fresh ⟨i,Nat.le_of_lt_succ (List.mem_range.mp lt),beq_iff_eq.mp hit⟩
  rw [read_rank (valid_blank w) rfl,zero]
  exact Nat.zero_mod _

/-- Consecutive joint displacements must use the same order. -/
theorem Joint.follows {u v : Bool} {p q : Cell} (j : Joint w sx sy a c t)
    (ne : a ≠ c) (next : Joint w u v p q (t+1)) (diff : p ≠ q) :
    u = sx ∧ v = sy := by
  have e := (next.at_head diff).1
  rcases j.departure ne with h|h
  · exact j.2.1.only_entry (h ▸ ne : pos w blank t ≠ c) j.2.2.2 e
  · exact j.1.only_entry (h ▸ ne.symm : pos w blank t ≠ a) j.2.2.1 e

/-- A step from t to t+1 displaces two distinct sites in a single order. -/
def DoubleStep (w : Word) (t : Nat) : Prop :=
  ∃ sx sy a c, a ≠ c ∧ Joint w sx sy a c t

/-- Two consecutive joint landings force different turns. The second
uses the first letter of the word, since the first landing is new.
This in particular rules out such a pair for a constant word. -/
theorem DoubleStep.change (one : DoubleStep w t) (two : DoubleStep w (t+1)) :
    letter w (old w blank t) ≠ letter w 0 := by
  obtain ⟨x,y,z,z',ne,j⟩ := one
  obtain ⟨u,v,_,_,diff,k⟩ := two
  obtain ⟨rfl,rfl⟩ := j.follows ne k diff
  have later : 0 < t := by
    obtain ⟨i,li,hi⟩ := j.1.1
    obtain ⟨m,lm,hm⟩ := j.2.1.1
    have : i ≠ m := by rintro rfl; exact ne (hi.symm.trans hm)
    omega
  obtain ⟨e,g⟩ := j.at_head ne
  obtain ⟨f,h⟩ := k.at_head diff
  have p := (e.here_iff later rfl).mp g
  have q := (f.here_iff (by omega) rfl).mp h
  intro sameTurn
  rw [sameTurn] at p
  rw [j.next_read] at q
  have a := (axis_at w t).symm.trans (axis_clock w t)
  have b := (axis_at w (t+1)).symm.trans (axis_clock w (t+1))
  unfold forcedTurn at p q
  rw [a] at p
  rw [b] at q
  by_cases same : u = v <;> simp only [same,iff_true,iff_false] at p q <;>
    cases turn : letter w 0 <;> rw [turn] at p q <;>
    split at p <;> split at q <;> simp at p q <;> omega

/-- For two consecutive joint losses, both source counts are forced.
There is no lower bound on the clock in this statement. -/
theorem DoubleStep.counts {k : Nat} (one : DoubleStep w t) (two : DoubleStep w (t+1))
    (change : FirstChange w k) :
    rank (pos w blank) (pos w blank t) t = k ∧
      rank (pos w blank) (pos w blank (t+1)) (t+1) = 0 := by
  have turn := one.change two
  obtain ⟨_,_,_,_,ne,j⟩ := one
  obtain ⟨_,_,_,_,diff,l⟩ := two
  obtain ⟨read,cap⟩ := change.local_count (j.at_head ne).1.exposed
  have next := (change.local_count (l.at_head diff).1.exposed).1
  refine ⟨Nat.le_antisymm cap (Nat.le_of_not_lt fun lt => turn ?_),next.trans j.next_read⟩
  exact change.first _ (Nat.lt_of_le_of_lt (Nat.le_of_eq read.symm) lt)

/-- A run of joint displacements has length at most two, even if the
orders are allowed to vary and the turn word is constant. -/
theorem no_three (w : Word) (t : Nat) (one : DoubleStep w t)
    (two : DoubleStep w (t+1)) : ¬ DoubleStep w (t+2) := by
  obtain ⟨_,_,_,_,_,j⟩ := one
  intro three
  exact two.change three (congrArg (letter w) j.next_read)

/-- The same count without knowing a single visit clock. Measure
the distance from the remote site to the landing, not to the source. -/
theorem Joint.distance_count {k : Nat} (j : Joint w sx sy a c t) (ne : a ≠ c)
    (off : pos w blank t ≠ a) (change : FirstChange w k) (enough : 3 ≤ t) :
    let d := pos w blank (t+1)
    rank (pos w blank) c t =
      if distance (a.1-d.1, a.2-d.2) % 2 = 1 then k else 0 := by
  obtain ⟨i,le,hit⟩ := j.1.1
  have first := (axis_at w i).symm.trans (axis_clock w i)
  have last := (axis_at w (t+1)).symm.trans (axis_clock w (t+1))
  rw [hit] at first
  have parity : (t+1-i)%2 =
      distance (a.1-(pos w blank (t+1)).1, a.2-(pos w blank (t+1)).2) % 2 := by
    simp only [distance]
    omega
  have count := j.count ne off change enough le hit
  rw [parity] at count
  exact count

end TurmiteInterop.Itinerary.Corner
