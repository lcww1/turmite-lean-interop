module

public import TurmiteInterop.CornerLifetime
public import TurmiteInterop.CornerCertificate

/-! The first step which displaces an extreme site.
A local departure and a first entry from elsewhere have different geometry. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {w : Word} {z : Cell} {sx sy : Bool} {t k : Nat}

/-- We use the landing clock for a loss. The head at t+1 already counts. -/
theorem Extreme.loss_iff (e : Extreme sx sy (Reached w t) z) :
    ¬ Extreme sx sy (Reached w (t+1)) z ↔
    Beyond sx sy z (pos w blank (t+1)) ∧ pos w blank (t+1) ≠ z := by
  constructor
  · intro loss
    apply Classical.byContradiction
    intro no
    apply loss
    obtain ⟨j,hj,old⟩ := e.1
    refine ⟨⟨j,by omega,old⟩,?_⟩
    rintro _ ⟨i,hi,rfl⟩ b
    by_cases h : i ≤ t
    · exact e.2 _ ⟨i,h,rfl⟩ b
    obtain rfl : i = t+1 := by omega
    exact Classical.byContradiction fun ne => no ⟨b,ne⟩
  · exact fun ⟨b,ne⟩ later => ne (later.2 _ ⟨t+1,Nat.le_refl _,rfl⟩ b)

/-- A horizontal step into the column of z, strictly beyond z in y. -/
def ColumnEntry (sx sy : Bool) (z a b : Cell) :=
  orient sx a.1 = orient sx z.1 + 1 ∧ b.1 = z.1 ∧ a.2 = b.2 ∧ orient sy b.2 < orient sy z.2

/-- A vertical step into the row of z, strictly beyond z in x. -/
def RowEntry (sx sy : Bool) (z a b : Cell) :=
  orient sy a.2 = orient sy z.2 + 1 ∧ b.2 = z.2 ∧ a.1 = b.1 ∧ orient sx b.1 < orient sx z.1

private theorem crossing {a : Cell} (h : Side) (prior : ¬ Beyond sx sy z a) :
    (Beyond sx sy z (neighbour a h) ∧ neighbour a h ≠ z) ↔
    ColumnEntry sx sy z a (neighbour a h) ∨ RowEntry sx sy z a (neighbour a h) := by
  cases sx <;> cases sy <;> cases h <;>
    simp [Beyond,orient,neighbour,ColumnEntry,RowEntry,Prod.ext_iff] at * <;> omega

theorem Extreme.away_iff (e : Extreme sx sy (Reached w t) z) (off : pos w blank t ≠ z) :
    ¬ Extreme sx sy (Reached w (t+1)) z ↔
    ColumnEntry sx sy z (pos w blank t) (pos w blank (t+1)) ∨
    RowEntry sx sy z (pos w blank t) (pos w blank (t+1)) := by
  rw [e.loss_iff,next_pos]
  exact crossing _ fun b => off (e.2 _ ⟨t,Nat.le_refl _,rfl⟩ b)

private theorem legal_turn {a : Cell} {h : Side} {r : Rotor}
    (arrive : neighbour a h = z) (par : axis h = (z.1+z.2)%2)
    (prior : ¬ Beyond sx sy z a) :
    (Beyond sx sy z (neighbour z (Parity.turn r h)) ∧ neighbour z (Parity.turn r h) ≠ z)
      ↔ r ≠ forcedTurn sx sy z := by
  subst z
  cases sx <;> cases sy <;> cases h <;> cases r <;>
    simp [Beyond,orient,neighbour,axis,Parity.turn,Parity.turnLeft,Parity.turnRight,
      forcedTurn,Prod.ext_iff] at * <;> omega

/-- Test the actual outgoing turn, including a first arrival. Exclude
time zero where the incoming neighbour need not have been visited. -/
theorem Extreme.here_iff (e : Extreme sx sy (Reached w t) z) (later : 0 < t)
    (here : pos w blank t = z) :
    ¬ Extreme sx sy (Reached w (t+1)) z ↔ letter w (old w blank t) ≠ forcedTurn sx sy z := by
  cases t with
  | zero => omega
  | succ i =>
    have step := (next_pos w blank i).symm.trans here
    have prior : ¬ Beyond sx sy z (pos w blank i) := by
      intro b
      have same := e.2 _ ⟨i,by omega,rfl⟩ b
      rw [same] at step
      cases d : dir w blank (i+1) <;> simp [d,neighbour,Prod.ext_iff] at step <;> omega
    rw [e.loss_iff,next_pos w blank (i+1),next_dir w blank (i+1),here]
    exact legal_turn step (by rw [axis_at,here]) prior

/-- On returning to a still extreme site after a previous departure,
exactly the first change of letter kills it. -/
theorem FirstChange.return_iff (c : FirstChange w k) (e : Extreme sx sy (Reached w t) z)
    (here : pos w blank t = z) (earlier : ∃ i, i < t ∧ pos w blank i = z)
    (enough : 3 ≤ t) :
    ¬ Extreme sx sy (Reached w (t+1)) z ↔ rank (pos w blank) z t = k := by
  have turn : letter w 0 = forcedTurn sx sy z := by
    obtain ⟨i,hi,hit⟩ := earlier
    exact Classical.byContradiction fun bad => (new_head enough e bad).2 i hi hit
  obtain ⟨same,cap⟩ := c.local_count e.exposed
  have read : old w blank t = rank (pos w blank) z t := by
    change ink w blank t (pos w blank t) = _
    rw [here,← same]
  rw [e.here_iff (by omega) here,read,← turn]
  constructor
  · intro diff
    exact Nat.le_antisymm cap (Nat.le_of_not_lt fun h => diff (c.first _ h))
  · intro h
    rw [h]
    exact Ne.symm c.change

/-- The arrival axis agrees with the parity of the landing clock. -/
theorem axis_clock (w : Word) (t : Nat) : axis (dir w blank t) = (t : Int) % 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [next_dir]
    cases h : dir w blank t <;> cases letter w (old w blank t) <;>
      simp only [h,axis,Parity.turn,Parity.turnLeft,Parity.turnRight] at ih ⊢ <;> omega

/-- Even landings cross a row and odd landings cross a column,
whenever a loss occurs without a departure from that site. -/
theorem Extreme.parity (e : Extreme sx sy (Reached w t) z) (off : pos w blank t ≠ z)
    (loss : ¬ Extreme sx sy (Reached w (t+1)) z) :
    (ColumnEntry sx sy z (pos w blank t) (pos w blank (t+1)) ∧ (t+1)%2 = 1) ∨
    (RowEntry sx sy z (pos w blank t) (pos w blank (t+1)) ∧ (t+1)%2 = 0) := by
  have time := axis_clock w (t+1)
  rcases (e.away_iff off).mp loss with col|row
  · refine Or.inl ⟨col,?_⟩
    rw [next_pos] at col
    cases h : dir w blank (t+1) <;>
      simp [axis,h,ColumnEntry,neighbour] at time col <;> omega
  · refine Or.inr ⟨row,?_⟩
    rw [next_pos] at row
    cases h : dir w blank (t+1) <;>
      simp [axis,h,RowEntry,neighbour] at time row <;> omega

/-- At most one site other than the departure can be displaced in a
given order by a single landing. Two such sites would be comparable. -/
theorem Extreme.unique_remote {y : Cell}
    (a : Extreme sx sy (Reached w t) z) (b : Extreme sx sy (Reached w t) y)
    (az : pos w blank t ≠ z) (by' : pos w blank t ≠ y)
    (lostA : ¬ Extreme sx sy (Reached w (t+1)) z)
    (lostB : ¬ Extreme sx sy (Reached w (t+1)) y) : y = z := by
  have tied : y.1 = z.1 ∨ y.2 = z.2 := by
    rcases a.parity az lostA with ⟨x,h⟩|⟨x,h⟩ <;>
      rcases b.parity by' lostB with ⟨u,l⟩|⟨u,l⟩
    · exact Or.inl (u.2.1.symm.trans x.2.1)
    · omega
    · omega
    · exact Or.inr (u.2.1.symm.trans x.2.1)
  have cmp : Beyond sx sy z y ∨ Beyond sx sy y z := by
    rcases tied with h|h <;> unfold Beyond <;> rw [h] <;> omega
  exact cmp.elim (a.2 y b.1) (fun d => (b.2 z a.1 d).symm)

end TurmiteInterop.Itinerary.Corner
