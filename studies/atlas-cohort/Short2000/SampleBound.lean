import Short2000.Axis
import Short2000.Bound
import Short16.Entry

/-! Bind the obstruction to each actual walk, even for vertical drift.
Use the full-displacement quotient for all three site features. -/
namespace AtlasFrontier.Short2000.Triple
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short1600.Spatial
set_option autoImplicit false

def direction (v : Cell) : Cell := (v.1 / (span v : Int),v.2 / (span v : Int))

def plan (r : Short16.Entry) : Plan (ant r.c.band) blank :=
  ⟨r.c.obs,r.c.lag,r.c.drift,valid_blank _,r.positive,r.moves,
    r.classified.translates,r.classified.least.2⟩

variable {w : Word} {p : Plan w blank} {g : Cell} {a b c d : Nat}

/-- The test compares literal words and full displacements to the
proved plans. Matching a printed name alone would be insufficient. -/
def supports (w : Word) (v : Cell) : Bool :=
  (direct.any fun e => decide (w.turns = e.word.turns ∧ v = e.cycle.v ∧
    direction v = e.trial.step ∧ span v = e.trial.span)) ||
  decide (w.turns = LLLLLRRRRRRRLL.word.turns ∧ v = (-60,60)) ||
  decide (w.turns = LLLLLLLRRRRRRRL.word.turns ∧ v = (-30,-30))

def test (r : Short16.Entry) : Bool :=
  let v := r.c.drift
  let g := direction v
  decide (Nat.gcd g.1.natAbs g.2.natAbs = 1 ∧ scale g (span v) = v) &&
    (small (span v) || supports (ant r.c.band) v)

private theorem words {u v : Word} (eq : u.turns = v.turns) : u = v := by
  cases u
  cases v
  cases eq
  rfl

private theorem measured_excludes (h : Quotient p (direction p.v) a b c)
    (positive : 0 < a) (e : Bound) (same : w.turns = e.word.turns) (v : p.v = e.cycle.v)
    (g : direction p.v = e.trial.step) (d : span p.v = e.trial.span) :
    ¬ a < span p.v := by
  intro low
  have per : Along p (direction p.v) a :=
    (along_iff p _ _).mpr ((h.counts a).mpr (Nat.dvd_refl _))
  have visits : Along e.cycle e.trial.step a := by
    rw [g] at per
    unfold Along at per ⊢
    rw [v,words same] at per
    exact per
  have div := (e.exact a).mp visits
  rw [← d] at div
  exact (Nat.not_le_of_lt low) (Nat.le_of_dvd positive div)

/-- None of the three alternatives requires a proposed numerical value
for a, b or c. In particular a failed first reduction works on either axis. -/
theorem no_three (r : Short16.Entry) (ok : test r = true)
    (h : Quotient (plan r) (direction r.c.drift) a b c)
    (s : a < span r.c.drift) (t : b < a) (u : c < b) : False := by
  obtain ⟨geometry,checks⟩ := Bool.and_eq_true_iff.mp ok
  have disp := (of_decide_eq_true geometry).2
  rcases Bool.or_eq_true_iff.mp checks with quick | cert
  · have chain := h.chain (d:=span r.c.drift) disp
    have pos := Nat.pos_of_dvd_of_pos
      (Nat.dvd_trans chain.1 (Nat.dvd_trans chain.2.1 chain.2.2))
      (show 0 < span r.c.drift by omega)
    exact small_chain quick pos chain s t u
  have finish (down : Down r.c.drift (direction r.c.drift))
      (excluded : Excluded (ant r.c.band) (direction r.c.drift) (span r.c.drift)) : False := by
    exact excluded a b c (stages_of_periods (plan r) disp down
      (least_of_counts down h.counts h.phases h.sites)) s t u
  rcases Bool.or_eq_true_iff.mp cert with first | last
  · rcases Bool.or_eq_true_iff.mp first with observed | diagonal
    · obtain ⟨e,_,match_e⟩ := List.any_eq_true.mp observed
      obtain ⟨word,v,g,d⟩ := of_decide_eq_true match_e
      exact measured_excludes h (by omega) e word v g d s
    obtain ⟨word,v⟩ := of_decide_eq_true diagonal
    apply finish
    · rw [v];unfold Down;decide
    rw [v,words word]
    exact LLLLLRRRRRRRLL.excluded
  obtain ⟨word,v⟩ := of_decide_eq_true last
  apply finish
  · rw [v];unfold Down;decide
  rw [v,words word]
  exact LLLLLLLRRRRRRRL.excluded

/-- There are three positive least site periods, and at least one of
the three successive comparisons is an equality. -/
theorem screen_sound (r : Short16.Entry) (ok : test r = true) :
    let v := r.c.drift
    let d := span v
    let g := direction v
    Nat.gcd g.1.natAbs g.2.natAbs = 1 ∧ scale g d = v ∧
    (∀ n, 0 < n → (Ordered (ant r.c.band) g n ↔ d ∣ n)) ∧
    ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ Levels (plan r) g a b c ∧
      (c ∣ b ∧ b ∣ a ∧ a ∣ d) ∧ (a = d ∨ b = a ∨ c = b) := by
  have geom := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have disp : scale (direction r.c.drift) (span r.c.drift) = (plan r).v := geom.2
  obtain ⟨a,b,c,pa,pb,pc,levels⟩ := spectra disp
  have chain := levels.chain disp
  refine ⟨geom.1,geom.2,ordered (plan r) disp,a,b,c,pa,pb,pc,
    levels_iff.mpr levels,chain,?_⟩
  have dpos : 0 < span r.c.drift := by
    apply Classical.byContradiction
    intro h
    have zero : span r.c.drift = 0 := by omega
    exact (plan r).moves (by rw [← disp,zero];simp [scale])
  have := Nat.le_of_dvd dpos chain.2.2
  have := Nat.le_of_dvd pa chain.2.1
  have := Nat.le_of_dvd pb chain.1
  apply Classical.byContradiction
  intro none
  exact no_three r ok levels (by omega) (by omega) (by omega)

end AtlasFrontier.Short2000.Triple
