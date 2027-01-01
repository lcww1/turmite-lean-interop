import Short2000.SampleBound

/-! Extend the count test by supplying more verified blank plans.
A later study need not regenerate the original screen. -/
namespace AtlasFrontier.Short2500
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short1600.Spatial
open Short2000.Triple
set_option autoImplicit false

/-- A binding checks the full literal word, physical drift, primitive
direction and span. It does not require the plans to start at the same clock. -/
def matchesPlan (r : Short16.Entry) (e : Bound) : Bool :=
  let v := r.c.drift
  decide ((ant r.c.band).turns = e.word.turns ∧ v = e.cycle.v ∧
    direction v = e.trial.step ∧ span v = e.trial.span)

/-- The original test already knows the 26 count proofs and two endpoint
obstructions. A new proof may be matched in any order. -/
def supported (extra : List Bound) (r : Short16.Entry) : Bool :=
  let v := r.c.drift
  let g := direction v
  test r || (decide (Nat.gcd g.1.natAbs g.2.natAbs = 1 ∧ scale g (span v) = v) &&
    extra.any (matchesPlan r))

private theorem word_eq {u v : Word} (eq : u.turns = v.turns) : u = v := by
  cases u
  cases v
  cases eq
  rfl

variable {extra : List Bound} {r : Short16.Entry} {a b c : Nat}

theorem bound_counts {e : Bound} (ok : matchesPlan r e = true)
    (h : Levels (plan r) (direction r.c.drift) a b c) :
    a = span r.c.drift := by
  obtain ⟨w,v,g,d⟩ := of_decide_eq_true ok
  have law (n : Nat) : a ∣ n ↔ span r.c.drift ∣ n := by
    rw [← h.counts n, d, ← e.exact n, g]
    unfold Along
    change (∀ z, ∃ K : Nat, ∀ k ≥ K, ∀ j,
      Seen (ant r.c.band) (shift (scale r.c.drift k) z) j ↔
      Seen (ant r.c.band) (shift (scale r.c.drift k) (move e.trial.step n z)) j) ↔ _
    rw [v,word_eq w]
  exact Nat.dvd_antisymm ((law _).mpr (Nat.dvd_refl _)) ((law _).mp (Nat.dvd_refl _))

theorem exclude (ok : supported extra r = true)
    (h : Levels (plan r) (direction r.c.drift) a b c)
    (s : a < span r.c.drift) (t : b < a) (u : c < b) : False := by
  rcases Bool.or_eq_true_iff.mp ok with prior | added
  · exact Short2000.Triple.no_three r prior (levels_iff.mp h) s t u
  obtain ⟨e,_,eq⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp added).2
  exact (Nat.ne_of_lt s) (bound_counts eq h)

theorem spectrum_of_supported (ok : supported extra r = true) :
    let v := r.c.drift
    let d := span v
    let g := direction v
    Nat.gcd g.1.natAbs g.2.natAbs = 1 ∧ scale g d = v ∧
    (∀ n, 0 < n → (Ordered (ant r.c.band) g n ↔ d ∣ n)) ∧
    ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ Levels (plan r) g a b c ∧
      (c ∣ b ∧ b ∣ a ∧ a ∣ d) ∧ (a = d ∨ b = a ∨ c = b) := by
  rcases Bool.or_eq_true_iff.mp ok with prior | added
  · exact screen_sound r prior
  obtain ⟨geom,yes⟩ := Bool.and_eq_true_iff.mp added
  obtain ⟨e,_,eq⟩ := List.any_eq_true.mp yes
  have disp : scale (direction r.c.drift) (span r.c.drift) = (plan r).v :=
    (of_decide_eq_true geom).2
  obtain ⟨a,b,c,pa,pb,pc,q⟩ := spectra disp
  have h := levels_iff.mpr q
  exact ⟨(of_decide_eq_true geom).1,disp,ordered (plan r) disp,
    a,b,c,pa,pb,pc,h,q.chain disp,Or.inl (bound_counts eq h)⟩

end AtlasFrontier.Short2500
