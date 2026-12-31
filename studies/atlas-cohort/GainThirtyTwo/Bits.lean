import GainThirtyTwo.Projection

/-! On a valid three-bit tape phase seven is impossible. One bit
identifies a right turn. Two bits identify each of phases 3, 5, 6.
We count individual phase-bit queries on accepting inputs, with the
pose and clear region given. -/
namespace AtlasFrontier.GainThirtyTwo.Bits
open TurmiteInterop GainTwentyFour GainTwentyFour.Columns
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
attribute [local irreducible] walk

def required (z : Cell) : Nat :=
  if z.1 = -168 then 2 else
  let v := digit z
  if v = 3 ∨ v = 5 ∨ v = 6 then v else 7

def expected (z : Cell) : Nat := if z.1 = -168 then 2 else digit z

def keep (z : Cell) := (List.range 3).filter (required z).testBit

def bits := tests.flatMap fun z => (keep z).map (fun i => (z,i))

theorem size : bits.Nodup ∧ bits.length = 90 := by decide +kernel

theorem member (z : Cell) (i : Nat) :
    (z,i) ∈ bits ↔ z ∈ tests ∧ i ∈ keep z := by
  simp [bits]

def Matches (s : State) := ∀ z ∈ tests, s.symbols z &&& required z = expected z

variable {s : State}

theorem local_iff (v : Valid w s) : Matches s ↔ Digits s ∧ Right s := by
  have sampleOK : (sample.all fun z => (List.range 7).all fun q =>
      decide (q &&& required z = expected z ↔ q = digit z)) = true := by decide +kernel
  have stripeOK : (stripe.all fun z => (List.range 7).all fun q =>
      decide (q &&& required z = expected z ↔ right q)) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at sampleOK stripeOK
  constructor
  · intro h
    exact ⟨fun z hz => (sampleOK z hz _ (v z)).mp (h _ (List.mem_append_left _ hz)),
      fun z hz => (stripeOK z hz _ (v z)).mp (h _ (List.mem_append_right _ hz))⟩
  rintro ⟨a,b⟩ z hz
  rcases List.mem_append.mp hz with h|h
  · exact (sampleOK z h _ (v z)).mpr (a z h)
  exact (stripeOK z h _ (v z)).mpr (b z h)

private theorem visible (v : Valid w s) {z : Cell} (hz : z ∈ tests) :
    s.symbols z &&& required z = expected z ↔
      ∀ i ∈ keep z, (s.symbols z).testBit i = (expected z).testBit i := by
  have table : (tests.all fun y => (List.range 7).all fun q =>
      decide (q &&& required y = expected y ↔
        ((keep y).all fun i => decide (q.testBit i = (expected y).testBit i)) = true)) =
      true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at table
  exact table z hz _ (v z)

def Certifies (s : State) (xs : List (Cell × Nat)) :=
  ∀ u, Valid w u → Early u →
    (∀ p ∈ xs, (u.symbols p.1).testBit p.2 = (s.symbols p.1).testBit p.2) →
      Target (walk w u 62)

/-- For each selected bit there is a valid rejecting tape differing only
in that bit. A perturbation never changes the pose or the clear region. -/
private theorem flip (c : Candidate s) {z : Cell} (hz : z ∈ tests) {i : Nat} (hi : i ∈ keep z) :
    ∃ u, Valid w u ∧ Early u ∧ ¬ Target (walk w u 62) ∧
      ∀ p : Cell × Nat, p ≠ (z,i) →
        (u.symbols p.1).testBit p.2 = (s.symbols p.1).testBit p.2 := by
  have table : (tests.all fun y => (List.range 7).all fun q => (keep y).all fun j =>
      decide (q &&& required y = expected y →
        (q ^^^ 2^j) < 7 ∧ ((q ^^^ 2^j) &&& required y ≠ expected y))) = true :=
    by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at table
  have ok := (local_iff c.valid).mpr ((target_iff c.early c.valid).mp c.hit)
  obtain ⟨lt,fail⟩ := table z hz _ (c.valid z) i hi (ok z hz)
  let u : State := {s with symbols := fun y => if y = z then s.symbols z ^^^ 2^i else s.symbols y}
  have atZ : u.symbols z = s.symbols z ^^^ 2^i := ite_eq_left rfl
  have off (y : Cell) (ne : y ≠ z) : u.symbols y = s.symbols y := ite_eq_right ne
  have valid : Valid w u := by
    intro y
    by_cases same : y = z
    · rw [same,atZ]; exact lt
    rw [off y same]
    exact c.valid y
  have early : Early u := by
    refine ⟨c.early.head,?_⟩
    intro y hy
    have ne : y ≠ z := by
      rintro rfl
      rw [allowed y hz] at hy
      contradiction
    exact (off y ne).trans (c.early.clear y hy)
  refine ⟨u,valid,early,?_,?_⟩
  · intro hit
    have bad := (local_iff valid).mpr ((target_iff early valid).mp hit) z hz
    rw [atZ] at bad
    exact fail bad
  rintro ⟨y,j⟩ ne
  by_cases same : y = z
  · subst y
    have diff : i ≠ j := fun eq => ne (by rw [eq])
    simp [atZ,Nat.testBit_xor,diff]
  simp [off y same]

theorem necessary_and_sufficient (c : Candidate s) (xs : List (Cell × Nat)) :
    Certifies s xs ↔ bits ⊆ xs := by
  constructor
  · intro cert
    rintro ⟨z,i⟩ mem
    obtain ⟨hz,hi⟩ := (member z i).mp mem
    apply Classical.byContradiction
    intro missing
    obtain ⟨u,v,early,no,off⟩ := flip c hz hi
    exact no (cert u v early (fun p hp => off p (fun eq => missing (eq ▸ hp))))
  intro cover u v early same
  apply (target_iff early v).mpr
  apply (local_iff v).mp
  intro z hz
  apply (visible v hz).mpr
  intro i hi
  have good := (local_iff c.valid).mpr ((target_iff c.early c.valid).mp c.hit)
  exact (same (z,i) (cover ((member z i).mpr ⟨hz,hi⟩))).trans
    ((visible c.valid hz).mp (good z hz) i hi)

theorem minimum (c : Candidate s) (xs : List (Cell × Nat)) (cert : Certifies s xs) :
    90 ≤ xs.length := by
  rw [← size.2]
  exact size.1.length_le_of_subset ((necessary_and_sufficient c xs).mp cert)

end AtlasFrontier.GainThirtyTwo.Bits
