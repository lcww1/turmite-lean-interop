module

public import TurmiteInterop.VisitResidues

/-!
# Certifying a least spatial period from unequal residues

The full drift groups a finite list of departures into classes. A spatial
period preserves their exact counts. Modular comparisons can rule out every
smaller period without computing the exact counts. No translation of the
underlying trajectory is required for this finite statement.
-/
@[expose] public section
namespace TurmiteInterop.Itinerary.Residue
set_option autoImplicit false

/-- Subtract in the residue ring even when the sum has decreased.
Use a positive base, as ensured by the nonempty word in `from_boards`. -/
def net (base before after : Nat) := (base - before % base + after) % base

theorem difference {m n k x : Nat} (hk : 0 < k) (h : n % k = (m+x) % k) :
    x % k = net k m n := by
  have eq := Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt m hk))
  calc
    x % k = (k+x) % k := by simp
    _ = (k - m%k + (m%k+x)) % k := by rw [← Nat.add_assoc,eq]
    _ = _ := by rw [net,← Nat.add_mod_mod,Nat.mod_add_mod,← h,Nat.add_mod_mod]

/-- Count the list with multiplicity, using the entire displacement. -/
def visits (xs : List Cell) (v z : Cell) := (xs.map (driftKey v)).count (driftKey v z)

theorem from_boards {w : Word} {s : State} {N n : Nat} {v z : Cell} {sites : List Cell}
    (nd : sites.Nodup)
    (cover : ∀ i < n, pos w s (N+i) ∈ sites ↔
        driftKey v (pos w s (N+i)) = driftKey v z) :
    visits (block (pos w s) N n) v z % w.turns.length =
    net w.turns.length (total w s N sites) (total w s (N+n) sites) :=
  difference (List.length_pos_iff.mpr w.nonempty) (grouped nd cover)

/-- A shift by n copies of g leaves the entire function unchanged. -/
def Preserves (f : Cell → Nat) (g : Cell) (n : Nat) :=
  ∀ z, f z = f (shift (scale g n) z)

variable {f : Cell → Nat} {g : Cell} {m n : Nat}

private theorem move_add (g : Cell) (a b : Nat) (z : Cell) :
    shift (scale g b) (shift (scale g a) z) = shift (scale g (a+b)) z := by
  simp only [scale,shift,Int.natCast_add,Int.add_mul,Prod.mk.injEq]
  omega

theorem Preserves.multiple (p : Preserves f g m) (k : Nat) : Preserves f g (m*k) := by
  intro z
  induction k with
  | zero => simp [shift,scale]
  | succ k ih =>
    rw [Nat.mul_succ,← move_add]
    exact ih.trans (p _)

theorem Preserves.reduce (p : Preserves f g m) (q : Preserves f g n) :
    Preserves f g (n%m) := by
  intro z
  have e := p.multiple (n/m) (shift (scale g (n%m)) z)
  rw [move_add,Nat.mod_add_div] at e
  exact (q _).trans e.symm

theorem Preserves.gcd (p : Preserves f g m) (q : Preserves f g n) :
    Preserves f g (Nat.gcd m n) := by
  induction m,n using Nat.gcd.induction with
  | H0 b => simpa using q
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    exact ih (p.reduce q) p

/-- A single test shift can exclude several divisors. For every proper
divisor t, exhibit a multiple k of t that changes a residue somewhere.
The conclusion concerns the full integer function along g. The test modulus can vary. -/
theorem least {d : Nat} (pos : 0 < d) (full : Preserves f g d)
    (tests : ∀ t, 0 < t → t ∣ d → t < d → ∃ k z b, t ∣ k ∧
      f z % b ≠ f (shift (scale g k) z) % b) (n : Nat) :
    Preserves f g n ↔ d ∣ n := by
  constructor
  · intro h
    apply Nat.gcd_eq_right_iff_dvd.mp
    rcases Nat.eq_or_lt_of_le (Nat.gcd_le_right n pos) with eq | lt
    · exact eq
    have dvd := Nat.gcd_dvd_right n d
    obtain ⟨_,z,b,⟨k,rfl⟩,ne⟩ := tests _ (Nat.pos_of_dvd_of_pos dvd pos) dvd lt
    exact (ne (congrArg (· % b) ((h.gcd full).multiple k z))).elim
  rintro ⟨k,rfl⟩
  exact full.multiple k

/-- For any departure list the full drift is automatically a period.
After `from_boards`, only comparisons at the selected sites are needed. -/
theorem count_period {v : Cell} {d : Nat} {xs : List Cell}
    (disp : scale g d = v) (moves : v ≠ (0,0))
    (tests : ∀ t, 0 < t → t ∣ d → t < d → ∃ k z b, t ∣ k ∧
      visits xs v z % b ≠ visits xs v (shift (scale g k) z) % b)
    (n : Nat) : Preserves (visits xs v) g n ↔ d ∣ n := by
  refine least (Nat.pos_of_ne_zero (fun eq => moves (by rw [← disp,eq];simp [scale]))) ?_ tests n
  intro z
  have key := driftKey_shift moves z 1
  rw [show scale v 1 = v by simp [scale]] at key
  unfold visits
  rw [disp,key]

end TurmiteInterop.Itinerary.Residue
