import Short2000.Screen

/-! A sparse certificate can recover the full count-period spectrum.
The argument works in every direction, including vertical drifts. -/
namespace AtlasFrontier.Short2000.Triple
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short1600.Spatial
set_option autoImplicit false

variable {w : Word} {p : Plan w blank} {g : Cell} {r : Trial}

theorem stable_gcd (a b : Nat) :
    Stable p g id a → Stable p g id b → Stable p g id (Nat.gcd a b) := by
  induction a,b using Nat.gcd.induction with
  | H0 b => simp
  | H1 a b _ ih =>
    intro left right
    rw [Nat.gcd_rec]
    exact ih (left.reduce right) left

theorem along_exact (checked : r.check = true) (obs : r.Observed p) (n : Nat) :
    Along p r.step n ↔ r.span ∣ n := by
  rw [along_iff]
  have dpos : 0 < r.span := by
    apply Classical.byContradiction
    intro h
    have eq : r.span = 0 := by omega
    exact p.moves (by rw [obs.1,eq];simp [scale])
  have full : Stable p r.step id r.span := by
    intro z
    rw [move,← obs.1]
    have key := driftKey_shift p.moves z 1
    simp only [scale,Int.natCast_one,Int.one_mul] at key
    unfold amount
    rw [key]
  constructor
  · intro ok
    apply Nat.gcd_eq_right_iff_dvd.mp
    rcases Nat.eq_or_lt_of_le (Nat.gcd_le_right n dpos) with eq | lt
    · exact eq
    exact (distinct checked obs (Nat.gcd_dvd_right n r.span) lt
      (stable_gcd n r.span ok full)).elim
  rintro ⟨k,rfl⟩
  exact full.multiple k

def Trial.measure (r : Trial) (v : Cell) (keys : List Cell) : Bool :=
  r.probes.all fun q => decide
    (keys.count (driftKey v q.site) = q.before ∧
     keys.count (driftKey v (move r.step q.offset q.site)) = q.after)

theorem measured {v : Cell} {keys : List Cell}
    (drift : p.v = v) (span : v = scale r.step r.span) (data : p.keys = keys)
    (test : r.measure v keys = true) : r.Observed p := by
  refine ⟨drift.trans span,fun q mem => ?_⟩
  simp only [amount,drift,data]
  exact of_decide_eq_true (List.all_eq_true.mp test q mem)


/-- Evidence linking one of the 85 trials to its actual blank walk. -/
structure Bound where
  trial : Trial
  word : Word
  cycle : Plan word blank
  literal : String.ofList (word.turns.map fun turn => if turn == .left then 'L' else 'R') =
    trial.rule
  listed : trial ∈ trials
  verified : trial.Observed cycle

theorem Bound.exact (e : Bound) (n : Nat) :
    Along e.cycle e.trial.step n ↔ e.trial.span ∣ n :=
  along_exact (List.all_eq_true.mp checked.2.2.2.1 e.trial e.listed) e.verified n

end AtlasFrontier.Short2000.Triple
