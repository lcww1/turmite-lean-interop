import Power

/-! Distinct literal spellings certified by a bit set, shared between cohorts. -/
namespace AtlasCohort
set_option autoImplicit false

def code (xs : List TurmiteLean.Rotor) : Nat :=
  xs.foldl (fun n c => 2*n + (if c == .left then 0 else 1)) 1

/-- A bit set indexed by a code of the literal spelling. Only the implication
from distinct codes to distinct words is needed. -/
def freshCodes : List Nat → Nat → Bool
  | [], _ => true
  | a::xs, seen => !seen.testBit a && freshCodes xs (seen ||| (1 <<< a))

theorem freshCodes_sound {xs : List Nat} {seen : Nat} (ok : freshCodes xs seen = true) :
    xs.Nodup ∧ ∀ a ∈ xs, seen.testBit a = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨nd,free⟩ := ih tail
    simp only [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, Bool.or_eq_false_iff, decide_eq_false_iff_not] at free
    refine ⟨List.nodup_cons.mpr ⟨fun mem => (free _ mem).2 rfl,nd⟩,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · simpa using ha
    · exact (free _ mem).1

theorem distinct_of_codes {words : List (List TurmiteLean.Rotor)}
    (ok : freshCodes (words.map code) 0 = true) : words.Nodup := by
  have nd := (freshCodes_sound ok).1
  have p := List.pairwise_map.mp nd
  exact p.imp (fun ne eq => ne (congrArg code eq))

end AtlasCohort
