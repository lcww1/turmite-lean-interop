import Short2000.Observed

/-! Entry into a prepared zone supplies a blank certificate for a
measurement whose local calculation does not use the prefix. -/
namespace AtlasFrontier.Short2000.Triple
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

structure Prepared where
  trial : Trial
  word : Word
  hit : Prop
  cycle : hit → Plan word blank
  literal : String.ofList (word.turns.map fun turn => if turn == .left then 'L' else 'R') =
    trial.rule
  listed : trial ∈ trials
  verified : ∀ h : hit, trial.Observed (cycle h)

def Prepared.bind (e : Prepared) (h : e.hit) : Bound :=
  ⟨e.trial,e.word,e.cycle h,e.literal,e.listed,e.verified h⟩

theorem Prepared.exact (e : Prepared) (h : e.hit) (n : Nat) :
    Along (e.cycle h) e.trial.step n ↔ e.trial.span ∣ n :=
  (e.bind h).exact n

end AtlasFrontier.Short2000.Triple
