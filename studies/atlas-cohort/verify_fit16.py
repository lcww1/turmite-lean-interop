"""Combine the support calculation at 16,777,216 with the general encoding theorem."""
from verify_frontier import HERE, check_axioms, run

TEST = '''open TurmiteInterop AtlasFrontier
example : ∃ a, Mega16.finish = SparseReplay.decode ⟨-172,-151,320,312,4⟩ a :=
  Balance.Sixteen.minimum.1
example : ¬ ∃ a, Mega16.finish = SparseReplay.decode ⟨-172,-151,320,311,4⟩ a := by
  rw [Balance.Sixteen.possible]
  decide
example : ¬ ∃ a, Mega16.finish = SparseReplay.decode ⟨-172,-152,320,320,3⟩ a := by
  rw [Balance.Sixteen.possible]
  decide
example : ¬ ∃ a, Mega16.finish = SparseReplay.decode ⟨-172,-152,320,312,4⟩ a := by
  rw [Balance.Sixteen.possible]
  decide
'''

if __name__=='__main__':
    run(HERE,'lake','build','Balance.Sixteen')
    check_axioms(HERE,['Balance.Sixteen'],
                 ['AtlasFrontier.Balance.Sixteen.'+x for x in ('witness','possible','minimum')],TEST)
    run(HERE,'lake','env','leanchecker','--verbose','Balance.Sixteen')
