import GapReturn.Classification
import GapReturn.Remote
import GapReturn.Marks
import GapReturn.FourExterior

/-! # When gaps return

In `AtlasFrontier.LastFailure`, the theorems `GapReturn.unbounded_return`
and `GapReturn.all_rectangles` classify a family of seeded primitive LLR walks.
The general lemmas `GapReturn.uncovered`, `GapReturn.direct` and
`GapReturn.exterior` compare boxes on an observation-translation tail.

For the Atlas rule, `Four.exterior` gives the exact additional blankness
test at every multiplier from cycle four. The theorems `Four.gap40`,
`Four.gap41first` and `Four.gap41second` localize the obstruction further
when the neighbouring starts succeed.

See GAP-RETURN.md for the hypotheses and reproduction commands. -/
