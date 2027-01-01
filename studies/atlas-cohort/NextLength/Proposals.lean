import ByLength.Pairwise

/-! The first screen recorded some unreduced counts. The same
comparison sites can be tested modulo the actual word length. -/
namespace AtlasFrontier.NextLength
open Short2000.Triple
set_option autoImplicit false

def reduce (m : Nat) (t : Trial) : Trial :=
  {t with probes := t.probes.map fun q =>
    {q with before := q.before % m, after := q.after % m}}

end AtlasFrontier.NextLength
