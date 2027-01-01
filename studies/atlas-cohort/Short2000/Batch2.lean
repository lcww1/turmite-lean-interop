import Short62.Diagnostics
import Short2000.LRLRLRRRLLRLR
import Short2000.LLRRLRLLLLLRLLR
import Short2000.LRLLLRLRRLLLLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRLRRRLLRLR
def result : Record :=
  Short350.Pieces.record evidence .south seg1672619 seg1672620 rfl
end LRLRLRRRLLRLR

namespace LLRRLRLLLLLRLLR
def result : Record :=
  Short350.Pieces.record evidence .north seg1686121 seg1686122 rfl
end LLRRLRLLLLLRLLR

namespace LRLLLRLRRLLLLRR
def result : Record :=
  Short350.Pieces.record evidence .south seg1689991 seg1689992 rfl
end LRLLLRLRRLLLLRR

def block2 : List Record := [
  LRLRLRRRLLRLR.result,
  LLRRLRLLLLLRLLR.result,
  LRLLLRLRRLLLLRR.result]

end AtlasFrontier.Short2000
