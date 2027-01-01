import Short62.Diagnostics
import Short1600.LLRRRLRRRLRLLL
import Short1600.LLLRLLLLRRRLL
import Short1600.LLLRRLRLLRRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1600
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRRRLRLLL
def result : Record :=
  Short350.Pieces.record evidence .north seg1324433 seg1324434 rfl
end LLRRRLRRRLRLLL

namespace LLLRLLLLRRRLL
def result : Record :=
  record (xs := path) proved .north seg1357167 seg1357168 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLLLRRRLL

namespace LLLRRLRLLRRRL
def result : Record :=
  Short350.Pieces.record evidence .north seg1364319 seg1364320 rfl
end LLLRRLRLLRRRL

def block2 : List Record := [
  LLRRRLRRRLRLLL.result,
  LLLRLLLLRRRLL.result,
  LLLRRLRLLRRRL.result]

end AtlasFrontier.Short1600
