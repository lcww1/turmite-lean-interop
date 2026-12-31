import Switch16.SixteenthData
import TurmiteInterop.CornerCertificate

/-! The four complete Pareto frontiers at the 16 Mi checkpoint.
The data below are checked against every tile of the decoded snapshot. -/
namespace AtlasFrontier.SwitchGuard.Boundary
open TurmiteInterop TurmiteInterop.Itinerary.Corner Sixteenth
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def northeast : Marks :=
  [((379,369),3),((225,383),3),((221,429),3),((-11,463),3),((-15,485),3)]
def southeast : Marks :=
  [((379,348),3),((377,342),3),((376,341),2),((375,332),3),((373,322),3),
   ((371,320),3),((369,318),3),((367,-368),3)]
def northwest : Marks :=
  [((-402,151),3),((-400,401),3),((-394,415),3),((-388,429),3),((-294,477),3),((-152,485),3)]
def southwest : Marks :=
  [((-402,-58),3),((-384,-164),3),((-364,-368),3)]

end AtlasFrontier.SwitchGuard.Boundary
