import Switch48.FortyEightData
import TurmiteInterop.CornerCertificate

/-! The four complete Pareto frontiers at the 48 Mi checkpoint.
The data below are checked against every tile of the decoded snapshot. -/
namespace AtlasFrontier.SwitchGuard.Survey48
open TurmiteInterop TurmiteInterop.Itinerary.Corner FortyEight
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def northeast : Marks :=
  [((516,506),3),((362,520),3),((358,566),3),((125,599),3),
   ((121,621),3)]
def southeast : Marks :=
  [((516,377),3),((514,375),3),((512,373),3),((510,371),3),
   ((508,369),3),((506,367),3),((504,357),3),((502,355),3),
   ((500,353),3),((498,349),3),((496,295),3),((483,224),3),
   ((481,214),3),((479,212),3),((477,210),3),((475,-476),3)]
def northwest : Marks :=
  [((-500,249),3),((-498,499),3),((-492,513),3),((-486,527),3),
   ((-392,575),3),((-302,579),3),((-288,621),3)]
def southwest : Marks :=
  [((-500,-156),3),((-482,-262),3),((-472,-476),3)]

end AtlasFrontier.SwitchGuard.Survey48
