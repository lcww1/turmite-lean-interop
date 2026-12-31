import Switch24.TwentyFourData
import TurmiteInterop.CornerCertificate

/-! The four complete Pareto frontiers at the 24 Mi checkpoint.
The data below are checked against every tile of the decoded snapshot. -/
namespace AtlasFrontier.SwitchGuard.Survey24
open TurmiteInterop TurmiteInterop.Itinerary.Corner TwentyFour
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def northeast : Marks :=
  [((454,444),3),((300,458),3),((296,504),3),((64,538),3),
   ((60,560),3)]
def southeast : Marks :=
  [((454,407),3),((452,405),3),((450,403),3),((448,399),3),
   ((446,395),3),((443,394),2),((442,349),3),((428,279),3),
   ((426,269),3),((424,267),3),((422,265),3),((420,-421),3)]
def northwest : Marks :=
  [((-445,194),3),((-443,444),3),((-437,458),3),((-431,472),3),
   ((-337,520),3),((-246,521),1),((-227,560),3)]
def southwest : Marks :=
  [((-445,-101),3),((-427,-207),3),((-417,-421),3)]

end AtlasFrontier.SwitchGuard.Survey24
