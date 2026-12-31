import Switch32.ThirtyTwoData
import TurmiteInterop.CornerCertificate

/-! The four complete Pareto frontiers at the 32 Mi checkpoint.
The data below are checked against every tile of the decoded snapshot. -/
namespace AtlasFrontier.SwitchGuard.Survey32
open TurmiteInterop TurmiteInterop.Itinerary.Corner ThirtyTwo
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def northeast : Marks :=
  [((476,466),3),((322,480),3),((318,526),3),((86,560),3),
   ((82,582),3)]
def southeast : Marks :=
  [((476,417),3),((474,415),3),((472,413),3),((470,411),3),
   ((468,409),3),((466,407),3),((464,397),3),((462,395),3),
   ((460,393),3),((458,389),3),((456,335),3),((448,259),3),
   ((446,249),3),((444,247),3),((442,245),3),((440,-441),3)]
def northwest : Marks :=
  [((-465,214),3),((-463,464),3),((-457,478),3),((-451,492),3),
   ((-357,540),3),((-265,542),3),((-264,543),2),((-249,582),3)]
def southwest : Marks :=
  [((-465,-121),3),((-447,-227),3),((-437,-441),3)]

end AtlasFrontier.SwitchGuard.Survey32
