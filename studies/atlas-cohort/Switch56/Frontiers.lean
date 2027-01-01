import Switch56.FiftySixData
import TurmiteInterop.CornerCertificate

/-! The four complete Pareto frontiers at the 56 Mi checkpoint.
The data below are checked against every tile of the decoded snapshot. -/
namespace AtlasFrontier.SwitchGuard.Survey56
open TurmiteInterop TurmiteInterop.Itinerary.Corner FiftySix
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def northeast : Marks :=
  [((533,523),3),((379,537),3),((375,583),3),((143,617),3),
   ((139,639),3)]
def southeast : Marks :=
  [((533,360),3),((531,358),3),((529,356),3),((527,354),3),
   ((525,352),3),((523,350),3),((521,340),3),((519,338),3),
   ((517,336),3),((515,332),3),((513,278),3),((505,202),3),
   ((503,192),3),((501,190),3),((499,188),3),((497,-498),3)]
def northwest : Marks :=
  [((-522,271),3),((-520,521),3),((-514,535),3),((-508,549),3),
   ((-414,597),3),((-324,601),3),((-309,602),1),((-306,639),3)]
def southwest : Marks :=
  [((-522,-178),3),((-504,-284),3),((-494,-498),3)]

end AtlasFrontier.SwitchGuard.Survey56
