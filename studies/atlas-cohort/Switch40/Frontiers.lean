import Switch40.FortyData
import TurmiteInterop.CornerCertificate

/-! The four complete Pareto frontiers at the 40 Mi checkpoint.
The data below are checked against every tile of the decoded snapshot. -/
namespace AtlasFrontier.SwitchGuard.Survey40
open TurmiteInterop TurmiteInterop.Itinerary.Corner Forty
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def northeast : Marks :=
  [((501,491),3),((347,505),3),((343,551),3),((111,585),3),
   ((107,607),3)]
def southeast : Marks :=
  [((501,392),3),((499,390),3),((497,388),3),((495,386),3),
   ((493,384),3),((491,382),3),((489,372),3),((487,370),3),
   ((485,368),3),((483,364),3),((481,310),3),((471,236),3),
   ((469,226),3),((467,224),3),((465,222),3),((463,-464),3)]
def northwest : Marks :=
  [((-488,237),3),((-486,487),3),((-480,501),3),((-474,515),3),
   ((-380,563),3),((-290,567),3),((-274,607),3)]
def southwest : Marks :=
  [((-488,-144),3),((-470,-250),3),((-460,-464),3)]

end AtlasFrontier.SwitchGuard.Survey40
