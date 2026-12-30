import GapTypes.Obstacles
import GapTypes.Table

/-! Clock offsets in `bands` are relative to T. Intervals of failures
are half open. A multiplier upper bound of 0 denotes infinity. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

namespace Seven

def bands : List Diagonal.Band := [
  ⟨1,1,[(0,402),(508,806),(912,1210),(1316,1614),(1720,2018),(2124,2422),(2528,2826),(2932,3230)]⟩,
  ⟨2,2,[(0,806),(850,1614),(1720,2422),(2528,3230),(3336,3634),(3678,4036)]⟩,
  ⟨3,3,[(0,4038)]⟩,
  ⟨4,4,[(0,4038),(4082,4440)]⟩,
  ⟨5,0,[(0,4440)]⟩]

theorem multiples (hit : Arrival 75970884) (extra : Extra) (i m : Nat) (hm : 0 < m) :
    Good band.word (75970884+i) (404*m) (scale band.drift m) ↔
      Diagonal.accepts bands m i := by
  apply (solver hit extra).table (K:=11) hm
  · simp [bands,Diagonal.Band.Includes]
    omega
  · decide +kernel

end Seven

namespace Unequal

def bands : List Diagonal.Band := [
  ⟨1,1,[(0,1193),(1459,1467),(1569,2107)]⟩,
  ⟨2,2,[(0,2395),(3955,3963),(4243,4251)]⟩,
  ⟨3,3,[(0,2409),(2611,4265),(4353,5179),(5395,6331)]⟩,
  ⟨4,0,[(0,6437)]⟩]

theorem multiples (hit : Arrival 24184077) (extra : Extra) (i m : Nat) (hm : 0 < m) :
    Good band.word (24184077+i) (928*m) (scale band.drift m) ↔
      Diagonal.accepts bands m i := by
  apply (solver hit extra).table (K:=7) hm
  · simp [bands,Diagonal.Band.Includes]
    omega
  · decide +kernel

end Unequal

namespace Four

def bands : List Diagonal.Band := [
  ⟨1,1,[(0,2),(272,308),(582,618),(892,928),(1202,1238)]⟩,
  ⟨2,2,[(0,2),(154,620),(892,1240)]⟩,
  ⟨3,3,[(0,1240),(1320,1548)]⟩,
  ⟨4,4,[(0,1548),(1704,1858)]⟩,
  ⟨5,5,[(0,1858),(2442,2478),(2752,2788)]⟩,
  ⟨6,6,[(0,1860),(1940,2788),(3062,3100),(3254,3412)]⟩,
  ⟨7,7,[(0,3412),(3490,3722),(3800,4028),(4184,4340)]⟩,
  ⟨8,39,[(0,4340)]⟩,
  ⟨40,40,[(0,4340),(4494,4648)]⟩,
  ⟨41,41,[(0,4652),(4804,4960),(5232,5268)]⟩,
  ⟨42,0,[(0,5268)]⟩]

theorem multiples (hit : Arrival 43314596) (extra : Extra) (i m : Nat) (hm : 0 < m) :
    Good band.word (43314596+i) (310*m) (scale band.drift m) ↔
      Diagonal.accepts bands m i := by
  apply (solver hit extra).table (K:=17) hm
  · simp [bands,Diagonal.Band.Includes]
    omega
  · decide +kernel

end Four
end AtlasFrontier.LastFailure
