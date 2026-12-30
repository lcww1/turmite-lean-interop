import GapTypes.Check
import GapTypes.Starts

/-! An exact solver for each proposed entrance, assuming the additional
field information in `Extra` for the larger rectangles. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

namespace Seven

def axis : Diagonal := ⟨false,true,2,38,473,-428,false,0,0⟩
def marks : List Cell := [
  (-50,474),(-51,475),(-56,476),(-57,477),(-60,486),(-64,488),
  (-65,489),(-68,490),(-71,491)]
def Extra := axis.Exterior band.word 75970884 broad marks

theorem solver (hit : Arrival 75970884) (extra : Extra) :
    axis.Solver band.word 75970884 402 404 marks plan := by
  obtain ⟨walk,inv,tr⟩ := evidence hit
  have base : axis.Tail band.word 75970884 (75970884+402) 404 := by
    apply Diagonal.certified (a:=axis) (wait:=402) inv walk tr (by decide) (by decide)
      (by decide) extra _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Panel.Inside,Diagonal.d,broad,shift,
      Bool.false_eq_true,ite_false,ite_true] at *
    omega
  apply Diagonal.compile (B:=broad) (spectrum hit) base extra.toBoundary walk _ (by decide +kernel)
  intro t h
  change Possible band.word t at h
  rw [any_lag hit] at h
  omega

end Seven

namespace Four

def axis : Diagonal := ⟨true,false,3,-89,281,-364,false,0,0⟩
def marks : List Cell := [
  (-75,-283),(-74,-284),(-69,-285),(-68,-290),(-65,-291),(-61,-293),
  (-54,-296),(-47,-297),(-46,-300),(-44,-302),(-41,-305),(-37,-307),
  (-35,-309),(-34,-310),(-33,-313),(-28,-316),(-25,-317),(-22,-318),
  (-21,-321),(81,-323),(83,-325),(87,-327),(91,-329)]
def Extra := axis.Exterior band.word 43314596 broad marks

theorem solver (hit : Arrival 43314596) (extra : Extra) :
    axis.Solver band.word 43314596 2 310 marks plan := by
  obtain ⟨walk,inv,tr⟩ := evidence hit
  have base : axis.Tail band.word 43314596 (43314596+2) 310 := by
    apply Diagonal.certified (a:=axis) (wait:=2) inv walk tr (by decide) (by decide)
      (by decide) extra _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Panel.Inside,Diagonal.d,broad,shift,
      Bool.false_eq_true,ite_false,ite_true] at *
    omega
  apply Diagonal.compile (B:=broad) (spectrum hit) base extra.toBoundary walk _ (by decide +kernel)
  intro t h
  change Possible band.word t at h
  rw [starts hit] at h
  omega

end Four

namespace Unequal

def axis : Diagonal := ⟨false,false,6,46,251,-193,false,0,0⟩
def marks : List Cell := [
  (-64,-251),(-65,-254),(-66,-255),(-72,-257),(-77,-258),(-84,-259),
  (-86,-267),(-88,-269),(-91,-270),(-95,-274),(-96,-275),(-102,-281),
  (-103,-282),(-106,-283),(-113,-284)]
def Extra := axis.Exterior band.word 24184077 broad marks

theorem solver (hit : Arrival 24184077) (extra : Extra) :
    axis.Solver band.word 24184077 1193 928 marks plan := by
  obtain ⟨walk,inv,tr⟩ := evidence hit
  have base : axis.Tail band.word 24184077 (24184077+1193) 928 := by
    apply Diagonal.certified (a:=axis) (wait:=1193) inv walk tr (by decide) (by decide)
      (by decide) extra _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,Panel.Inside,Diagonal.d,broad,shift,
      Bool.false_eq_true,ite_false] at *
    omega
  apply Diagonal.compile (B:=broad) (spectrum hit) base extra.toBoundary walk _ (by decide +kernel)
  intro t h
  change Possible band.word t at h
  rw [starts hit] at h
  omega

end Unequal
end AtlasFrontier.LastFailure
