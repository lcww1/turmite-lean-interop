import GapTypes.Check
import Return92.Local

/-! An exact solver for each proposed entrance, assuming the additional
field information in `Extra` for the larger rectangles. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

namespace Return92

/-- X=-2y, Y=-x. Both increase by four on physical drift (-4,-2). -/
def axis : Diagonal := ⟨false,false,2,-346,288,-608,true,1,0⟩
def marks : List Cell := [
  (-292,-5),(-304,-7),(-306,-9),(-307,-28),(-311,-30),(-312,-33),
  (-313,-38),(-315,-220),(-316,-229)]
def Extra := axis.Exterior band.word 32941419 broad marks

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

theorem starts (hit : Arrival 32941419) (S : Nat) :
    Possible band.word S ↔ 32941479 ≤ S := by
  rw [(spectrum hit).query (schedule hit)]
  simp [accepts,rows]
  omega

theorem solver (hit : Arrival 32941419) (extra : Extra) :
    axis.Solver band.word 32941419 60 668 marks plan := by
  obtain ⟨walk,inv,tr⟩ := evidence hit
  have base : axis.Tail band.word 32941419 (32941419+60) 668 := by
    apply Diagonal.certified (a:=axis) (wait:=60) inv walk tr (by decide) (by decide)
      (by decide) extra _ (by decide +kernel)
    intro z q h
    change -346 ≤ -z.2 * 2 ∧ 288 ≤ -z.1 * 1 at q
    change broad.Inside (shift (-4,-2) 1 z) at h
    simp [Panel.Inside,broad,shift] at h ⊢
    omega
  apply Diagonal.compile (B:=broad) (spectrum hit) base extra.toBoundary walk _ (by decide +kernel)
  intro t h
  exact (starts hit t).mp h

def bands : List Diagonal.Band := [
  ⟨1,78,[(0,60)]⟩,
  ⟨79,79,[(0,60),(2812,2922)]⟩,
  ⟨80,80,[(0,60),(2144,3394)]⟩,
  ⟨81,81,[(0,60),(808,918),(1476,3394)]⟩,
  ⟨82,82,[(0,60),(140,3394)]⟩,
  ⟨83,88,[(0,3394)]⟩,
  ⟨89,89,[(0,3400),(3750,4068)]⟩,
  ⟨90,90,[(0,4068),(4148,4258)]⟩,
  ⟨91,92,[(0,4258)]⟩,
  ⟨93,182,[(0,4260)]⟩,
  ⟨183,183,[(0,4260),(4418,4736)]⟩,
  ⟨184,186,[(0,4736)]⟩,
  ⟨187,187,[(0,4736),(4816,4926)]⟩,
  ⟨188,0,[(0,4926)]⟩]

theorem cover (m : Nat) (hm : 0 < m) : ∃ b ∈ bands, b.Includes m := by
  simp [bands,Diagonal.Band.Includes]
  omega

theorem checked : (bands.all fun b => b.check axis marks plan 668 60 8) = true :=
  by decide +kernel

theorem multiples (hit : Arrival 32941419) (extra : Extra) (i m : Nat) (hm : 0 < m) :
    Good band.word (32941419+i) (668*m) (TurmiteInterop.Itinerary.scale band.drift m) ↔
      Diagonal.accepts bands m i := by
  exact (solver hit extra).table hm (cover m hm) checked i

end Return92
end AtlasFrontier.LastFailure
