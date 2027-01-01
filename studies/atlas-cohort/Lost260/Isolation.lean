import Lost260.Geometry

/-! Adjacent ranges have no shared cell even before adding the waits. -/
namespace AtlasFrontier.LastFailure.Lost260
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Interruptions
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
set_option Elab.async false
attribute [local irreducible] orbit

variable {T i : Nat} {z : Cell}

theorem isolated (c : ArrivalWithMarks T) (h : Direct i) (all : Common T i z) :
    Window i := by
  have edges {m : Nat} (mem : m ∈ live i) := bound c h all mem
  have e18 (g : 955 ≤ i ∧ i < 959 ∨ 1219 ≤ i ∧ i < 1223 ∨ 1483 ≤ i ∧ i < 1751) :
      Region (highAt i) (lowAt i) 18 z := by
    apply edges
    apply (listed _ _).mpr
    refine ⟨by decide,?_⟩
    change contains [(955,959),(1219,1223),(1483,1751),(2275,3605),(3859,5453),(6235,6503)] _ = true
    simp [contains];omega
  rcases h with h|h
  · have mem : 15 ∈ live i := by
      refine (listed _ _).mpr ⟨by decide,?_⟩
      change contains [(955,1487),(3331,3599),(4915,5447)] i = true
      simp [contains];omega
    obtain ⟨a,ax,ay,ab⟩ := edges mem
    unfold Limits at ab
    by_cases late : 1223 ≤ i
    · have six : 16 ∈ live i := by
        refine (listed _ _).mpr ⟨by decide,?_⟩
        change contains [(427,1229),(2803,2807),(3067,3605),(4387,4391),(4651,5453)] _ = true
        simp [contains];omega
      obtain ⟨b,bx,by',bb⟩ := edges six
      have hx : highAt i = -122 := by unfold highAt;repeat first | omega | split
      have ly : lowAt i = 252 := by unfold lowAt;repeat first | omega | split
      unfold Limits at bb
      exfalso;omega
    by_cases good : Window i
    · exact good
    unfold Window at good
    obtain ⟨b,bx,by',bb⟩ := e18 (by omega)
    have both : (highAt i = -124 ∧ lowAt i = 249) ∨ (highAt i = -122 ∧ lowAt i = 251) := by
      unfold highAt lowAt;repeat first | omega | split
    unfold Limits at bb
    exfalso;omega
  · have mem : 14 ∈ live i := by
      refine (listed _ _).mpr ⟨by decide,?_⟩
      change contains [(1483,1751),(3595,3599),(5179,5447)] _ = true
      simp [contains];omega
    obtain ⟨a,ax,ay,ab⟩ := edges mem
    obtain ⟨b,bx,by',bb⟩ := e18 (by omega)
    have hx : highAt i ≤ -118 := by unfold highAt; repeat first | omega | split
    have ly : 253 ≤ lowAt i := by unfold lowAt; repeat first | omega | split
    unfold Limits at ab bb
    exfalso;omega

end AtlasFrontier.LastFailure.Lost260
