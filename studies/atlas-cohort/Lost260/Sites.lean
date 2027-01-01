import Lost260.Isolation

/-! Determine the shared sites as a function of the actual ink on the
entrance board. All cells here are in physical coordinates. -/
namespace AtlasFrontier.LastFailure.Lost260
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open Diagonal
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
set_option Elab.async false
attribute [local irreducible] orbit

open TurmiteInterop.Itinerary (scale)
variable {T i m : Nat} {z : Cell}

def Ink (T : Nat) (z : Cell) := (orbit band.word T).symbols z ≠ 0
def partner (m : Nat) (z : Cell) := shift (scale axis.d m) 1 z

theorem coords (m : Nat) (z : Cell) :
    partner m z = (z.1+m*2,z.2+m*2) := by
  change (z.1 + 1*(m*2),z.2 + 1*(m*2)) = _
  simp

theorem direct (h : Window i) : Direct i := by unfold Direct;unfold Window at h;omega

theorem idle (z : Cell) : axis.idle z ↔ -375 < z.1 - z.2 := by rw [Diagonal.idle,X,Y];rfl
theorem quad (z : Cell) : axis.Q z ↔ -141 ≤ z.1 ∧ 245 ≤ z.2 := by rw [Diagonal.Q,X,Y];rfl

variable (c : ArrivalWithMarks T)
include c

theorem clearSite (hz : -141 ≤ z.1 ∧ 245 ≤ z.2 ∧ -375 < z.1 - z.2) (no : ¬ Limits z.1 z.2) :
    (orbit band.word T).symbols z = 0 := by
  apply Classical.byContradiction
  intro ink
  obtain ⟨v,mem,x,y⟩ := (solver c).boundary.dominates z ((quad z).mpr ⟨hz.1,hz.2.1⟩)
    ((idle z).mpr hz.2.2) ink
  rw [X z] at x
  rw [Y z] at y
  exact no (dominates v mem _ _ x y)

theorem west_clear (h : Window i) (w : West i z) : (orbit band.word T).symbols z = 0 := by
  have x := hBounds h
  have y := lBounds h
  unfold West at w
  apply clearSite c (by omega)
  unfold Limits;omega

theorem east_clear (h : Window i) (w : East i z) (large : 15 ≤ m) :
    (orbit band.word T).symbols (partner m z) = 0 := by
  have x := hBounds h
  have y := lBounds h
  unfold East at w
  rw [coords]
  apply clearSite c
  · dsimp;omega
  · unfold Limits;dsimp;omega

theorem one (h : Window i) (hm : m = 15 ∨ m = 16)
    (hz : -66 ≤ z.1 ∧ z.1 ≤ highAt i+28+m*2 ∧ lowAt i+m*2 ≤ z.2 ∧ z.2 ≤ 283)
    (ink : Ink T z) : axis.Blocker band.word (T+i) 264 m 1 z := by
  have pos : 0 < m := by omega
  have e := (sides c (direct h)).multiple (fun t ht => (solver c).tail.tr t (by omega))
    (solver c).tail.pos (by decide) pos
  have x := hBounds h
  have y := lBounds h
  unfold Window at h
  rw [(solver c).tail.blocker_iff (by omega) (by omega) pos e,idle,quad,X,Y]
  rw [show axis.u = 2 by decide]
  refine ⟨by omega,ink,by omega,?_,?_⟩ <;> omega

theorem west_pair (h : Window i) (w : West i z) (hm : m = 15 ∨ m = 16) :
    GapBlank.Witness band.word (T+i) 264 axis.d m z ↔ Ink T (partner m z) := by
  have late : T+256 ≤ T+i := by unfold Window at h;omega
  have clear := west_clear c h w
  have pos : 0 < m := by omega
  constructor
  · rintro ⟨j,l,r,bad⟩ ink
    obtain ⟨_,rfl,rfl,ne⟩ := ((solver c).tail.partners (by omega) late pos).mp bad
    exact ne (clear.trans ink.symm)
  intro ink
  have b := one c h hm (z:=partner m z) (by rw [coords];dsimp;unfold West at w;omega) ink
  exact ⟨0,_,_,((solver c).tail.partners (by omega) late pos).mpr
    ⟨.inr b,rfl,rfl,fun eq => ink (eq.symm.trans clear)⟩⟩

theorem east_pair (h : Window i) (w : East i z) (hm : m = 15 ∨ m = 16) :
    GapBlank.Witness band.word (T+i) 264 axis.d m z ↔ Ink T z := by
  have late : T+256 ≤ T+i := by unfold Window at h;omega
  have clear := east_clear c h w (m:=m) (by omega)
  have pos : 0 < m := by omega
  constructor
  · rintro ⟨j,l,r,bad⟩ ink
    obtain ⟨_,rfl,rfl,ne⟩ := ((solver c).tail.partners (by omega) late pos).mp bad
    exact ne (ink.trans clear.symm)
  intro ink
  have b := one c h hm (z:=z) (by unfold East at w;omega) ink
  exact ⟨1,_,_,((solver c).tail.partners (by omega) late pos).mpr
    ⟨.inl b,rfl,rfl,fun eq => ink (eq.trans clear)⟩⟩

theorem sites_iff (h : Window i) :
    Common T i z ↔
      (West i z ∧ Ink T (partner 15 z) ∧ Ink T (partner 16 z)) ∨
      (East i z ∧ Ink T z) := by
  constructor
  · intro all
    have l := all 15 (by rw [pair h];decide)
    have r := all 16 (by rw [pair h];decide)
    rcases strips c h all with w|w
    · exact .inl ⟨w,(west_pair c h w (.inl rfl)).mp l,(west_pair c h w (.inr rfl)).mp r⟩
    exact .inr ⟨w,(east_pair c h w (.inl rfl)).mp l⟩
  intro hits m mem
  rw [pair h] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases hits with ⟨w,a,b⟩|⟨w,k⟩
  · apply (west_pair c h w mem).mpr
    rcases mem with rfl|rfl <;> assumption
  exact (east_pair c h w mem).mpr k

theorem survivor (h : Window i) : Common T i (-66,283) := by
  apply (sites_iff c h).mpr
  have x := hBounds h
  have y := lBounds h
  exact .inr ⟨by unfold East;dsimp;omega,((solver c).boundary.marked _ (by decide)).2⟩

end AtlasFrontier.LastFailure.Lost260
