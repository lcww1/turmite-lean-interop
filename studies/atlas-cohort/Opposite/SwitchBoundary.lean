import Opposite.SwitchLocal

/-! One conditional entrance for both sides of the period-124 example.
The narrow panel is 7 × 21. The extension past it must be blank on
the indicated unbounded region. No condition is imposed at (544,303). -/
namespace AtlasFrontier.LastFailure.Switch
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
attribute [local irreducible] orbit

def upper : Diagonal := ⟨true,false,2,537,-302,842,false,0,0⟩
def lower : Diagonal := ⟨true,false,2,-302,537,-834,true,0,0⟩

def Need (z : Cell) := band.frame.Inside z ∨ 543 ≤ z.1 ∧ z.2 ≤ 302

def Entrance (T : Nat) :=
  Matches Need band.drift 0 (orbit band.word T) (band.expand start)

theorem excludes : ¬ Need (544,303) := by
  simp [Need,band,Panel.Inside]

theorem includes {z : Cell} (hz : Sweep broad band.drift z) : Need z := by
  obtain ⟨x,k,h,rfl⟩ := hz
  simp only [Need,Panel.Inside,broad,band,shift] at *
  omega

variable {T : Nat} (hit : Entrance T)
include hit

theorem local_entry : Arrival T := by
  rw [arrival_iff]
  exact ⟨hit.cell,hit.heading,fun z h => hit.field z (includes h)⟩

theorem field (z : Cell) (h : Need z) :
    (orbit band.word T).symbols z = (band.expand start).symbols z := by
  simpa only [shift_zero] using hit.field z h

theorem bounds {z : Cell} (q : 537 ≤ z.1 ∧ z.2 ≤ 302)
    (ink : (orbit band.word T).symbols z ≠ 0) :
    (842 < z.1+z.2 → 542 ≤ z.1 ∧ 302 ≤ z.2) ∧
    (z.1+z.2 < 834 → z.1 ≤ 542 ∧ z.2 ≤ 286) := by
  by_cases near : band.frame.Inside z
  · have checked : (band.frame.cells.all fun u => decide
        (537 ≤ u.1 ∧ u.2 ≤ 302 → (band.expand start).symbols u ≠ 0 →
        (842 < u.1+u.2 → 542 ≤ u.1 ∧ 302 ≤ u.2) ∧
        (u.1+u.2 < 834 → u.1 ≤ 542 ∧ u.2 ≤ 286))) = true := by decide +kernel
    rw [field hit z (Or.inl near)] at ink
    exact of_decide_eq_true (List.all_eq_true.mp checked z (band.frame.covers near)) q ink
  have away : ¬ Need z := by
    intro yes
    rw [field hit z yes] at ink
    exact ink (by simp [Zone.expand,Zone.raw,near])
  simp only [Need,band,Panel.Inside] at away
  omega

theorem high : upper.Boundary band.word T [(542,302)] := by
  constructor
  · simp only [List.mem_singleton,forall_eq]
    rw [field hit _ (Or.inl (by decide))]
    decide +kernel
  intro z q off ink
  simp [upper,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
    Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Diagonal.idle] at q off ⊢
  have := (bounds hit (z:=z) (by omega) ink).1
  omega

theorem low : lower.Boundary band.word T [(542,286)] := by
  constructor
  · simp only [List.mem_singleton,forall_eq]
    rw [field hit _ (Or.inl (by decide))]
    decide +kernel
  intro z q off ink
  simp [lower,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
    Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Diagonal.idle] at q off ⊢
  have := (bounds hit (z:=z) (by omega) ink).2
  omega

theorem sides : upper.TwoSides lower band.word T T 124 [(542,302)] [(542,286)] := by
  obtain ⟨walk,inv,tr⟩ := evidence (local_entry hit)
  have inside (t : Nat) (h : T ≤ t) :
      upper.Q (orbit band.word t).cell ∧ lower.Q (orbit band.word t).cell ∧
      ¬ upper.idle (orbit band.word t).cell ∧ ¬ lower.idle (orbit band.word t).cell := by
    let i := (t-T)%124
    let k := (t-T)/124
    have eq : t = T+i+124*k := by unfold i k; omega
    have e : (orbit band.word t).cell = shift band.drift k (orbit band.word (T+i)).cell :=
      (congrArg (fun n => (orbit band.word n).cell) eq).trans
        (congrArg Reading.cell (repeat_observe tr _ (by omega) k))
    have checked : (path.all fun z => decide (upper.Q z ∧ lower.Q z ∧
        ¬ upper.idle z ∧ ¬ lower.idle z)) = true := by decide +kernel
    have hi : i < path.length := by rw [walk.1]; unfold i; omega
    have h' := of_decide_eq_true (List.all_eq_true.mp checked _ (List.getElem_mem hi))
    rw [walk.2 i hi] at h'
    rw [e]
    exact ⟨upper.forward (by decide) h'.1 k, lower.forward (by decide) h'.2.1 k,
      fun h => h'.2.2.1 ((upper.line k _).mp h),fun h => h'.2.2.2 ((lower.line k _).mp h)⟩
  refine ⟨⟨by decide,fun t h => (inside t h).2.2.1,fun t h => (inside t h).1,high hit⟩,
    ⟨by decide,fun t h => (inside t h).2.2.2,fun t h => (inside t h).2.1,low hit⟩,
    rfl,by decide,by decide,tr,?_⟩
  intro z here _ a b
  simp [upper,lower,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
    Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Diagonal.idle] at here a b
  have mem : Sweep broad band.drift z := by
    let k := min ((z.1-537)/2).toNat ((303-z.2)/2).toNat
    refine ⟨back band.drift k z,k,?_,(shift_back _ _ _).symm⟩
    simp only [broad,band,Panel.Inside,back,k]
    omega
  apply Classical.byContradiction
  intro bad
  have impossible := (inv z mem).mpr bad
  simp [sites,Prod.ext_iff] at impossible
  omega

end AtlasFrontier.LastFailure.Switch
