module

public import Frontier.Replay

@[expose] public section


/-!
Tim McNamara's four rectangle conditions (see ELEVEN.md) on an actual
blank orbit. An arbitrary axis-parallel panel is allowed. The result
below also works for rectangles larger than the box of the departures.
-/
namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

structure Rectangle (w : Word) (T p : Nat) (v : Cell) (W : Panel) : Prop where
  positive : 0 < p
  moves : v ≠ (0,0)
  inside : ∀ j, j < p → W.Inside (orbit w (T+j)).cell
  cell : (orbit w (T+p)).cell = shift v 1 (orbit w T).cell
  heading : (orbit w (T+p)).heading = (orbit w T).heading
  overlap : ∀ z, W.Inside z → W.Inside (shift v 1 z) →
    (orbit w (T+p)).symbols (shift v 1 z) = (orbit w T).symbols z
  leading : ∀ z, W.Inside z → ¬ W.Inside (shift v 1 z) → (orbit w T).symbols z = 0
  ahead : ∀ z, W.Inside z → ∀ k, ¬ W.Inside (shift v k z) →
    (orbit w T).symbols (shift v k z) = 0

namespace Rectangle
variable {w : Word} {T p : Nat} {v : Cell} {W : Panel}

private theorem convex {x d a b : Int} (k : Nat) (lo : a ≤ x) (hi : x < b)
    (lo' : a ≤ x + (k:Int)*d + d) (hi' : x + (k:Int)*d + d < b) :
    a ≤ x + (k:Int)*d ∧ x + (k:Int)*d < b := by
  by_cases dir : 0 ≤ d
  · have := Int.mul_nonneg (Int.natCast_nonneg k) dir
    omega
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (show d ≤ 0 by omega)
    omega

theorem adjacent {z : Cell} (k : Nat) (h : W.Inside z)
    (endpt : W.Inside (shift v 1 (shift v k z))) : W.Inside (shift v k z) := by
  simp [Panel.Inside,shift] at *
  have x := convex (d := v.1) k h.1 h.2.1 endpt.1 endpt.2.1
  have y := convex (d := v.2) k h.2.2.1 h.2.2.2 endpt.2.2.1 endpt.2.2.2
  exact ⟨x.1,x.2,y⟩

/-- A rectangle propagates the entire shifted rectangle at each boundary. -/
theorem propagate_all (r : Rectangle w T p v W) :
    ∀ k j, j ≤ p → Matches (fun c => ∃ z i, W.Inside z ∧ c = shift v i z)
      v k (orbit w (T+(p*k+j))) (orbit w (T+j)) := by
  let R := fun c => ∃ z i, W.Inside z ∧ c = shift v i z
  have inside (j) (hj : j < p) : R (runFrom w (orbit w T) j).cell := by
    rw [run_orbit]
    exact ⟨_,0,r.inside j hj,(shift_zero _ _).symm⟩
  have closed (c) (hc : R c) : R (shift v 1 c) := by
    obtain ⟨z,k,hz,rfl⟩ := hc
    exact ⟨z,k+1,hz,next_shift _ _ _⟩
  have fixed (z) (hz : ¬ W.Inside z) (j) (hj : j ≤ p) :
      (orbit w (T+j)).symbols z = (orbit w T).symbols z := by
    induction j with
    | zero => rfl
    | succ i ih =>
      have ne : z ≠ (orbit w (T+i)).cell := fun h => hz (h.symm ▸ r.inside i hj)
      rw [Nat.add_succ,orbit,step]
      simpa only [ne,ite_false] using ih (by omega)
  have reset : Matches R v 1 (runFrom w (orbit w T) p) (orbit w T) := by
    rw [run_orbit]
    refine ⟨r.cell,r.heading,?_⟩
    rintro _ ⟨z,k,hz,rfl⟩
    by_cases h : W.Inside (shift v 1 (shift v k z))
    · exact r.overlap _ (adjacent k hz h) h
    rw [fixed _ h p (by omega),next_shift]
    rw [next_shift] at h
    rw [r.ahead z hz _ h]
    by_cases prev : W.Inside (shift v k z)
    · exact (r.leading _ prev (by rw [next_shift];exact h)).symm
    · exact (r.ahead _ hz k prev).symm
  have base : Matches R v 0 (orbit w T) (orbit w T) :=
    ⟨by simp,rfl,fun _ _ => by simp⟩
  simpa only [run_orbit] using propagate base closed inside reset

/-- The strengthened conclusion includes the observed old phase, and holds
at every time after the entrance, not just at block boundaries. -/
theorem readings (r : Rectangle w T p v W) (t : Nat) (ht : T ≤ t) :
    (orbit w (t+p)).observe = translate v 1 (orbit w t).observe := by
  let j := (t-T)%p
  let k := (t-T)/p
  have hj : j < p := Nat.mod_lt _ r.positive
  have h (i : Nat) : (orbit w (T+(p*i+j))).observe = translate v i (orbit w (T+j)).observe :=
    matches_observe (r.propagate_all i j (Nat.le_of_lt hj)) ⟨_,0,r.inside j hj,(shift_zero _ _).symm⟩
  have decomp : t = T+(p*k+j) := by
    have := Nat.mod_add_div (t-T) p
    unfold j k
    omega
  rw [decomp,show T+(p*k+j)+p = T+(p*(k+1)+j) by rw [Nat.mul_succ];omega,h,h]
  simp [translate,next_shift]


/-- Read the four semantic clauses from a full-mask propagation certificate.
The entrance checks all forward translates, including the unbounded strip. -/
theorem of_checked {b : Zone} {a z : Packed}
    (entry : b.Entry a (orbit b.word T)) (ok : b.replay p a = some z)
    (all : (b.frame.cells.all fun x => decide (b.flag x)) = true)
    (contained : ((departures b p a).all fun x => decide (b.frame.Inside x)) = true)
    (shifted : b.checked a z = true)
    (cell : z.cell = shift b.drift 1 a.cell) (face : z.face = a.face)
    (positive : 0 < p) (moves : b.drift ≠ (0,0)) :
    Rectangle b.word T p b.drift b.frame := by
  have full (x) (hx : b.frame.Inside x) : b.flag x :=
    of_decide_eq_true (List.all_eq_true.mp all x (b.frame.covers hx))
  have start (c) (hc : b.Scope c) :
      (orbit b.word T).symbols c = (b.expand a).symbols c := by
    simpa only [shift_zero] using entry.field c hc
  have leg := Zone.leg ok
  have final := walk_matches b.word entry p leg.zone
  rw [run_orbit,leg.destination] at final
  refine ⟨positive,moves,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [departures_eq entry ok] at contained
    have mem := List.mem_map_of_mem (f := fun i => (runFrom b.word (orbit b.word T) i).cell)
      (List.mem_range.mpr hj)
    have ht := of_decide_eq_true (List.all_eq_true.mp contained _ mem)
    simpa only [run_orbit] using ht
  · rw [entry.cell,final.cell,shift_zero,shift_zero]
    exact cell
  · rw [entry.heading,final.heading]
    exact face
  · intro x hx hnext
    have f := full _ hx
    have e := final.field _ (b.use (full _ hnext))
    rw [shift_zero] at e
    rw [start x (b.use f),e]
    exact (Zone.test_ok shifted f).2.symm
  · intro x hx hnext
    have f := full _ hx
    rw [start x (b.use f)]
    change b.raw a x % _ = _
    rw [(Zone.test_ok shifted f).2]
    simp [Zone.raw,hnext]
  · intro x hx k hnext
    rw [start _ ⟨x,k,full _ hx,rfl⟩]
    simp [Zone.expand,Zone.raw,hnext]

end Rectangle
end AtlasFrontier
