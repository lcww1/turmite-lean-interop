module

public import TurmiteInterop.Classification

/-!
# A rotation test for blank background trajectories

The number m is the minimum number of departures from the late sites
represented in a block. The theorem takes lower and upper witnesses
expressed as zero-based visit ranks. No primality assumption is needed.
-/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Itinerary

/-- Starting phase a supplies the first m turns of the blank word. -/
def Agrees (w : Word) (m a : Nat) : Prop :=
  ∀ j, j < m → letter w ((a+j) % w.turns.length) = letter w (j % w.turns.length)

/-- Executable test given the number of visits to a least-visited late site. -/
def rotationTest (w : Word) (m : Nat) : Bool := decide (
  ∃ a : Fin w.turns.length, 0 < a.val ∧ ∀ j : Fin m,
    letter w ((a.val+j.val) % w.turns.length) = letter w (j.val % w.turns.length))

theorem rotationTest_iff (w : Word) (m : Nat) :
    rotationTest w m = true ↔ ∃ a, 0 < a ∧ a < w.turns.length ∧ Agrees w m a := by
  rw [rotationTest,decide_eq_true_iff]
  constructor
  · rintro ⟨a,h,e⟩
    exact ⟨a.val,h,a.isLt,fun j hj => e ⟨j,hj⟩⟩
  · rintro ⟨a,h,l,e⟩
    exact ⟨⟨a,l⟩,h,fun j => e j.val j.isLt⟩

variable {w : Word} {s : State} {m K : Nat}
namespace Plan
variable (h : Plan w s)

/-- Every represented site reaches ranks 0 through m-1 and one reaches
no higher rank. The visits need not lie inside the selected block. -/
def MinimumVisits (K m : Nat) : Prop :=
  (∀ t, K ≤ t → t < K+h.p → ∀ j, j < m → ∃ u,
    pos w s u = pos w s t ∧ rank (pos w s) (pos w s t) u = j) ∧
  (∃ t, K ≤ t ∧ t < K+h.p ∧ ∀ u, pos w s u = pos w s t →
    rank (pos w s) (pos w s t) u < m)

/-- One comparison of cyclic prefixes suffices on an initially blank
block. Use Clear to pass from this block to the full classification. -/
theorem rotation_iff (zero : ∀ t, K ≤ t → t < K+h.p → s.symbols (pos w s t) = 0)
    (visits : h.MinimumVisits K m) : h.Flexible K ↔ rotationTest w m = true := by
  rw [rotationTest_iff]
  constructor
  · rintro ⟨t,lo,hi,a,b,fa,fb,ne⟩
    obtain ⟨x,px,f⟩ : ∃ x, 0 < x ∧ Fits w s (pos w s t) x := by
      by_cases g : a = 0
      · exact ⟨b,by omega,fb⟩
      · exact ⟨a,by omega,fa⟩
    refine ⟨x,px,f.1,fun j hj => ?_⟩
    obtain ⟨u,e,rk⟩ := visits.1 t lo hi j hj
    have turn := f.2 u e
    rwa [read_rank h.valid rfl u,e,rk,zero t lo hi,Nat.zero_add] at turn
  · rintro ⟨a,pa,ha,agree⟩
    obtain ⟨t,lo,hi,bound⟩ := visits.2
    have z := zero t lo hi
    refine ⟨t,lo,hi,_,a,reference h.valid _,⟨ha,?_⟩,by omega⟩
    intro u e
    rw [read_rank h.valid rfl u,e,z,Nat.zero_add]
    exact agree _ (bound u e)

/-- For example, LR and RL can never have a second compatible phase
at a visited site. The initial board may have infinite support. -/
theorem injective_rigid (inj : ∀ a b, a < w.turns.length → b < w.turns.length →
    letter w a = letter w b → a = b) (K : Nat) : ¬ h.Flexible K := by
  rintro ⟨t,_,_,a,b,fa,fb,ne⟩
  have e := (fa.2 t rfl).trans (fb.2 t rfl).symm
  have m := List.length_pos_iff.mpr w.nonempty
  have eq := inj _ _ (Nat.mod_lt _ m) (Nat.mod_lt _ m) e
  exact ne (cancel_phase fa.1 fb.1 _ eq)

end Plan
end TurmiteInterop.Itinerary
