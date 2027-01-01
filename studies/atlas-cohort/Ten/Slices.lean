import Ten.Measures

/-! Each row covers a constant set of interrupted lags and the same two
bounding edges. A single computation then suffices for all its starts. -/
namespace AtlasFrontier.Ten
open TurmiteLean
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

structure Slice where
  lo : Nat
  stop : Nat
  ms : List Nat
  data : Counts
  deriving Repr

def Slice.times (s : Slice) := List.range' s.lo (s.stop-s.lo)

def Slice.valid (s : Slice) : Bool :=
  (s.times.all fun i => decide (box i = box s.lo ∧ live i = s.ms)) &&
  decide (measure (box s.lo) s.ms = s.data ∧ s.data.sizes.sum = s.data.copies.sum)

theorem Slice.correct {s : Slice} (ok : s.valid = true) {i : Nat} (h : i ∈ s.times) :
    live i = s.ms ∧ measure (box i) (live i) = s.data ∧ s.data.sizes.sum = s.data.copies.sum := by
  simp only [Slice.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨e,f⟩ := ok.1 i h
  rw [e,f]
  exact ⟨rfl,ok.2⟩

end AtlasFrontier.Ten
