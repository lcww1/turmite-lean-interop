import Short2500Wide.Sparse

/-! Bound the support at the earlier checkpoint tile by tile. A possibly
nonzero cell lies in a nonempty tile. The later board may still use the
whole frame. This shrinks the cellwise comparison at the end of the proof. -/
namespace AtlasFrontier.Short2500Wide.Bounds
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.SparseReplay LastFailure Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit

def bounded (f : TurmiteInterop.Replay.Frame) (a : Snapshot) (E : Panel) :=
  (List.range ((f.height+15)/16)).all fun y =>
    (List.range ((f.width+15)/16)).all fun x =>
      (a.board.lookup (x+((f.width+15)/16)*y) == 0) ||
      decide (E.west ≤ f.west+16*(x:Int) ∧ f.west+16*(x:Int)+16 ≤ E.west+E.width ∧
              E.south ≤ f.south+16*(y:Int) ∧ f.south+16*(y:Int)+16 ≤ E.south+E.height)

variable {f : TurmiteInterop.Replay.Frame} {a c : Snapshot} {b : Zone}
    {i p : Nat} {E B P : Panel} {D : List Cell}

theorem support (ok : bounded f a E = true) {z : Cell} (ne : read f a.board z ≠ 0) :
    E.Inside z := by
  have inside : f.Inside z := by
    apply Classical.byContradiction
    intro absent
    exact ne (ite_eq_right absent)
  have distinct : a.board.lookup (tile f z) ≠ 0 := by
    intro zero
    apply ne
    rw [TurmiteInterop.SparseReplay.read,ite_eq_left inside,zero]
    simp [TurmiteInterop.Replay.Frame.digit]
  simp only [bounded,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq] at ok
  unfold TurmiteInterop.Replay.Frame.Inside at inside
  have hit := (ok ((z.2-f.south).toNat/16) (by omega)
    ((z.1-f.west).toNat/16) (by omega)).resolve_left distinct
  unfold Panel.Inside
  omega

theorem inventory (early : Segment f (ant b) initial a i)
    (late : Segment f (ant b) initial c (i+p))
    (ok : bounded f a E = true) (eq : Sparse.strip f a c b.drift P 0 P.width = D)
    (covers : ∀ z, Sweep B b.drift z →
      E.Inside z ∨ f.Inside (shift b.drift 1 z) → P.Inside z) :
    Inventory b.word i p b.drift B D := by
  intro z hz
  rw [(Sparse.state_at early).2.2,(Sparse.state_at late).2.2,← eq]
  simp only [Sparse.strip,List.mem_flatMap,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  refine ⟨fun ⟨_,_,_,bad⟩ => bad,fun bad => ?_⟩
  have reach : E.Inside z ∨ f.Inside (shift b.drift 1 z) := by
    by_cases here : f.Inside (shift b.drift 1 z)
    · exact Or.inr here
    exact Or.inl (support ok fun eq => bad ((ite_eq_right here).trans eq.symm))
  have hit := covers z hz reach
  simp only [Panel.Inside] at hit
  refine ⟨(z.1-P.west).toNat,by omega,⟨(z.2-P.south).toNat,by omega,?_⟩,bad⟩
  apply Prod.ext <;> simp only <;> omega

end AtlasFrontier.Short2500Wide.Bounds
