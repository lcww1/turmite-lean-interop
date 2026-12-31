import Sweep22.Test
import TurmiteInterop.CornerLifetime

/-! A positive test uses no assumptions on the bounding points.
They are simply three upper bounds on every surviving mark. -/
namespace AtlasFrontier.Sweep22
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay
set_option autoImplicit false

variable {w : Word} {sx sy : Bool} {z : Cell} {n t k : Nat}

theorem pinned {u : Cell} {h : Int} (bad : Beyond sx sy z u)
    (cover : ∃ p ∈ canopy sx sy z h, Beyond sx sy u p.1) : u = z := by
  obtain ⟨p,mem,d⟩ := cover
  have last := bad.chain d
  simp only [canopy,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact d.unique bad
  all_goals cases sx <;> cases sy <;> simp [Beyond,orient] at last <;> omega

theorem sound {a : Snapshot} {f : Replay.Frame}
    (c : FirstChange w k)
    (before : walk w blank t = decode f a)
    (ok : test f w sx sy z a n = true) :
    pos w blank (t+n) = z ∧ Extreme sx sy (Reached w (t+n)) z := by
  unfold test at ok
  cases done : MovingReplay.run f w n a with
  | none => simp [done] at ok
  | some b =>
    simp only [done,Bool.and_eq_true,beq_iff_eq] at ok
    rw [MovingReplay.run_eq] at done
    have eq : walk w blank (t+n) = decode f b := by
      have split (i : Nat) : walk w blank (t+i) = walk w (walk w blank t) i := by
        induction i with
        | zero => rfl
        | succ i ih => exact congrArg (step w) ih
      rw [split,before,(run_sound done).destination]
    rw [pos,extreme_iff c.mixed,eq]
    refine ⟨ok.1.1,Or.inr (Or.inl ok.1.1.symm),?_⟩
    rintro u (rfl|here|ink) beyond
    · exact pinned beyond (Marks.beyond_of_cover _ _ _ _ ok.1.2)
    · exact here.trans ok.1.1
    · exact pinned beyond (Marks.tiled _ _ _ _ _ ok.2 _ ink)

end AtlasFrontier.Sweep22
