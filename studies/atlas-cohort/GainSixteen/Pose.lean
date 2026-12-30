import GainSixteen.Ray

/-! Compare the known reference poses fifty times against their translates.
All comparisons transfer from the entrance by local reversibility. -/
namespace AtlasFrontier.GainSixteen.Ray
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteLean.Highways
open TurmiteLean.Highways.Frontier Short62 LastFailure.LLRRLLR
open GainOnly (point)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

variable {b : Nat} (hit : Arrival (b+50))
include hit

private theorem paired {n k : Nat} {a c : Snapshot} (bound : k+n ≤ 50)
    (left : walk (ant band) anchor k = decode frame a)
    (right : walk (ant band) anchor (k+204) = decode frame c)
    (test : GainOnly.paired band frame n a c = true) :
    ∀ j, b+k ≤ j → j < b+k+n → Aligned band 204 j ∧ SameHead band 204 j := by
  induction n generalizing k a c with
  | zero => intro j; omega
  | succ n ih =>
    rw [GainOnly.paired,Bool.and_eq_true,decide_eq_true_eq] at test
    intro j lo hi
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · have l := pose hit (by omega : k < 254) left
      have r := pose hit (by omega : k+204 < 254) right
      rw [← Nat.add_assoc] at r
      refine ⟨by unfold Aligned; rw [l.1,r.1]; exact test.1.1,?_⟩
      have eq := r.2.1.trans (test.1.2.trans l.2.1.symm)
      unfold SameHead
      cases h : (orbit band.word (b+k+204)).heading <;>
        cases h' : (orbit band.word (b+k)).heading <;>
        first | rfl | (rw [h,h'] at eq; contradiction)
    cases ha : advance frame (ant band) a with
    | none => simp [ha] at test
    | some x =>
      cases hc : advance frame (ant band) c with
      | none => simp [ha,hc] at test
      | some y =>
        have u : walk (ant band) anchor (k+1) = decode frame x := by
          rw [walk,left]; exact (advance_sound frame ha).2
        have v : walk (ant band) anchor (k+1+204) = decode frame y := by
          rw [Nat.add_right_comm k 1,walk,right]; exact (advance_sound frame hc).2
        exact ih (by omega) u v (by simpa [ha,hc] using test.2) j (by omega) (by omega)

theorem middle : ∀ j, b ≤ j → j < b+50 → Aligned band 204 j ∧ SameHead band 204 j :=
  paired hit (k := 0) (n := 50) (a := point 97) (c := point 301)
    (by decide) rfl
    (run_sound (f := frame) (w := ant band) (a := point 97) (n := 204)
      (b := point 301) (by decide +kernel)).destination (by decide +kernel)

theorem initial_pose : (state b).cell = (-169,94) ∧ (state b).heading = .west := by
  have h := earlier hit
  rw [h.cell,h.heading]
  decide +kernel

theorem later_pose : (orbit band.word (b+202)).cell = (-170,95) ∧
    (orbit band.word (b+203)).cell = (-170,96) ∧
    PowerTransfer.side (orbit band.word (b+203)).heading = .north := by
  have h (i : Nat) (lt : i < 254) (ok : run frame (ant band) i (point 97) = some (GainOnly.point (97+i))) :=
    pose hit lt (run_sound ok).destination
  have x := h 202 (by decide) (by decide +kernel)
  have y := h 203 (by decide) (by decide +kernel)
  rw [x.1,y.1,y.2.1]
  decide +kernel

theorem previous : ¬ Seen band 204 (b+50-1) := by
  intro same
  have h (i : Nat) (lt : i < 254) (ok : run frame (ant band) i (point 97) = some (GainOnly.point (97+i))) :=
    pose hit lt (run_sound ok).destination
  have eq : (orbit band.word (b+253)).read = (orbit band.word (b+49)).read := by
    simpa only [show b+50-1 = b+49 by omega,show b+49+204=b+253 by omega] using
      (show (orbit band.word (b+50-1+204)).read = (orbit band.word (b+50-1)).read from
        congrArg Reading.symbol same)
  rw [(h 253 (by decide) (by decide +kernel)).2.2,(h 49 (by decide) (by decide +kernel)).2.2] at eq
  exact (by decide +kernel : (decode frame (point 350)).read ≠
    (decode frame (point 146)).read) eq

end AtlasFrontier.GainSixteen.Ray
