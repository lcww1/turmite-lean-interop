import Corner.Permanent
import FinalR.LLR
import FinalR.Onset
import FinalR.Prefix
import Corner.Reflection

/-! The difference one final R makes. The observation clock includes
position, incoming heading and old phase. See FINAL-R.md. -/
namespace AtlasFrontier.FinalR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

structure Clocks (w : Word) (p : Nat) (d : Cell) (A B E : Nat) : Prop where
  position : ∀ T q v, 0 < q → (Translation.Positions w v q T ↔ A ≤ T ∧ Allowed p d q v)
  pose : ∀ T q v, 0 < q → (Translation.Poses w v q T ↔ B ≤ T ∧ Allowed p d q v)
  turns : ∀ T q, 0 < q → ((∀ t, T ≤ t → relativeTurn w (t+q) = relativeTurn w t) ↔
      B ≤ T ∧ p ∣ q)
  events : ∀ T q v, 0 < q → (Translation.Events w v q T ↔ B ≤ T ∧ Allowed p d q v)
  rectangles : ∀ T q v, (∃ U, Rectangle w T q v U) ↔ E ≤ T ∧ Allowed p d q v

theorem short : Clocks Short.band.word 326 (7,-7) 333 334 355 :=
  ⟨fun _ _ _ => Short.clock.position_lags,fun _ _ _ => Short.clock.pose_lags,
   fun _ _ => Short.clock.turn_lags,fun _ _ _ => Short.clock.event_lags,Short.rectangles⟩

theorem long : Clocks Long.band.word 386 (-7,-7) 274 275 275 :=
  ⟨fun _ _ _ => Long.clock.position_lags,fun _ _ _ => Long.clock.pose_lags,
   fun _ _ => Long.clock.turn_lags,fun _ _ _ => Long.clock.event_lags,Long.rectangles⟩

/-- The whole contrast, including both primitive-word checks. -/
theorem contrast :
    Long.band.word.turns = Short.band.word.turns ++ [.right] ∧
    AtlasCohort.primitive Short.band.word.turns = true ∧
    AtlasCohort.primitive Long.band.word.turns = true ∧
    Clocks Short.band.word 326 (7,-7) 333 334 355 ∧
    Clocks Long.band.word 386 (-7,-7) 274 275 275 :=
  ⟨appended,Short.primitive,Long.primitive,short,long⟩

theorem Clocks.mirror {w : Word} {p A B E : Nat} {d : Cell} (h : Clocks w p d A B E) :
    Clocks (Mirror.word w) p (Mirror.cell d) A B E := by
  have eq (q v) : Allowed p d q (Mirror.cell v) ↔ Allowed p (Mirror.cell d) q v := by
    simp [Allowed,TurmiteInterop.Itinerary.scale,Mirror.cell,Prod.ext_iff,Int.mul_neg]
    exact exists_congr fun m => by omega
  exact ⟨fun T q v pos => (Mirror.position_iff _ _ _ _).trans ((h.position T q _ pos).trans
      (and_congr_right fun _ => eq q v)),
    fun T q v pos => (Mirror.pose_iff _ _ _ _).trans ((h.pose T q _ pos).trans
      (and_congr_right fun _ => eq q v)),
    fun T q pos => (Mirror.turns_iff _ _ _).trans (h.turns T q pos),
    fun T q v pos => (Mirror.event_iff _ _ _ _).trans ((h.events T q _ pos).trans
      (and_congr_right fun _ => eq q v)),
    fun T q v => (Mirror.rectangle_iff _ _ _ _).trans ((h.rectangles T q _).trans
      (and_congr_right fun _ => eq q v))⟩

end AtlasFrontier.FinalR
