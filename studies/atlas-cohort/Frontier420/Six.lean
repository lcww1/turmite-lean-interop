import Frontier420

/-! The unique new record with minimum six admits two other starting phases. -/
namespace AtlasFrontier.Short.Through420.Six
open TurmiteInterop TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier.LLLLLLRLLRRLRRLL
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

abbrev sample := record clock AtlasFrontier.LLLLLLRLLRRLRRLL.evidence

theorem selected : rows.filter (fun r => r.minimum == 6) = [sample] := by rfl

theorem offsets :
    (List.range (ant band).turns.length).filter (fun i =>
      decide (0 < i ∧ ∀ j : Fin 6, letter (ant band) ((i+j.val) % (ant band).turns.length)
        = letter (ant band) (j.val % (ant band).turns.length))) = [14,15] ∧
    rotationTest (ant band) 7 = false := by decide +kernel

theorem six_visits :
    Classified band (PowerTransfer.state (band.expand a0)) 0 332 6 true ∧
      (sample.Hit → Classified band blank 4568840808 332 6 true) :=
  ⟨sample.panel,sample.from_blank⟩

end AtlasFrontier.Short.Through420.Six
