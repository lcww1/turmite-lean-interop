import Clear100
import LastFailure.Erasure

/-! The sixteenth departure erases the last shared site for good. -/
namespace AtlasFrontier.Erasure
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open Mega100.Times (X)
set_option autoImplicit false

theorem final_site : X 102375906 = site ∧ rank X site 102375906 = 15 ∧
    ink (ant band) blank 102375906 site = 15 ∧
    ∀ t, 102375907 ≤ t → rank X site t = 16 ∧ ink (ant band) blank t site = 0 :=
  disappears Mega100.prefixProof

end AtlasFrontier.Erasure
