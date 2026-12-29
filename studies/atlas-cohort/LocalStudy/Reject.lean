import Frontier726.Reuse

/-! Mutations of the actual opening loans and the first translated block. -/
namespace AtlasFrontier.Short.Through726
open TurmiteInterop TurmiteInterop.SparseReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def catches : Opening → Bool
  | .direct _ => true
  | .borrow s r k sites .. =>
      let test := SeedTransfer.check grid (ant s.row.band) (ant r.band) s.last 256
      !(test (k-1) sites) && !(test k (sites ++ sites))

theorem rejects_loans : seeds.all catches = true := by decide +kernel

open RunLLLLLLLLRRLRRLRL TurmiteLean.Highways.Frontier.LLLLLLLLRRLRRLRL

theorem rejects_edits :
    LocalReplay.sourceCheck wide (ant band) at464 16 at480 sites464.tail = false ∧
    LocalReplay.check wide (decode wide at464) (decode wide at480) sites464
      (-2,-1) at2112 at2128 = false ∧
    LocalReplay.check wide (decode wide at464) (decode wide at480) sites464
      (-2,-2) {at2112 with board := .empty} at2128 = false ∧
    LocalReplay.check wide (decode wide at464) (decode wide at480) sites464
      (-2,-2) at2112 {at2128 with board := .empty} = false := by decide +kernel

end AtlasFrontier.Short.Through726
