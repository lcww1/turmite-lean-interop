import TurmiteInterop.TileSupport
import Frontier420.Extensions

/-! Compare the number of packed tile values supplied by each patch with
the number of nonzero tile values in a full sparse endpoint. A deletion
counts as a write and contributes no occupied tile at the endpoint. -/
namespace AtlasFrontier.Short.Through420
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def countsFrom (a : Snapshot) : List PatchReplay.Patch → List (Nat × Nat)
  | [] => []
  | p::ps =>
      let b := PatchReplay.apply a p
      (p.writes.length, b.board.occupied) :: countsFrom b ps

def counts (x : Extended) :=
  countsFrom (liftTile 1 1 1 x.seed.last) x.parts

theorem counts_length (x : Extended) : (counts x).length = 3 := by
  have aux (a : Snapshot) (ps : List PatchReplay.Patch) : (countsFrom a ps).length = ps.length := by
    induction ps generalizing a with
    | nil => rfl
    | cons _ _ ih => simp [countsFrom,ih]
  exact (aux _ _).trans x.length

def sizes := extended.flatMap counts

theorem values :
    sizes.length = 318 ∧ (sizes.map Prod.fst).sum = 402 ∧
    (sizes.map Prod.snd).sum = 424 ∧
    sizes.countP (fun k => k.1 < k.2) = 17 ∧
    sizes.countP (fun k => k.1 = k.2) = 301 := by decide +kernel

theorem histogram :
    sizes.countP (fun k => k.1 == 1) = 266 ∧
    sizes.countP (fun k => k.1 == 2) = 34 ∧
    sizes.countP (fun k => k.1 == 3) = 4 ∧
    sizes.countP (fun k => k.1 == 4) = 14 := by decide +kernel

end AtlasFrontier.Short.Through420
