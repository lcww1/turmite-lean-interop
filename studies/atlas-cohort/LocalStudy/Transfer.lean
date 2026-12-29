import LocalStudy.Index
import LocalStudy.TransferData
import Frontier256.Starts26

/-! Reuse a longer opening in reverse chronological order of the studies.
The two rules coincide on the entire state through 1327 moves. -/
namespace AtlasFrontier.Short.Through726.Transfer
open TurmiteInterop TurmiteInterop.SparseReplay
open RunLRLRLRRLRRLLRLRR
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
set_option autoImplicit false
set_option Elab.async false

abbrev src := ant TurmiteLean.Highways.Frontier.LRLRLRRLRRLLRLRR.band
abbrev target := Through256.seedLRLRLRRLRRLLLRRR.row
abbrev dst := ant target.band

theorem donor : Segment wide src initial last 1327 :=
  reached1280.append (n := 47) (MovingReplay.certify (by decide +kernel))

theorem account :
    sites.Nodup ∧ SeedTransfer.total (decode wide last) sites = 1327 ∧
    sites.all (fun z => decide ((decode wide last).symbols z ≤ 12)) = true := by
  decide +kernel

theorem agree {i : Nat} (le : i ≤ 1327) :
    walk dst blank i = walk src blank i := by
  have e := donor.from_blank.1
  apply SeedTransfer.walk_eq (sites := sites) (k := 12) account.1 _ _ (by decide +kernel) _ le
  · rw [e]
    exact account.2.1
  · intro z h
    unfold ink
    rw [e]
    exact of_decide_eq_true (List.all_eq_true.mp account.2.2 _ h)
  · have h : ∀ i : Fin 12, letter src i.val = letter dst i.val := by decide +kernel
    exact fun j lt => h ⟨j,lt⟩

theorem transferred : Segment wide dst initial last 1327 := by
  constructor
  · rw [start,agree (Nat.le_refl _),donor.from_blank.1]
  · intro i hi
    have h := donor.bounded i hi
    rw [start] at h
    unfold pos at h ⊢
    rwa [start,agree (Nat.le_of_lt hi)]

theorem split : (walk src blank 1328).cell = (-4,0) ∧
    (walk dst blank 1328).cell = (-4,-2) := by
  change (step src (walk src blank 1327)).cell = (-4,0) ∧
    (step dst (walk dst blank 1327)).cell = (-4,-2)
  rw [donor.from_blank.1,transferred.from_blank.1]
  decide +kernel

end AtlasFrontier.Short.Through726.Transfer
