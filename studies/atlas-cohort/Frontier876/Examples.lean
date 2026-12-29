import Frontier876.Example
import Frontier876.Log15

/-! Frequency of the two most reused sources in the square example,
and an example with both turns and 16 distinct departure sites. -/
namespace AtlasFrontier.Short.Through876
open TurmiteInterop
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

namespace Example
open RunLLLLLLLLLLLLRLRR

theorem frequent_sources :
    let chosen := blocks.filter fun b => b.earlier == 336 || b.earlier == 704
    blocks.countP (fun b => b.earlier == 336) = 58 ∧
    blocks.countP (fun b => b.earlier == 704) = 56 ∧
    chosen.length = 114 ∧ chosen.all (fun b => b.different > 0) = true ∧
    chosen.countP (fun b => b.different == 16) = 64 := by decide +kernel

end Example

namespace Mixed
open RunLRRRRLRRLRRLRLLR TurmiteLean.Highways.Frontier.LRRRRLRRLRRLRLLR

def copy := link event768 reached4608 counts4608 (-16,0) 1 4736 16 rfl rfl rfl (by decide) (by decide)

theorem translated :
    (∀ k, k ≤ 16 → pos (ant band) blank (4736+k) = shift (-16,0) (pos (ant band) blank (768+k)) ∧
      dir (ant band) blank (4736+k) = dir (ant band) blank (768+k)) ∧
    ∀ k, k < 16 → old (ant band) blank (768+k) ≠ old (ant band) blank (4736+k) ∧
      letter (ant band) (old (ant band) blank (4736+k)) =
      letter (ant band) (old (ant band) blank (768+k)) :=
  ⟨copy.poses,fun k h => ⟨copy.separated rfl k h,copy.letters k h⟩⟩

theorem shape :
    ((List.range 16).map fun k => pos (ant band) blank (768+k)).Nodup ∧
    ((List.range 16).map fun k => letter (ant band) (old (ant band) blank (768+k))) =
      [.left,.right,.right,.left,.left,.right,.right,.left,
       .left,.right,.right,.left,.left,.right,.right,.left] := by
  have rest (k : Nat) : walk (ant band) blank (768+k) =
      walk (ant band) (walk (ant band) blank 768) k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (step (ant band)) ih
  simp only [pos,old,rest,reached768.from_blank.1]
  decide +kernel

end Mixed
end AtlasFrontier.Short.Through876
