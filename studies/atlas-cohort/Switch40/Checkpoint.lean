import Sweep32
import Switch40.Southeast
import Switch40.Northeast
import Switch40.Northwest
import Switch40.Southwest

/-! Exact enumerations at 40 × 2^20, given the verified incoming segment.
The main module supplies the segment and removes the hypothesis. -/
namespace AtlasFrontier.SwitchGuard.Step40
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open Forty Survey40
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
attribute [local irreducible] walk

abbrev Run := Segment thin word NorthwestPair.at34465562 at41943040 7477478
def remainder := walk word (SparseReplay.decode thin at41943040) 19644416
def frontier : Bool → Bool → Marks
  | true, true => northeast
  | true, false => Survey40.southeast
  | false, true => northwest
  | false, false => southwest

def all := northeast ++ Survey40.southeast ++ northwest ++ southwest

theorem totals : (all.map Prod.fst).Nodup ∧ all.length = 31 ∧
    (all.all fun p => p.2 == 3) = true := by decide +kernel

def moveMarks (v : Cell) (ms : Marks) : Marks := ms.map fun (z,k) => (shift v z,k)

/-- Delete just the old remote loss at (−264,543). All other
entries translate in groups of 23 or 25 diagonal steps. -/
theorem translated :
    northeast = moveMarks (25,25) Survey32.northeast ∧
    southwest = moveMarks (-23,-23) Survey32.southwest ∧
    northwest = moveMarks (-23,23) (Survey32.northwest.take 5) ++
      moveMarks (-25,25) ((Survey32.northwest.drop 5).filter (fun p => p.1 != (-264,543))) ∧
    Survey40.southeast = moveMarks (25,-25) (Survey32.southeast.take 11) ++
      moveMarks (23,-23) (Survey32.southeast.drop 11) := by decide +kernel

variable (progress : Run)
include progress

theorem at40 : walk word blank 41943040 = SparseReplay.decode thin at41943040 := by
  rw [show 41943040 = 34465562+7477478 by decide,← join,
    Loss32.finish]
  exact progress.destination

theorem safe : ∀ i, i < 41943040 → permit (pos word blank i) = true := by
  intro i hi
  by_cases lo : i < 33554432
  · exact Switch32.checkpoint.2 i lo
  have inner := (of_frame (Loss32.interval.append progress) within).inside
    (i-33554432) (by omega)
  change permit (pos word (SparseReplay.decode thin ThirtyTwo.at33554432) (i-33554432)) = true at inner
  rw [← Switch32.checkpoint.1,pos,join,show 33554432+(i-33554432)=i by omega] at inner
  exact inner

theorem conditional : Middle ↔ Clean remainder ∧ Input remainder := by
  rw [Loss32.remaining]
  unfold remainder Loss32.rest
  rw [← at40 progress,← Loss32.finish,join,join]

theorem ready {s : Snapshot}
    (tail : Segment thin word at41943040 s 19644416) (test : probe s = true) :
    Middle := Loss32.join_tail (progress.append tail) test

theorem complete (sx sy : Bool) (z : Cell) (v : Nat) :
    (z,v) ∈ frontier sx sy ↔
    Extreme sx sy (Reached word 41943040) z ∧ rank (pos word blank) z 41943040 = v := by
  apply Marks.history _ _ _ thin Landing.first_three (at40 progress)
  cases sx <;> cases sy
  · exact sw
  · exact nw
  · exact se
  · exact ne

theorem combined (z : Cell) (v : Nat) :
    (z,v) ∈ all ↔ (∃ sx sy, Extreme sx sy (Reached word 41943040) z) ∧
      rank (pos word blank) z 41943040 = v := by
  have parts : (z,v) ∈ all ↔ ∃ sx sy, (z,v) ∈ frontier sx sy := by
    simp only [all,List.mem_append,Bool.exists_bool,frontier]
    grind
  simp only [parts,complete progress]
  grind

end AtlasFrontier.SwitchGuard.Step40
