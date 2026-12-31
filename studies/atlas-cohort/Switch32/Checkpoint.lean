import Sweep27
import Switch32.Southeast
import Switch32.Northeast
import Switch32.Northwest
import Switch32.Southwest

/-! Exact enumerations at 32 × 2^20, given the verified incoming segment.
The main module supplies the segment and removes the hypothesis. -/
namespace AtlasFrontier.SwitchGuard.Step32
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open ThirtyTwo Survey32
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
attribute [local irreducible] walk

abbrev Run := Segment thin word EndSweep.at29136120 at33554432 4418312
def remainder := walk word (SparseReplay.decode thin at33554432) 28033024
def frontier : Bool → Bool → Marks
  | true, true => northeast
  | true, false => Survey32.southeast
  | false, true => northwest
  | false, false => southwest

def all := northeast ++ Survey32.southeast ++ northwest ++ southwest

theorem totals : (all.map Prod.fst).Nodup ∧ all.length = 32 ∧
    (all.filter fun p => p.2 == 3).length = 31 ∧
    (all.filter fun p => p.2 != 3) = [((-264,543),2)] := by decide +kernel

def moveMarks (v : Cell) (ms : Marks) : Marks := ms.map fun (z,k) => (shift v z,k)

/-- Compare the lists with their counterparts at 24 × 2^20.
Counts are part of each equality. -/
theorem translated :
    northeast = moveMarks (22,22) Survey24.northeast ∧
    southwest = moveMarks (-20,-20) Survey24.southwest ∧
    northwest.take 5 = moveMarks (-20,20) (Survey24.northwest.take 5) ∧
    northwest.drop 7 = moveMarks (-22,22) (Survey24.northwest.drop 6) ∧
    Survey32.southeast.drop 11 = moveMarks (20,-20) (Survey24.southeast.drop 7) ∧
    northwest.length = Survey24.northwest.length + 1 ∧
    Survey32.southeast.length = Survey24.southeast.length + 4 := by decide +kernel

variable (progress : Run)
include progress

theorem at32 : walk word blank 33554432 = SparseReplay.decode thin at33554432 := by
  rw [show 33554432 = 29136120+4418312 by decide,← join,
    Losses.finish]
  exact progress.destination

theorem safe : ∀ i, i < 33554432 → permit (pos word blank i) = true := by
  intro i hi
  by_cases lo : i < 25165824
  · exact Switch24.checkpoint.2 i lo
  have inner := (of_frame (Losses.interval.append progress) within).inside
    (i-25165824) (by omega)
  change permit (pos word (SparseReplay.decode thin TwentyFour.at25165824) (i-25165824)) = true at inner
  rw [← Switch24.checkpoint.1,pos,join,show 25165824+(i-25165824)=i by omega] at inner
  exact inner

theorem conditional : Middle ↔ Clean remainder ∧ Input remainder := by
  rw [Losses.remaining]
  unfold remainder Losses.rest
  rw [← at32 progress,← Losses.finish,join,join]

theorem ready {s : Snapshot}
    (tail : Segment thin word at33554432 s 28033024) (test : probe s = true) :
    Middle := Losses.join_tail (progress.append tail) test

theorem complete (sx sy : Bool) (z : Cell) (v : Nat) :
    (z,v) ∈ frontier sx sy ↔
    Extreme sx sy (Reached word 33554432) z ∧ rank (pos word blank) z 33554432 = v := by
  apply Marks.history _ _ _ thin Landing.first_three (at32 progress)
  cases sx <;> cases sy
  · exact sw
  · exact nw
  · exact se
  · exact ne

theorem combined (z : Cell) (v : Nat) :
    (z,v) ∈ all ↔ (∃ sx sy, Extreme sx sy (Reached word 33554432) z) ∧
      rank (pos word blank) z 33554432 = v := by
  have parts : (z,v) ∈ all ↔ ∃ sx sy, (z,v) ∈ frontier sx sy := by
    simp only [all,List.mem_append,Bool.exists_bool,frontier]
    grind
  simp only [parts,complete progress]
  grind

end AtlasFrontier.SwitchGuard.Step32
