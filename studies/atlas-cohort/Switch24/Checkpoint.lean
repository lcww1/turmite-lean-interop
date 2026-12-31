import Switch16
import Switch24.Southeast
import Switch24.Northeast
import Switch24.Northwest
import Switch24.Southwest

/-! Exact enumerations at 24 × 2^20, given the verified incoming segment.
The main module supplies the segment and removes the hypothesis. -/
namespace AtlasFrontier.SwitchGuard.Step24
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TwentyFour Survey24
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
attribute [local irreducible] walk

abbrev Run := Segment thin word Coda.at17276019 at25165824 7889805
def remainder := walk word (SparseReplay.decode thin at25165824) 36421632
def frontier : Bool → Bool → Marks
  | true, true => northeast
  | true, false => Survey24.southeast
  | false, true => northwest
  | false, false => southwest

def all := northeast ++ Survey24.southeast ++ northwest ++ southwest

theorem totals : (all.map Prod.fst).Nodup ∧ all.length = 27 ∧
    (all.filter fun p => p.2 == 3).length = 25 ∧
    (all.filter fun p => p.2 != 3) = [((443,394),2),((-246,521),1)] := by decide +kernel

def moveMarks (v : Cell) (ms : Marks) : Marks := ms.map fun (z,k) => (shift v z,k)

/-- The northeast list and parts of the other three, including counts, recur under
different translations. The northwest and southeast lists have grown. -/
theorem translated :
    northeast = moveMarks (75,75) Boundary.northeast ∧
    southwest.take 2 = moveMarks (-43,-43) (Boundary.southwest.take 2) ∧
    southwest.drop 2 = moveMarks (-53,-53) (Boundary.southwest.drop 2) ∧
    northwest.take 5 = moveMarks (-43,43) (Boundary.northwest.take 5) ∧
    Survey24.southeast.drop 7 = moveMarks (53,-53) (Boundary.southeast.drop 3) ∧
    northwest.length = Boundary.northwest.length + 1 ∧
    Survey24.southeast.length = Boundary.southeast.length + 4 := by decide +kernel

variable (progress : Run)
include progress

theorem at24 : walk word blank 25165824 = SparseReplay.decode thin at25165824 := by
  rw [show 25165824 = 17276019+7889805 by decide,← join,
    Coda.reaches Switch16.checked Coda.checked]
  exact progress.destination

theorem safe : ∀ i, i < 25165824 → permit (pos word blank i) = true := by
  intro i hi
  by_cases lo : i < 16777216
  · exact Switch16.checkpoint.2 i lo
  have inner := (of_frame (Coda.checked.segment.append progress) within).inside
    (i-16777216) (by omega)
  change permit (pos word (SparseReplay.decode thin Sixteenth.at16777216) (i-16777216)) = true at inner
  rw [← Switch16.checkpoint.1,pos,join,show 16777216+(i-16777216)=i by omega] at inner
  exact inner

theorem conditional : Middle ↔ Clean remainder ∧ Input remainder := by
  rw [Switch16.shorter]
  unfold remainder Switch16.rest
  rw [← at24 progress,← Coda.reaches Switch16.checked Coda.checked,join,join]

theorem ready {s : Snapshot}
    (tail : Segment thin word at25165824 s 36421632) (test : probe s = true) :
    Middle := Switch16.join_tail (progress.append tail) test

theorem complete (sx sy : Bool) (z : Cell) (v : Nat) :
    (z,v) ∈ frontier sx sy ↔
    Extreme sx sy (Reached word 25165824) z ∧ rank (pos word blank) z 25165824 = v := by
  apply Marks.history _ _ _ thin Landing.first_three (at24 progress)
  cases sx <;> cases sy
  · exact sw
  · exact nw
  · exact se
  · exact ne

theorem combined (z : Cell) (v : Nat) :
    (z,v) ∈ all ↔ (∃ sx sy, Extreme sx sy (Reached word 25165824) z) ∧
      rank (pos word blank) z 25165824 = v := by
  have parts : (z,v) ∈ all ↔ ∃ sx sy, (z,v) ∈ frontier sx sy := by
    simp only [all,List.mem_append,Bool.exists_bool,frontier]
    grind
  simp only [parts,complete progress]
  grind

end AtlasFrontier.SwitchGuard.Step24
