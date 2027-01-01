import Sweep48
import Switch56.Southeast
import Switch56.Northeast
import Switch56.Northwest
import Switch56.Southwest

/-! Exact enumerations at 56 × 2^20, given the verified incoming segment.
The main module supplies the segment and removes the hypothesis. -/
namespace AtlasFrontier.SwitchGuard.Step56
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open FiftySix Survey56
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
attribute [local irreducible] walk

abbrev Run := Segment thin word Extension.at52337059 at58720256 6383197
def remainder := walk word (SparseReplay.decode thin at58720256) 2867200
def frontier : Bool → Bool → Marks
  | true, true => northeast
  | true, false => Survey56.southeast
  | false, true => northwest
  | false, false => southwest

def all := northeast ++ Survey56.southeast ++ northwest ++ southwest

theorem totals : (all.map Prod.fst).Nodup ∧ all.length = 32 ∧
    (all.filter fun p => p.2 != 3) = [((-309,602),1)] := by decide +kernel

def moveMarks := Step48.moveMarks

/-- The earlier 31 sites, shifted along their four diagonals, account for
the three-departure records. One extra site breaks the pattern. -/
theorem translated :
    northeast = moveMarks (17,17) (Survey48.northeast.take 3) ++
      moveMarks (18,18) (Survey48.northeast.drop 3) ∧
    southwest = moveMarks (-22,-22) Survey48.southwest ∧
    northwest = moveMarks (-22,22) (Survey48.northwest.take 6) ++
      [((-309,602),1)] ++ moveMarks (-18,18) (Survey48.northwest.drop 6) ∧
    Survey56.southeast = moveMarks (17,-17) (Survey48.southeast.take 11) ++
      moveMarks (22,-22) (Survey48.southeast.drop 11) := by decide +kernel

variable (progress : Run)
include progress

theorem at56 : walk word blank 58720256 = SparseReplay.decode thin at58720256 := by
  rw [show 58720256 = 52337059+6383197 by decide,← join,
    Gap48.finish]
  exact progress.destination

theorem safe : ∀ i, i < 58720256 → permit (pos word blank i) = true := by
  intro i hi
  by_cases lo : i < 50331648
  · exact Switch48.checkpoint.2 i lo
  have inner := (of_frame (Loss48.interval.append (Gap48.extra.append progress)) within).inside
    (i-50331648) (by omega)
  change permit (pos word (SparseReplay.decode thin FortyEight.at50331648) (i-50331648)) = true at inner
  rw [← Switch48.checkpoint.1,pos,join,show 50331648+(i-50331648)=i by omega] at inner
  exact inner

theorem conditional : Middle ↔ Clean remainder ∧ Input remainder := by
  rw [Gap48.remaining]
  unfold remainder Gap48.rest
  rw [← at56 progress,← Gap48.finish,join,join]

theorem ready {s : Snapshot}
    (tail : Segment thin word at58720256 s 2867200) (test : probe s = true) :
    Middle := Gap48.join_tail (progress.append tail) test

theorem complete (sx sy : Bool) (z : Cell) (v : Nat) :
    (z,v) ∈ frontier sx sy ↔
    Extreme sx sy (Reached word 58720256) z ∧ rank (pos word blank) z 58720256 = v := by
  apply Marks.history _ _ _ thin Landing.first_three (at56 progress)
  cases sx <;> cases sy
  · exact sw
  · exact nw
  · exact se
  · exact ne

theorem combined (z : Cell) (v : Nat) :
    (z,v) ∈ all ↔ (∃ sx sy, Extreme sx sy (Reached word 58720256) z) ∧
      rank (pos word blank) z 58720256 = v := by
  have parts : (z,v) ∈ all ↔ ∃ sx sy, (z,v) ∈ frontier sx sy := by
    simp only [all,List.mem_append,Bool.exists_bool,frontier]
    grind
  simp only [parts,complete progress]
  grind

end AtlasFrontier.SwitchGuard.Step56
