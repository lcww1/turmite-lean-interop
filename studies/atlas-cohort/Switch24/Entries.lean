import Switch24.TwentyFour
import Switch24.Checkpoint
import TurmiteInterop.VisitCount

/-! Recover the six earlier visits from a single short interval. The rank at
the checkpoint proves there are no missing times, even before the interval. -/
namespace AtlasFrontier.SwitchGuard.Step24
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay TwentyFour
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem exhaust {X : Nat → Cell} {z : Cell} {n : Nat} (ts : List Nat)
    (nd : ts.Nodup) (known : ∀ i ∈ ts, i < n ∧ X i = z)
    (number : rank X z n = ts.length) {i : Nat} (lt : i < n) :
    X i = z ↔ i ∈ ts := by
  refine ⟨fun eq => Classical.byContradiction fun miss => ?_,fun h => (known i h).2⟩
  rw [rank_filter] at number
  have sub : i::ts ⊆ (List.range n).filter (fun u => X u == z) := by
    intro t h
    rw [List.mem_filter,List.mem_range,beq_iff_eq]
    rcases List.mem_cons.mp h with rfl|p
    · exact ⟨lt,eq⟩
    · exact known t p
  have bound := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset sub
  rw [List.length_cons] at bound
  omega

private theorem earlier : Segment thin word at24117248 at24792064 674816 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append block24133632 block24150016) (Segment.append block24166400 (Segment.append block24182784 block24199168))) (Segment.append (Segment.append block24215552 (Segment.append block24231936 block24248320)) (Segment.append block24264704 (Segment.append block24281088 block24297472)))) (Segment.append (Segment.append (Segment.append block24313856 block24330240) (Segment.append block24346624 (Segment.append block24363008 block24379392))) (Segment.append (Segment.append block24395776 (Segment.append block24412160 block24428544)) (Segment.append block24444928 (Segment.append block24461312 block24477696))))) (Segment.append (Segment.append (Segment.append (Segment.append block24494080 block24510464) (Segment.append block24526848 (Segment.append block24543232 block24559616))) (Segment.append (Segment.append block24576000 (Segment.append block24592384 block24608768)) (Segment.append block24625152 (Segment.append block24641536 block24657920)))) (Segment.append (Segment.append (Segment.append block24674304 block24690688) (Segment.append block24707072 (Segment.append block24723456 block24739840))) (Segment.append (Segment.append block24756224 (Segment.append block24772608 block24788992)) (Segment.append part24790016 (Segment.append part24791040 part24792064))))))

private def s := decode thin at24792064
private theorem sample :
    pos word s 417 = (443,394) ∧ pos word s 421 = (443,394) ∧
    pos word s 427 = (446,395) ∧ pos word s 431 = (446,395) ∧
    pos word s 435 = (446,395) ∧ pos word (decode thin at24797184) 463 = (-246,521) := by decide +kernel

attribute [local irreducible] walk

theorem previous (start : walk word blank 24117248 = decode thin at24117248)
    (progress : Run) (i : Nat) (lt : i < 25165824) :
    (pos word blank i = (443,394) ↔ i ∈ [24792481,24792485]) ∧
    (pos word blank i = (446,395) ↔ i ∈ [24792491,24792495,24792499]) ∧
    (pos word blank i = (-246,521) ↔ i ∈ [24797647]) := by
  have eq : walk word blank 24792064 = s := by
    rw [show 24792064 = 24117248+674816 by decide,← join,start]
    exact earlier.destination
  have go (j : Nat) : pos word s j = pos word blank (24792064+j) := by
    rw [pos,pos,← eq,join]
  obtain ⟨a,b,c,d,e,f⟩ := sample
  rw [go 417] at a
  rw [go 421] at b
  rw [go 427] at c
  rw [go 431] at d
  rw [go 435] at e
  have later : Segment thin word at24792064 at24797184 5120 :=
    (((part24793088.append part24794112).append part24795136).append part24796160).append part24797184
  have en : walk word blank 24797184 = decode thin at24797184 := by
    rw [show 24797184 = 24792064+5120 by decide,← join,eq]
    exact later.destination
  have hit : pos word blank 24797647 = (-246,521) := by
    rw [show 24797647 = 24797184+463 by decide,pos,← join,en]
    exact f
  refine ⟨?_,?_,?_⟩
  · refine exhaust [24792481, 24792485] (by decide) ?_
      (((combined progress (443,394) 2).mp (by decide +kernel)).2) lt
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact ⟨by decide,a⟩
    · exact ⟨by decide,b⟩
  · refine exhaust [24792491, 24792495, 24792499] (by decide) ?_
      (((combined progress (446,395) 3).mp (by decide +kernel)).2) lt
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact ⟨by decide,c⟩
    · exact ⟨by decide,d⟩
    · exact ⟨by decide,e⟩
  · refine exhaust [24797647] (by decide) ?_
      (((combined progress (-246,521) 1).mp (by decide +kernel)).2) lt
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl
    · exact ⟨by decide,hit⟩

end AtlasFrontier.SwitchGuard.Step24
