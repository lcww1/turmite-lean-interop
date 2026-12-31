import Switch32

/-! The two northwest sites. Five visits in the same short interval
exhaust both checkpoint counts. -/
namespace AtlasFrontier.SwitchGuard.Switch32
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay ThirtyTwo
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

private theorem prefix32 : Segment thin word at32505856 at32687360 181504 :=
  (Segment.append (Segment.append (Segment.append block32522240 (Segment.append block32538624 block32555008)) (Segment.append block32571392 (Segment.append block32587776 block32604160))) (Segment.append (Segment.append block32620544 (Segment.append block32636928 block32653312)) (Segment.append (Segment.append block32669696 block32686080) (Segment.append part32687104 part32687360))))

private def s := decode thin at32687360
private theorem sample :
    pos word s 51 = (-264,543) ∧ pos word s 55 = (-264,543) ∧
    pos word s 33 = (-265,542) ∧ pos word s 37 = (-265,542) ∧
    pos word s 41 = (-265,542) := by decide +kernel

attribute [local irreducible] walk

theorem previous (i : Nat) (lt : i < 33554432) :
    (pos word blank i = (-264,543) ↔ i ∈ [32687411,32687415]) ∧
    (pos word blank i = (-265,542) ↔ i ∈ [32687393,32687397,32687401]) := by
  have eq : walk word blank 32687360 = s := by
    rw [show 32687360 = 29136120+3551240 by decide,← join,Losses.finish]
    exact (nextFour.append prefix32).destination
  have go (j : Nat) : pos word s j = pos word blank (32687360+j) := by
    rw [pos,pos,← eq,join]
  obtain ⟨a,b,c,d,e⟩ := sample
  rw [go 51] at a
  rw [go 55] at b
  rw [go 33] at c
  rw [go 37] at d
  rw [go 41] at e
  constructor
  · refine Step24.exhaust [32687411, 32687415] (by decide) ?_
      (((census (-264,543) 2).mp (by decide +kernel)).2) lt
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact ⟨by decide,a⟩
    · exact ⟨by decide,b⟩
  · refine Step24.exhaust [32687393, 32687397, 32687401] (by decide) ?_
      (((census (-265,542) 3).mp (by decide +kernel)).2) lt
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact ⟨by decide,c⟩
    · exact ⟨by decide,d⟩
    · exact ⟨by decide,e⟩

end AtlasFrontier.SwitchGuard.Switch32
