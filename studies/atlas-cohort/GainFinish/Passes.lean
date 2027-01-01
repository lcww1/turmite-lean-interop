import GainFinish.History

/-! Record all six departures down the stripe, the second descent
1,176 moves later and the final ascent. The claim concerns the entire
blank prefix, including the portion before the saved state. -/
namespace AtlasFrontier.GainFinish
open TurmiteInterop GainTwentyFour.Columns LLRRLLR
open GainSeventyTwo (path saved)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
attribute [local irreducible] walk

def passes : List (Nat × Cell) :=
  let down : List (Nat × Cell) :=
    [(80667751,(-168,99)),(80667752,(-168,98)),(80667755,(-168,97)),
     (80667756,(-168,96)),(80667759,(-168,95)),(80667760,(-168,94))]
  let up : List (Nat × Cell) :=
    [(80669000,(-168,94)),(80669003,(-168,95)),(80669004,(-168,96)),
     (80669007,(-168,97)),(80669008,(-168,98)),(80669011,(-168,99))]
  down ++ down.map (fun e => (e.1+1176,e.2)) ++ up

theorem stripe_log :
    (touches.filter fun e => decide (e.2 ∈ stripe)).map
      (fun e => (75497472+e.1,e.2)) = passes := by decide +kernel

theorem passes_iff (a : Trail grid 5171541 at80669013) {i : Nat} (lt : i < 80669013)
    {z : Cell} (hz : z ∈ stripe) : path i = z ↔ (i,z) ∈ passes := by
  rw [← stripe_log,List.mem_map]
  have align (j : Nat) : path (75497472+j) = pos w saved j :=
    congrArg State.cell (GainSeventyTwo.replay.resume j)
  have probe : z ∈ tests := List.mem_append_right sample hz
  constructor
  · intro eq
    by_cases past : i < 75497472
    · have recorded := (GainSeventyTwo.probes past probe).mp eq
      have fixed := (of_decide_eq_true
        (List.all_eq_true.mp GainSeventyTwo.unique.2.2 _ recorded)).2
      have disjoint : stripe.all (fun z => decide (z ∉ sample)) = true := by decide +kernel
      exact False.elim ((of_decide_eq_true (List.all_eq_true.mp disjoint z hz)) fixed)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt past)
    rw [align] at eq
    exact ⟨(j,z),List.mem_filter.mpr ⟨(a.probes (by omega : j < 5171541) probe).mp eq,
      decide_eq_true hz⟩,rfl⟩
  rintro ⟨⟨j,b⟩,mem,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [align]
  exact (a.probes (by omega : j < 5171541) probe).mpr (List.mem_filter.mp mem).1

end AtlasFrontier.GainFinish
