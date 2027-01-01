import PilotThirtyTwo.Joined
import PilotTwentyFour

/-! Extend the period-172 prefix. The late entrance remains conditional
on reaching the full tape at the beginning of the checked suffix. -/
namespace AtlasFrontier.PilotThirtyTwo
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
open PilotTwentyFour (Aligned Sub area grow)
set_option autoImplicit false
set_option maxHeartbeats 12000000
attribute [local irreducible] walk

abbrev checkpoint := decode grid5 at33554432

theorem reached : walk (ant band) blank 33554432 = checkpoint :=
  replay.from_blank.1

theorem inside (i : Nat) (hi : i < 33554432) : grid5.Inside (pos (ant band) blank i) :=
  replay.from_blank.2 i hi

theorem outside (z : Cell) (hz : ¬grid5.Inside z) : ink (ant band) blank 33554432 z = 0 := by
  unfold ink
  rw [reached]
  exact ite_eq_right hz

theorem pose : pos (ant band) blank 33554432 = (-34,-138) ∧
    dir (ant band) blank 33554432 = .north ∧ old (ant band) blank 33554432 = 10 := by
  unfold pos dir old
  rw [reached]
  decide +kernel

/-- The test also covers aligned rectangles allowed to shrink or shift. -/
theorem aligned_iff (t : Nat) (lo : 25165824 ≤ t) (hi : t ≤ 33554432)
    (f : Replay.Frame) (hf : Aligned f) :
    (∀ i, i < t → f.Inside (pos (ant band) blank i)) ↔
    Anchor f ∧ Sub (margins t) (layers f) := by
  constructor
  · intro bound
    obtain ⟨w,e,s,n,_⟩ := PilotTwentyFour.final_dimensions f hf (fun i h => bound i (by omega))
    have a : Anchor f := ⟨w,e,s,n⟩
    exact ⟨a,(aligned_test profile hi f hf a).mp bound⟩
  · rintro ⟨a,h⟩
    exact (aligned_test profile hi f hf a).mpr h

theorem final_dimensions (f : Replay.Frame) (hf : Aligned f)
    (ok : ∀ i, i < 33554432 → f.Inside (pos (ant band) blank i)) :
    f.west ≤ -224 ∧ 224 ≤ f.west+f.width ∧ f.south ≤ -224 ∧
    208 ≤ f.south+f.height ∧ 448 ≤ f.width ∧ 432 ≤ f.height := by
  obtain ⟨anchor,bounds⟩ := (aligned_iff 33554432 (by decide) (by decide) f hf).mp ok
  change Sub ⟨1,2,1,1⟩ (layers f) at bounds
  simp only [PilotTwentyFour.Sub,layers] at bounds
  omega

def Valid (r : Nat → Replay.Frame) :=
  ∀ t ∈ endpoints, Aligned (r t) ∧
    ∀ i, i < t → (r t).Inside (pos (ant band) blank i)

theorem needed {r : Nat → Replay.Frame} (ok : Valid r) {t : Nat} (ht : t ∈ endpoints) :
    ask t ≤ area (r t) := by
  obtain ⟨lo,hi⟩ := endpoint ht
  obtain ⟨aligned,bound⟩ := ok _ ht
  have a := ((aligned_iff t lo hi _ aligned).mp bound).1
  rw [← (ask_spec t).1]
  exact minimum_aligned profile hi aligned a bound

theorem aligned_optimal (r : Nat → Replay.Frame) (ok : Valid r) :
    352496 ≤ cost (fun n => area (r n)) := by
  rw [← totals.2.1]
  exact cost_mono fun n h => by rw [(ask_spec n).1]; exact needed ok h

/-- A limit on the number of different frames need not limit the number
of switches. Any order, repetition and choice of aligned rectangles is allowed. -/
theorem bounded_optimal (r : Nat → Replay.Frame) (ok : Valid r)
    (frames : List Replay.Frame) (uses : ∀ t ∈ endpoints, r t ∈ frames) :
    minimumCost frames.length ≤ cost (fun t => area (r t)) := by
  have h : minimumCost (frames.map area).length ≤ cost (fun t => area (r t)) :=
    numeric_lower fun _ ht => ⟨List.mem_map_of_mem (uses _ ht),needed ok ht⟩
  simpa using h

theorem at_most (k : Nat) (r : Nat → Replay.Frame) (ok : Valid r)
    (frames : List Replay.Frame) (limit : frames.length ≤ k)
    (uses : ∀ t ∈ endpoints, r t ∈ frames) :
    minimumCost k ≤ cost (fun t => area (r t)) := by
  have pos : 1 ≤ frames.length := List.length_pos_of_mem (uses 33554432 (by decide +kernel))
  exact Nat.le_trans (cost_anti pos limit) (bounded_optimal r ok frames uses)

def frame (n : Nat) := grow grid0 (shape n)
def choose (k t : Nat) := frame (price (menu k) (ask t))

/-- Each optimum in the table is realized by actual rectangles.
Larger menus are unnecessary by the unrestricted lower bound. -/
theorem bounded_attained {k : Nat} (hk : k ∈ [1,2,3,4,5,6]) :
    ((menu k).map frame).length = k ∧
    (∀ t ∈ endpoints, choose k t ∈ (menu k).map frame) ∧ Valid (choose k) ∧
    cost (fun t => area (choose k t)) = minimumCost k := by
  obtain ⟨count,value,spec⟩ := menu_spec hk
  have chosen (t : Nat) := spec (ask t) (ask_spec t).2.2
  refine ⟨by simpa using count,fun t _ => List.mem_map_of_mem (chosen t).1,?_,?_⟩
  · intro t ht
    refine ⟨aligned_grow _,?_⟩
    apply (profile t (endpoint ht).2 _).mpr
    rw [← (ask_spec t).2.1]
    exact (chosen t).2.2
  · have eq : (fun t => area (choose k t)) = (fun t => price (menu k) (ask t)) :=
      funext fun t => (chosen t).2.1
    rw [eq,cost_formula,value]

theorem future (i : Nat) :
    walk (ant band) blank (33554432+i) = walk (ant band) checkpoint i :=
  replay.resume i

theorem extends_pilot : walk (ant band) PilotTwentyFour.checkpoint 8388608 = checkpoint :=
  (PilotTwentyFour.future 8388608).symm.trans reached

abbrev Remaining := walk (ant band) checkpoint 66830336 =
  decode Bridge172.grid Bridge172.at100384768

theorem prior_iff : Bridge172.Prior ↔ Remaining := by
  unfold Bridge172.Prior Remaining
  rw [show 100384768 = 33554432 + 66830336 by decide,future]

theorem progress : PilotTwentyFour.Remaining ↔ Remaining :=
  PilotTwentyFour.prior_iff.symm.trans prior_iff

theorem conditional (rest : Remaining) : Classified band blank 100393112 172 1 true :=
  Bridge172.classified (prior_iff.mpr rest)

end AtlasFrontier.PilotThirtyTwo
