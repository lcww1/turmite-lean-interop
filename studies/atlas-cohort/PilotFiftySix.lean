import PilotFiftySix.Joined
import PilotFortyEight

/-! Extend the period-172 prefix. The late entrance remains conditional
on reaching the full tape at the beginning of the checked suffix. -/
namespace AtlasFrontier.PilotFiftySix
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
open PilotTwentyFour (Aligned Sub area grow)
set_option autoImplicit false
set_option maxHeartbeats 12000000
attribute [local irreducible] walk

abbrev checkpoint := decode grid2 at58720256

theorem reached : walk (ant band) blank 58720256 = checkpoint :=
  replay.from_blank.1

theorem inside (i : Nat) (hi : i < 58720256) : grid2.Inside (pos (ant band) blank i) :=
  replay.from_blank.2 i hi

theorem outside (z : Cell) (hz : ¬grid2.Inside z) : ink (ant band) blank 58720256 z = 0 := by
  unfold ink
  rw [reached]
  exact ite_eq_right hz

theorem pose : pos (ant band) blank 58720256 = (38,148) ∧
    dir (ant band) blank 58720256 = .north ∧ old (ant band) blank 58720256 = 7 := by
  unfold pos dir old
  rw [reached]
  decide +kernel

/-- The test also covers aligned rectangles allowed to shrink or shift. -/
theorem aligned_iff (t : Nat) (lo : 50331648 ≤ t) (hi : t ≤ 58720256)
    (f : Replay.Frame) (hf : Aligned f) :
    (∀ i, i < t → f.Inside (pos (ant band) blank i)) ↔
    Anchor f ∧ Sub (margins t) (layers f) := by
  constructor
  · intro bound
    obtain ⟨w,e,s,n,_⟩ := PilotFortyEight.final_dimensions f hf (fun i h => bound i (by omega))
    have a : Anchor f := ⟨w,e,s,n⟩
    exact ⟨a,(aligned_test profile hi f hf a).mp bound⟩
  · rintro ⟨a,h⟩
    exact (aligned_test profile hi f hf a).mpr h

theorem final_dimensions (f : Replay.Frame) (hf : Aligned f)
    (ok : ∀ i, i < 58720256 → f.Inside (pos (ant band) blank i)) :
    f.west ≤ -272 ∧ 272 ≤ f.west+f.width ∧ f.south ≤ -272 ∧
    256 ≤ f.south+f.height ∧ 544 ≤ f.width ∧ 528 ≤ f.height := by
  obtain ⟨anchor,bounds⟩ := (aligned_iff 58720256 (by decide) (by decide) f hf).mp ok
  change Sub ⟨0,1,0,1⟩ (layers f) at bounds
  unfold Anchor at anchor
  simp only [PilotTwentyFour.Sub,layers] at bounds
  omega

def Valid (d : Nat) (r : Nat → Replay.Frame) :=
  ∀ t ∈ endpoints d, Aligned (r t) ∧
    ∀ i, i < t → (r t).Inside (pos (ant band) blank i)

theorem needed {d : Nat} (hd : Offset d) {r : Nat → Replay.Frame} (ok : Valid d r)
    {t : Nat} (ht : t ∈ endpoints d) : ask t ≤ area (r t) := by
  obtain ⟨lo,hi⟩ := endpoint hd ht
  obtain ⟨aligned,bound⟩ := ok _ ht
  have a := ((aligned_iff t (Nat.le_of_lt lo) hi _ aligned).mp bound).1
  rw [← (ask_spec t).1]
  exact minimum_aligned profile hi aligned a bound

theorem aligned_optimal {d : Nat} (hd : Offset d) (r : Nat → Replay.Frame) (ok : Valid d r) :
    minimumCost d 3 ≤ cost d (fun n => area (r n)) := by
  change exactCost d ≤ _
  rw [← (histogram hd).1]
  exact cost_mono (fun _ ht => needed hd ok ht)

/-- Any order, repetition and choice of aligned rectangles is allowed. -/
theorem at_most {k d : Nat} (hk : k ∈ budgets) (hd : Offset d)
    (r : Nat → Replay.Frame) (ok : Valid d r)
    (frames : List Replay.Frame) (limit : frames.length ≤ k)
    (uses : ∀ t ∈ endpoints d, r t ∈ frames) :
    minimumCost d k ≤ cost d (fun t => area (r t)) ∧
    (cost d (fun t => area (r t)) = minimumCost d k →
      ∀ t ∈ endpoints d, area (r t) = charge k t) := by
  apply numeric hk hd (ns := frames.map area)
  · exact fun _ ht => ⟨List.mem_map_of_mem (uses _ ht),needed hd ok ht⟩
  · simpa using limit

/-- Each of the first 56 or 57 endpoints must pay for an extra strip.
Every later sample is charged exactly its own least capacity. -/
theorem forced_two {d : Nat} (hd : Offset d) (r : Nat → Replay.Frame) (ok : Valid d r)
    (frames : List Replay.Frame) (limit : frames.length ≤ 2)
    (uses : ∀ t ∈ endpoints d, r t ∈ frames)
    (best : cost d (fun t => area (r t)) = minimumCost d 2) :
    ∀ i, i < 512 → area (r (sample d i)) = ask (sample d i) + if i < low d then 33 else 0 := by
  have h := (at_most (k := 2) (by decide) hd r ok frames limit uses).2 best
  exact fun i hi => (h _ (sample_mem _ hi)).trans (location hd i)

def frame (n : Nat) := grow grid0 (shape n)
def choose (k t : Nat) := frame (charge k t)

/-- Each optimum is attained by the indicated nested rectangles. -/
theorem bounded_attained {k d : Nat} (hk : k ∈ budgets) (hd : Offset d) :
    ((menu k).map frame).length = k ∧
    (∀ t ∈ endpoints d, choose k t ∈ (menu k).map frame) ∧ Valid d (choose k) ∧
    cost d (fun t => area (choose k t)) = minimumCost d k := by
  obtain ⟨count,spec⟩ := menu_spec hk
  refine ⟨by simpa using count,fun t _ => List.mem_map_of_mem (spec t).1,?_,?_⟩
  · intro t ht
    refine ⟨aligned_grow _,?_⟩
    apply (profile t (endpoint hd ht).2 _).mpr
    rw [← (ask_spec t).2.1]
    exact (spec t).2.2
  · have eq : (fun t => area (choose k t)) = charge k :=
      funext fun t => (spec t).2.1
    rw [eq,charge_cost hd hk]

/-- Every optimal plan at a listed budget uses exactly the cells of the
canonical rectangle at every endpoint. This ignores storage encoding. -/
theorem unique_footprints {k d : Nat} (hk : k ∈ budgets) (hd : Offset d) (r : Nat → Replay.Frame)
    (ok : Valid d r) (frames : List Replay.Frame) (limit : frames.length ≤ k)
    (uses : ∀ t ∈ endpoints d, r t ∈ frames)
    (best : cost d (fun t => area (r t)) = minimumCost d k) :
    ∀ t ∈ endpoints d, ∀ z, (r t).Inside z ↔ (choose k t).Inside z := by
  have prices := (at_most hk hd r ok frames limit uses).2 best
  intro t ht z
  obtain ⟨i,hi,same,demand⟩ := tight_use hk hd r frames limit uses prices t ht
  obtain ⟨aligned,covered⟩ := ok i hi
  obtain ⟨lo,upper⟩ := endpoint hd hi
  obtain ⟨anchor,sub⟩ := (aligned_iff i (Nat.le_of_lt lo) upper (r i) aligned).mp covered
  obtain ⟨inside,slots_eq⟩ := recover aligned anchor
  have exact_cost : PilotTwentyFour.slots grid0 (margins i) =
      PilotTwentyFour.slots grid0 (layers (r i)) := by
    rw [slots_eq,(ask_spec i).1,demand,same,prices t ht]
  have layers_eq := equal_layers sub exact_cost
  change (r t).Inside z ↔ (grow grid0 (shape (charge k t))).Inside z
  rw [← same,← demand,(ask_spec i).2.1,layers_eq]
  exact (inside z).symm

theorem future (i : Nat) :
    walk (ant band) blank (58720256+i) = walk (ant band) checkpoint i :=
  replay.resume i

theorem extends_pilot : walk (ant band) PilotFortyEight.checkpoint 8388608 = checkpoint :=
  (PilotFortyEight.future 8388608).symm.trans reached

abbrev Remaining := walk (ant band) checkpoint 41664512 =
  decode Bridge172.grid Bridge172.at100384768

theorem prior_iff : Bridge172.Prior ↔ Remaining := by
  unfold Bridge172.Prior Remaining
  rw [show 100384768 = 58720256 + 41664512 by decide,future]

theorem progress : PilotFortyEight.Remaining ↔ Remaining :=
  PilotFortyEight.prior_iff.symm.trans prior_iff

theorem conditional (rest : Remaining) : Classified band blank 100393112 172 1 true :=
  Bridge172.classified (prior_iff.mpr rest)

end AtlasFrontier.PilotFiftySix
