import PilotForty.Joined
import PilotThirtyTwo

/-! Extend the period-172 prefix. The late entrance remains conditional
on reaching the full tape at the beginning of the checked suffix. -/
namespace AtlasFrontier.PilotForty
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
open PilotTwentyFour (Aligned Sub area grow)
set_option autoImplicit false
set_option maxHeartbeats 12000000
attribute [local irreducible] walk

abbrev checkpoint := decode grid5 at41943040

theorem reached : walk (ant band) blank 41943040 = checkpoint :=
  replay.from_blank.1

theorem inside (i : Nat) (hi : i < 41943040) : grid5.Inside (pos (ant band) blank i) :=
  replay.from_blank.2 i hi

theorem outside (z : Cell) (hz : ¬grid5.Inside z) : ink (ant band) blank 41943040 z = 0 := by
  unfold ink
  rw [reached]
  exact ite_eq_right hz

theorem pose : pos (ant band) blank 41943040 = (68,-52) ∧
    dir (ant band) blank 41943040 = .south ∧ old (ant band) blank 41943040 = 15 := by
  unfold pos dir old
  rw [reached]
  decide +kernel

/-- The test also covers aligned rectangles allowed to shrink or shift. -/
theorem aligned_iff (t : Nat) (lo : 33554432 ≤ t) (hi : t ≤ 41943040)
    (f : Replay.Frame) (hf : Aligned f) :
    (∀ i, i < t → f.Inside (pos (ant band) blank i)) ↔
    Anchor f ∧ Sub (margins t) (layers f) := by
  constructor
  · intro bound
    obtain ⟨w,e,s,n,_⟩ := PilotThirtyTwo.final_dimensions f hf (fun i h => bound i (by omega))
    have a : Anchor f := ⟨w,e,s,n⟩
    exact ⟨a,(aligned_test profile hi f hf a).mp bound⟩
  · rintro ⟨a,h⟩
    exact (aligned_test profile hi f hf a).mpr h

theorem final_dimensions (f : Replay.Frame) (hf : Aligned f)
    (ok : ∀ i, i < 41943040 → f.Inside (pos (ant band) blank i)) :
    f.west ≤ -256 ∧ 240 ≤ f.west+f.width ∧ f.south ≤ -240 ∧
    224 ≤ f.south+f.height ∧ 496 ≤ f.width ∧ 464 ≤ f.height := by
  obtain ⟨anchor,bounds⟩ := (aligned_iff 41943040 (by decide) (by decide) f hf).mp ok
  change Sub ⟨2,1,1,1⟩ (layers f) at bounds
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
    432978 ≤ cost (fun n => area (r n)) := by
  rw [← totals.2.1]
  exact cost_mono fun n h => by rw [(ask_spec n).1]; exact needed ok h

/-- A limit on the number of different frames need not limit the number
of switches. Any order, repetition and choice of aligned rectangles is allowed. -/
theorem at_most {k : Nat} (hk : k ∈ budgets) (r : Nat → Replay.Frame) (ok : Valid r)
    (frames : List Replay.Frame) (limit : frames.length ≤ k)
    (uses : ∀ t ∈ endpoints, r t ∈ frames) :
    minimumCost k ≤ cost (fun t => area (r t)) ∧
    (cost (fun t => area (r t)) = minimumCost k →
      ∀ t ∈ endpoints, area (r t) = charge k t) := by
  apply numeric hk (ns := frames.map area)
  · exact fun _ ht => ⟨List.mem_map_of_mem (uses _ ht),needed ok ht⟩
  · simpa using limit

/-- Every optimal five-frame plan pays the same premium at the first
four endpoints, and the least possible capacity thereafter. -/
theorem forced_five (r : Nat → Replay.Frame) (ok : Valid r)
    (frames : List Replay.Frame) (limit : frames.length ≤ 5)
    (uses : ∀ t ∈ endpoints, r t ∈ frames)
    (optimal_cost : cost (fun t => area (r t)) = 433086) :
    ∀ t ∈ endpoints, area (r t) = if t ≤ 33628949 then 783 else ask t := by
  have h := (at_most (k := 5) (by decide) r ok frames limit uses).2 optimal_cost
  intro t ht
  rw [h t ht]
  unfold charge ask
  repeat' first | rfl | omega | split

def frame (n : Nat) := grow grid0 (shape n)
def choose (k t : Nat) := frame (price 899 (menu k) (ask t))

/-- Each optimum in the table is realized by actual rectangles.
Larger menus are unnecessary by the unrestricted lower bound. -/
theorem bounded_attained {k : Nat} (hk : k ∈ budgets) :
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
  · have eq : (fun t => area (choose k t)) = (fun t => price 899 (menu k) (ask t)) :=
      funext fun t => (chosen t).2.1
    rw [eq,cost_formula,value]

/-- Every optimal plan at a listed budget uses exactly the cells of the
canonical rectangle at every endpoint. This ignores storage encoding. -/
theorem unique_footprints {k : Nat} (hk : k ∈ budgets) (r : Nat → Replay.Frame)
    (ok : Valid r) (frames : List Replay.Frame) (limit : frames.length ≤ k)
    (uses : ∀ t ∈ endpoints, r t ∈ frames)
    (best : cost (fun t => area (r t)) = minimumCost k) :
    ∀ t ∈ endpoints, ∀ z, (r t).Inside z ↔ (choose k t).Inside z := by
  have prices := (at_most hk r ok frames limit uses).2 best
  intro t ht z
  obtain ⟨i,hi,same,demand⟩ := tight_use hk r frames limit uses prices t ht
  obtain ⟨aligned,covered⟩ := ok i hi
  obtain ⟨lo,upper⟩ := endpoint hi
  obtain ⟨anchor,sub⟩ := (aligned_iff i lo upper (r i) aligned).mp covered
  obtain ⟨inside,slots_eq⟩ := recover aligned anchor
  have exact_cost : PilotTwentyFour.slots grid0 (margins i) =
      PilotTwentyFour.slots grid0 (layers (r i)) := by
    rw [slots_eq,(ask_spec i).1,demand,same,prices t ht]
  have layers_eq := equal_layers sub exact_cost
  change (r t).Inside z ↔ (grow grid0 (shape (charge k t))).Inside z
  rw [← same,← demand,(ask_spec i).2.1,layers_eq]
  exact (inside z).symm

theorem future (i : Nat) :
    walk (ant band) blank (41943040+i) = walk (ant band) checkpoint i :=
  replay.resume i

theorem extends_pilot : walk (ant band) PilotThirtyTwo.checkpoint 8388608 = checkpoint :=
  (PilotThirtyTwo.future 8388608).symm.trans reached

abbrev Remaining := walk (ant band) checkpoint 58441728 =
  decode Bridge172.grid Bridge172.at100384768

theorem prior_iff : Bridge172.Prior ↔ Remaining := by
  unfold Bridge172.Prior Remaining
  rw [show 100384768 = 41943040 + 58441728 by decide,future]

theorem progress : PilotThirtyTwo.Remaining ↔ Remaining :=
  PilotThirtyTwo.prior_iff.symm.trans prior_iff

theorem conditional (rest : Remaining) : Classified band blank 100393112 172 1 true :=
  Bridge172.classified (prior_iff.mpr rest)

end AtlasFrontier.PilotForty
