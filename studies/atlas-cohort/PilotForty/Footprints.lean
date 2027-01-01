import PilotForty.Aligned

/-! From prices to rectangles. Each of the k prices occurs at an endpoint
where it is already the least possible value. Those k witnesses exhaust a
list of at most k available frames, even if some other endpoints overpay. -/
namespace AtlasFrontier.PilotForty
open TurmiteInterop
open PilotSixteen (Margins)
open PilotTwentyFour (Sub slots area grow)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem saturated {α : Type} (tag : α → Nat) {samples available : List α}
    (sub : samples ⊆ available) (lim : available.length ≤ samples.length)
    (tags : (samples.map tag).Nodup) : available ⊆ samples := by
  have uniq : samples.Nodup := List.Pairwise.of_map tag
    (fun _ _ ne eq => ne (congrArg tag eq)) tags
  intro x hx
  by_cases present : x ∈ samples
  · exact present
  · have longer : (x :: samples).Nodup := List.nodup_cons.mpr ⟨present,uniq⟩
    have more : (x :: samples) ⊆ available := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · exact hx
      · exact sub mem
    have := longer.length_le_of_subset more
    rw [List.length_cons] at this
    omega

def witness (x : Nat) :=
  if x = 756 then 33570816 else if x = 783 then 33636352 else if x = 812 then 34897920
  else if x = 841 then 36110336 else if x = 870 then 37142528 else 41500672

theorem witnesses : budgets.all (fun k => decide (menu k).Nodup &&
    (menu k).all (fun x => decide (witness x ∈ endpoints ∧
      ask (witness x) = x ∧ charge k (witness x) = x))) := by decide +kernel

theorem tight_use {k : Nat} (hk : k ∈ budgets) (r : Nat → Replay.Frame)
    (frames : List Replay.Frame) (limit : frames.length ≤ k)
    (uses : ∀ t ∈ endpoints, r t ∈ frames)
    (prices : ∀ t ∈ endpoints, area (r t) = charge k t) :
    ∀ t ∈ endpoints, ∃ i ∈ endpoints, r i = r t ∧ ask i = charge k t := by
  obtain ⟨nd,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp witnesses k hk)
  have spec (x : Nat) (hx : x ∈ menu k) := of_decide_eq_true (List.all_eq_true.mp all x hx)
  let f := fun x => r (witness x)
  have tag (x : Nat) (hx : x ∈ menu k) : area (f x) = x :=
    (prices _ (spec x hx).1).trans (spec x hx).2.2
  have map : ((menu k).map f).map area = menu k := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) tag).trans (List.map_id _)
  have sub : (menu k).map f ⊆ frames := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact uses _ (spec x hx).1
  have bound : frames.length ≤ ((menu k).map f).length := by
    rw [List.length_map,(menu_spec hk).1]
    exact limit
  have full := saturated area sub bound (by rw [map]; exact of_decide_eq_true nd)
  intro t ht
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (full (uses t ht))
  refine ⟨witness x,(spec x hx).1,eq,?_⟩
  exact (spec x hx).2.1.trans ((tag x hx).symm.trans
    ((congrArg area eq).trans (prices t ht)))

theorem slots_formula (m : Margins) :
    slots grid0 m = (28+m.west+m.east)*(27+m.south+m.north) := by
  have frame : grid0 = (⟨-224,-224,448,432,4⟩ : Replay.Frame) := rfl
  simp only [slots,area,grow,frame]
  congr 1 <;> omega

theorem equal_layers {a b : Margins} (h : Sub a b)
    (eq : slots grid0 a = slots grid0 b) : a = b := by
  rw [slots_formula,slots_formula] at eq
  unfold PilotTwentyFour.Sub at h
  have w : 28+a.west+a.east = 28+b.west+b.east := by
    by_cases lt : 28+a.west+a.east < 28+b.west+b.east
    · have strict := Nat.mul_lt_mul_of_pos_right lt (show 0 < 27+a.south+a.north by omega)
      have mono := Nat.mul_le_mul_left (28+b.west+b.east)
        (show 27+a.south+a.north ≤ 27+b.south+b.north by omega)
      exact False.elim ((Nat.ne_of_lt (Nat.lt_of_lt_of_le strict mono)) eq)
    · omega
  rw [w] at eq
  have height := Nat.eq_of_mul_eq_mul_left (show 0 < 28+b.west+b.east by omega) eq
  cases a
  cases b
  simp only at h w height
  congr <;> omega

end AtlasFrontier.PilotForty
