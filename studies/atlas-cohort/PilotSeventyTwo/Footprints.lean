import PilotSeventyTwo.Aligned

/-! Every budget is saturated at every offset. Each selected level
has an endpoint that needs exactly that much space. -/
namespace AtlasFrontier.PilotSeventyTwo
open TurmiteInterop
open PilotSixteen (Margins)
open PilotTwentyFour (Sub slots area grow)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

open PilotForty (saturated)

def index (x : Nat) := if x = 1225 then 0 else if x = 1260 then 342 else if x = 1296 then 401 else 499

def witness (d x : Nat) := sample d (index x)

theorem witnesses : budgets.all (fun k => decide (menu k).Nodup &&
    (menu k).all (fun x => decide (index x < 512) && cuts.all (fun s =>
      decide (ask (witness s x) = x ∧ charge k (witness s x) = x)))) := by decide +kernel

theorem tight_use {k d : Nat} (hk : k ∈ budgets) (hd : Offset d) (r : Nat → Replay.Frame)
    (frames : List Replay.Frame) (limit : frames.length ≤ k)
    (uses : ∀ t ∈ endpoints d, r t ∈ frames)
    (prices : ∀ t ∈ endpoints d, area (r t) = charge k t) :
    ∀ t ∈ endpoints d, ∃ i ∈ endpoints d, r i = r t ∧ ask i = charge k t := by
  obtain ⟨nd,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp witnesses k hk)
  have spec (x : Nat) (hx : x ∈ menu k) : witness d x ∈ endpoints d ∧
      ask (witness d x) = x ∧ charge k (witness d x) = x := by
    obtain ⟨bound,table⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all x hx)
    refine ⟨sample_mem d (of_decide_eq_true bound),?_⟩
    have eq : ask (witness d x) = ask (witness (bucket d) x) := demand_eq hd _
    unfold charge
    rw [eq]
    exact of_decide_eq_true (List.all_eq_true.mp table _ (bucket_mem d))
  let f := fun x => r (witness d x)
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
  refine ⟨witness d x,(spec x hx).1,eq,?_⟩
  exact (spec x hx).2.1.trans ((tag x hx).symm.trans
    ((congrArg area eq).trans (prices t ht)))

theorem slots_formula (m : Margins) :
    slots grid0 m = (35+m.west+m.east)*(35+m.south+m.north) := by
  have frame : grid0 = (⟨-288,-288,560,560,4⟩ : Replay.Frame) := rfl
  simp only [slots,area,grow,frame]
  congr 1 <;> omega

theorem equal_layers {a b : Margins} (h : Sub a b)
    (eq : slots grid0 a = slots grid0 b) : a = b := by
  rw [slots_formula,slots_formula] at eq
  unfold PilotTwentyFour.Sub at h
  have w : 35+a.west+a.east = 35+b.west+b.east := by
    by_cases lt : 35+a.west+a.east < 35+b.west+b.east
    · have strict := Nat.mul_lt_mul_of_pos_right lt (show 0 < 35+a.south+a.north by omega)
      have mono := Nat.mul_le_mul_left (35+b.west+b.east)
        (show 35+a.south+a.north ≤ 35+b.south+b.north by omega)
      exact False.elim ((Nat.ne_of_lt (Nat.lt_of_lt_of_le strict mono)) eq)
    · omega
  rw [w] at eq
  have height := Nat.eq_of_mul_eq_mul_left (show 0 < 35+b.west+b.east by omega) eq
  cases a
  cases b
  simp only at h w height
  congr <;> omega

end AtlasFrontier.PilotSeventyTwo
