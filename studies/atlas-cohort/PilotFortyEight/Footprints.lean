import PilotFortyEight.Aligned

/-! The same representative indices work at every offset for budgets one
through five. With six frames the actual endpoint is its own witness. -/
namespace AtlasFrontier.PilotFortyEight
open TurmiteInterop
open PilotSixteen (Margins)
open PilotTwentyFour (Sub slots area grow)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

open PilotForty (saturated)

def index (x : Nat) :=
  if x = 899 then 0 else if x = 961 then 47 else if x = 992 then 198
  else if x = 1024 then 259 else 487

def witness (d x : Nat) := sample d (index x)

theorem witnesses : small.all (fun k => decide (menu k).Nodup &&
    (menu k).all (fun x => decide (index x < 512) && cuts.all (fun s =>
      decide (ask (witness s x) = x ∧ charge k (witness s x) = x)))) := by decide +kernel

theorem tight_use {k d : Nat} (hk : k ∈ budgets) (hd : Offset d) (r : Nat → Replay.Frame)
    (frames : List Replay.Frame) (limit : frames.length ≤ k)
    (uses : ∀ t ∈ endpoints d, r t ∈ frames)
    (prices : ∀ t ∈ endpoints d, area (r t) = charge k t) :
    ∀ t ∈ endpoints d, ∃ i ∈ endpoints d, r i = r t ∧ ask i = charge k t := by
  by_cases six : k = 6
  · subst k
    exact fun t ht => ⟨t,ht,rfl,(charge_six t).symm⟩
  have hs : k ∈ small := by simp [budgets] at hk; simp [small]; omega
  obtain ⟨nd,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp witnesses k hs)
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
    slots grid0 m = (31+m.west+m.east)*(29+m.south+m.north) := by
  have frame : grid0 = (⟨-256,-240,496,464,4⟩ : Replay.Frame) := rfl
  simp only [slots,area,grow,frame]
  congr 1 <;> omega

theorem equal_layers {a b : Margins} (h : Sub a b)
    (eq : slots grid0 a = slots grid0 b) : a = b := by
  rw [slots_formula,slots_formula] at eq
  unfold PilotTwentyFour.Sub at h
  have w : 31+a.west+a.east = 31+b.west+b.east := by
    by_cases lt : 31+a.west+a.east < 31+b.west+b.east
    · have strict := Nat.mul_lt_mul_of_pos_right lt (show 0 < 29+a.south+a.north by omega)
      have mono := Nat.mul_le_mul_left (31+b.west+b.east)
        (show 29+a.south+a.north ≤ 29+b.south+b.north by omega)
      exact False.elim ((Nat.ne_of_lt (Nat.lt_of_lt_of_le strict mono)) eq)
    · omega
  rw [w] at eq
  have height := Nat.eq_of_mul_eq_mul_left (show 0 < 31+b.west+b.east by omega) eq
  cases a
  cases b
  simp only at h w height
  congr <;> omega

end AtlasFrontier.PilotFortyEight
