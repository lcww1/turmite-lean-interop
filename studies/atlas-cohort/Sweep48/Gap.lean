import Sweep48.Core
import Sweep48.Compare
import Sweep48.Interval

/-! The ten changes strictly between two successive losses of original
sites, certified against the blank trajectory. -/
namespace AtlasFrontier.SwitchGuard.Gap48
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
attribute [local irreducible] walk

theorem boundary (t : Nat) (lo : 50352142 ≤ t) (hi : t < 52330140) (sx sy : Bool) :
    Boundary sx sy (Reached word t) (sites t sx sy) :=
  interpolate ⟨Loss48.state50352128,Loss48.state51666944,Loss48.state52329472⟩ t lo hi sx sy

theorem throughout (t : Nat) (lo : 50352142 ≤ t) (hi : t < 52330140) (sx sy : Bool) (z : Cell) :
    Extreme sx sy (Reached word t) z ↔ z ∈ sites t sx sy :=
  (boundary t lo hi sx sy).exact_iff

theorem exact_changes (t : Nat) (lo : 50352142 < t) (hi : t < 52330140)
    (sx sy : Bool) (z : Cell) :
    ((Extreme sx sy (Reached word t) z ∧ ¬ Extreme sx sy (Reached word (t-1)) z) ↔
      z ∈ (changes t sx sy).map Change.added) ∧
    ((Extreme sx sy (Reached word (t-1)) z ∧ ¬ Extreme sx sy (Reached word t) z) ↔
      z ∈ (changes t sx sy).flatMap Change.lost) := by
  obtain ⟨up,down⟩ := difference t lo sx sy
  rw [← up,← down,throughout t (by omega) hi,throughout (t-1) (by omega) (by omega)]
  simp [diff]

/-- Both directions. Every time on the list is witnessed by a new extreme.
The insertion need not destroy an extreme. -/
theorem change_iff (t : Nat) (lo : 50352142 < t) (hi : t < 52330140) :
    (∃ sx sy z, ¬ (Extreme sx sy (Reached word t) z ↔
      Extreme sx sy (Reached word (t-1)) z)) ↔ t ∈ log.map Change.time := by
  constructor
  · rintro ⟨sx,sy,z,change⟩
    obtain ⟨up,down⟩ := exact_changes t lo hi sx sy z
    have m : z ∈ (changes t sx sy).map Change.added ∨
        z ∈ (changes t sx sy).flatMap Change.lost := by
      rw [← up,← down]
      grind
    have fromRow (e : Change) (he : e ∈ changes t sx sy) : t ∈ log.map Change.time := by
      obtain ⟨mem,test⟩ := List.mem_filter.mp he
      exact List.mem_map.mpr ⟨e,mem,(of_decide_eq_true test).1⟩
    rcases m with a|b
    · obtain ⟨e,he,_⟩ := List.mem_map.mp a
      exact fromRow e he
    · obtain ⟨e,he,_⟩ := List.mem_flatMap.mp b
      exact fromRow e he
  · intro h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    refine ⟨e.eastward,e.northward,e.added,?_⟩
    have a := (exact_changes _ lo hi e.eastward e.northward e.added).1.mpr
      (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true ⟨rfl,rfl,rfl⟩⟩,rfl⟩)
    exact fun same => a.2 (same.mp a.1)

def corners (t : Nat) := ne ++ sw ++ west t ++ east t

theorem membership (t : Nat) (lo : 50352142 ≤ t) (hi : t < 52330140) (z : Cell) :
    z ∈ corners t ↔ ∃ sx sy, Extreme sx sy (Reached word t) z := by
  simp only [Bool.exists_bool,throughout t lo hi,corners,sites,List.mem_append]
  grind

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem sizes (t : Nat) :
    (corners t).Nodup ∧
    (corners t).length = (if t < 51667423 then 31 else if t < 52330092 then 32 else 33) := by
  unfold corners west east
  by_cases he : t = 50352142
  · subst t
    decide +kernel
  rw [ite_eq_right he]
  by_cases hn : t < 51667423
  · simp only [ite_eq_left hn,ite_eq_left (show t < 52330092 by omega)]
    decide +kernel
  simp only [ite_eq_right hn]
  by_cases hs : t < 52330092
  · simp only [ite_eq_left hs]
    decide +kernel
  simp only [ite_eq_right hs]
  unfold tip
  repeat' first | decide +kernel | split

/-- None of the removed positions is a census site, even if one
forgets which of the four orders witnessed the loss. -/
theorem newer :
    ((log.flatMap Change.lost).all fun z => decide (z ∉ Step48.all.map Prod.fst)) = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Gap48
