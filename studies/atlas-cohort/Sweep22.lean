import Sweep22.Chain
import Sweep22.Opening
import Sweep22.Sound
import Sweep22.Group1
import Sweep22.Group2
import Sweep22.Group3
import Sweep22.Group4
import Sweep22.Group5
import Sweep22.Group6
import Sweep22.Group7

/-! First losses in order for all 22 extreme sites at 2^24.
A loss clock is the first landing that destroys extremality.
All times refer to the north-facing blank start. -/
namespace AtlasFrontier.SwitchGuard.Sweep
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] walk

/-- The very same rule has an early three-departure site that is
lost from a distance. The 21 late losses are a feature of the sample. -/
theorem earlier :
    (∀ t, Extreme false true (Reached word t) (0,1) ↔ 15 ≤ t ∧ t < 26) ∧
    rank (pos word blank) (0,1) 24 = 3 ∧
    pos word blank 24 = (0,0) ∧ pos word blank 25 = (-1,0) ∧ pos word blank 26 = (-1,1) := by
  apply (Sweep22.Opening.remote_loss (u:=word) ?_).2
  have ok : ((List.range 7).all fun i =>
      decide (letter Sweep22.Opening.ref (i % Sweep22.Opening.ref.turns.length) =
        letter word (i % word.turns.length))) = true := by decide +kernel
  intro i lt
  exact of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr lt))

structure Row where
  east : Bool
  north : Bool
  site : Cell
  count : Nat
  loss : Nat
deriving DecidableEq

def rows : List Row :=
  [⟨true,true,(379,369),3,17257259⟩,
   ⟨true,true,(225,383),3,17258275⟩,
   ⟨true,true,(221,429),3,17258559⟩,
   ⟨true,true,(-11,463),3,17260155⟩,
   ⟨true,true,(-15,485),3,17260311⟩,
   ⟨false,true,(-152,485),3,17260996⟩,
   ⟨false,true,(-294,477),3,17261688⟩,
   ⟨false,true,(-388,429),3,17262364⟩,
   ⟨false,true,(-394,415),3,17262444⟩,
   ⟨false,true,(-400,401),3,17262556⟩,
   ⟨false,true,(-402,151),3,17264044⟩,
   ⟨false,false,(-402,-58),3,17265353⟩,
   ⟨false,false,(-384,-164),3,17266041⟩,
   ⟨false,false,(-364,-368),3,17267417⟩,
   ⟨true,false,(367,-368),3,17271818⟩,
   ⟨true,false,(369,318),3,17275922⟩,
   ⟨true,false,(371,320),3,17275938⟩,
   ⟨true,false,(373,322),3,17275954⟩,
   ⟨true,false,(375,332),3,17276018⟩,
   ⟨true,false,(376,341),2,17276019⟩,
   ⟨true,false,(377,342),3,17276106⟩,
   ⟨true,false,(379,348),3,17276158⟩]

theorem order : rows.length = 22 ∧ (rows.map Row.site).Nodup ∧
    rows.Pairwise (fun a b => a.loss < b.loss) ∧
    (rows.filter fun r => r.count != 3) = [⟨true,false,(376,341),2,17276019⟩] ∧
    (rows.all fun r => decide (r.loss ≤ 17276158)) = true := by decide +kernel

private theorem check (sx sy : Bool) :
    ((Advance.frontier sx sy).all fun p => rows.any fun r =>
      decide (r.east = sx ∧ r.north = sy ∧ r.site = p.1 ∧ r.count = p.2)) = true ∧
    (rows.all fun r => decide ((r.site,r.count) ∈ Advance.frontier r.east r.north)) = true := by
  cases sx <;> cases sy <;> decide +kernel

theorem complete (sx sy : Bool) (z : Cell) (v : Nat) :
    (Extreme sx sy (Reached word 16777216) z ∧ rank (pos word blank) z 16777216 = v) ↔
    ∃ r ∈ rows, r.east = sx ∧ r.north = sy ∧ r.site = z ∧ r.count = v := by
  rw [← Switch16.each]
  constructor
  · intro h
    simpa only [List.any_eq_true,decide_eq_true_eq] using
      List.all_eq_true.mp (check sx sy).1 (z,v) h
  · rintro ⟨r,h,rfl,rfl,rfl,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp (check r.east r.north).2 r h)

def Correct (r : Row) : Prop :=
  16777216 < r.loss ∧
  (∀ t, 16777216 ≤ t → (Extreme r.east r.north (Reached word t) r.site ↔ t < r.loss)) ∧
  (∀ t, 16777216 ≤ t → t+1 < r.loss → pos word blank t ≠ r.site) ∧
  (pos word blank (r.loss-1) = r.site ↔ r.count = 3)

private theorem final_departure {sx sy : Bool} {z : Cell} {j : Nat}
    (mem : (z,3) ∈ Advance.frontier sx sy) (lo : 16777216 ≤ j)
    (last : pos word blank j = z ∧ Extreme sx sy (Reached word j) z) :
    Correct ⟨sx,sy,z,3,j+1⟩ := by
  have first := ((Switch16.each sx sy z 3).mp mem).1
  refine ⟨Nat.lt_succ_of_le lo,?_,?_,iff_of_true last.1 rfl⟩
  · intro t ht
    exact ⟨fun e => Nat.lt_succ_of_le (Nat.le_of_not_lt fun later =>
      Switch16.saturated mem lo last.1 later e),
      fun lt => first.between last.2 ht (Nat.le_of_lt_succ lt)⟩
  · intro t ht lt hit
    exact Switch16.saturated mem ht hit (Nat.lt_of_succ_lt_succ lt) last.2

private theorem remote : Correct ⟨true,false,(376,341),2,17276019⟩ := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro t ht
    exact (Switch16.lifetime t).trans (and_iff_right (by omega))
  · intro t ht lt h
    change t+1 < 17276019 at lt
    have := (Switch16.four t (by omega)).mp h
    omega
  · exact iff_of_false (fun h => by
      have := (Switch16.four 17276018 (by decide)).mp h
      omega) (by decide)

theorem correct {r : Row} (h : r ∈ rows) : Correct r := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact final_departure (j := 17257258) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17256448 probe17257258)
  · exact final_departure (j := 17258274) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17257472 probe17258274)
  · exact final_departure (j := 17258558) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17258496 probe17258558)
  · exact final_departure (j := 17260154) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17259520 probe17260154)
  · exact final_departure (j := 17260310) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17259520 probe17260310)
  · exact final_departure (j := 17260995) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17260544 probe17260995)
  · exact final_departure (j := 17261687) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17261568 probe17261687)
  · exact final_departure (j := 17262363) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17261568 probe17262363)
  · exact final_departure (j := 17262443) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17261568 probe17262443)
  · exact final_departure (j := 17262555) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17261568 probe17262555)
  · exact final_departure (j := 17264043) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17263616 probe17264043)
  · exact final_departure (j := 17265352) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17265152 probe17265352)
  · exact final_departure (j := 17266040) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17265664 probe17266040)
  · exact final_departure (j := 17267416) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17266688 probe17267416)
  · exact final_departure (j := 17271817) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17271808 probe17271817)
  · exact final_departure (j := 17275921) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17275904 probe17275921)
  · exact final_departure (j := 17275937) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17275904 probe17275937)
  · exact final_departure (j := 17275953) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17275904 probe17275953)
  · exact final_departure (j := 17276017) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17275904 probe17276017)
  · exact remote
  · exact final_departure (j := 17276105) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17276019 probe17276105)
  · exact final_departure (j := 17276157) (by decide +kernel) (by decide)
      (Sweep22.sound Landing.first_three state17276019 probe17276157)

/-- All 22 extremes are gone in their original directions, permanently. -/
theorem gone {sx sy : Bool} {z : Cell} (first : Extreme sx sy (Reached word 16777216) z)
    {t : Nat} (late : 17276158 ≤ t) : ¬ Extreme sx sy (Reached word t) z := by
  obtain ⟨r,h,rfl,rfl,rfl,_⟩ := (complete sx sy z _).mp ⟨first,rfl⟩
  have bound : r.loss ≤ 17276158 := of_decide_eq_true (List.all_eq_true.mp order.2.2.2.2 r h)
  exact fun e => Nat.not_lt_of_ge (Nat.le_trans bound late)
    (((correct h).2.1 t (by omega)).mp e)

/-- The threshold is sharp. Immediately beforehand (379,348)
is still an extreme, with the head there for its fourth visit. -/
theorem sharp (t : Nat) (lo : 16777216 ≤ t) :
    (∀ sx sy z, Extreme sx sy (Reached word 16777216) z →
      ¬ Extreme sx sy (Reached word t) z) ↔ 17276158 ≤ t := by
  constructor
  · intro all
    let r : Row := ⟨true,false,(379,348),3,17276158⟩
    have h : r ∈ rows := by decide +kernel
    have e := (complete true false (379,348) 3).mpr ⟨r,h,rfl,rfl,rfl,rfl⟩
    exact Nat.le_of_not_lt fun lt =>
      all _ _ _ e.1 (((correct h).2.1 t lo).mpr lt)
  · exact fun late _ _ _ first => gone first late

end AtlasFrontier.SwitchGuard.Sweep
