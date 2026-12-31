import Short350.Pieces

/-! Check long-period certificates by splitting the supplied list of
departures into short pieces. Each exact piece hull can then be reused
for many sliding windows. The primitive-period test still sees every
departure, so there is no restriction on the displacement. -/
namespace AtlasFrontier.Short700.Pieces
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.Itinerary LastFailure Rectangle Short62 Short350.Intervals
set_option autoImplicit false

abbrev Part := Profile × List Cell

def cells (xs : List Part) := xs.flatMap Prod.snd
def boxes (xs : List Part) := xs.map Prod.fst

def valid (x : Part) :=
  decide (x.2.length = x.1.stop-x.1.lo) && Short350.Pieces.same (box x.2) x.1.box

variable {w : Word} {i T p : Nat} {xs : List Part}

theorem pieces (seq : chain p i (boxes xs) = true)
    (ok : xs.all valid = true) (walk : Path w (T+i) (p-i) (cells xs)) :
    Tight w T (boxes xs) := by
  induction xs generalizing i with
  | nil => simp [boxes,Tight]
  | cons x ys ih =>
    rw [boxes,List.map_cons,chain,Bool.and_eq_true,decide_eq_true_eq] at seq
    obtain ⟨⟨rfl,lt⟩,rest⟩ := seq
    rw [List.all_cons,Bool.and_eq_true,valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨len,e⟩,good⟩ := ok
    obtain ⟨n,h⟩ := walk
    rw [cells,List.flatMap_cons] at n h
    rw [List.length_append] at n
    intro a m
    rw [boxes,List.map_cons,List.mem_cons] at m
    rcases m with rfl|tail
    · have eq {a b : Panel} (s : Short350.Pieces.same a b = true) : a=b := by
        cases a;cases b;simpa [Short350.Pieces.same] using s
      rw [← eq e]
      refine box_sound (by omega) ⟨len,?_⟩
      intro j hj
      specialize h j (by rw [List.length_append];omega)
      rwa [List.getElem_append_left hj] at h
    refine ih rest good ⟨by unfold cells;omega,?_⟩ a tail
    intro j hj
    unfold cells at hj ⊢
    specialize h (x.2.length+j) (by rw [List.length_append];omega)
    simp only [List.getElem_append_right (show x.2.length ≤ x.2.length+j by omega),Nat.add_sub_cancel_left] at h
    rw [h]
    congr 2
    omega

variable {c : Claim} {B : Panel} {D : List Cell} {plan : List Profile} {key : Cell}

theorem certify
    (hp : 0 < c.lag) (hd : c.drift ≠ (0,0)) (primitive : AtlasCohort.primitive c.word.turns = true)
    (alt : checkAlt c = true) (bd : Boundary c.band c.lag c.pos c.obs)
    (walk : Path c.word c.obs c.lag (cells xs)) (inv : Inventory c.word c.obs c.lag c.drift B D)
    (pose : Aligned c.band c.lag c.obs ∧ SameHead c.band c.lag c.obs)
    (seq : chain c.lag 0 (boxes xs) = true)
    (ok : xs.all valid = true)
    (guard : (boxes xs).all (Short350.Pieces.safe c B D) = true)
    (least : checkLeast (cells xs) c.drift c.lag = true)
    (minimum : Grouped.check ((cells xs).reverse.map (driftKey c.drift)) c.visits key = true)
    (all : chain (c.lag+c.lag) 0 (twice (boxes xs) c.lag c.drift) = true)
    (steps : chain c.lag 0 plan = true)
    (fits : plan.all (check B c.lag (twice (boxes xs) c.lag c.drift)) = true)
    (n : 1 + (plan.map (charge (panelAt B plan))).sum = c.boxes)
    (step : (compile c.drift D plan).all (stepAt c.lag c.delay) = true) :
    Proved c ∧ Hull c.word c.obs c.lag (panelAt B plan 0) := by
  have tight := pieces (w:=c.word) (T:=c.obs) seq ok walk
  have ev := events hp hd walk inv pose (Short350.Pieces.guarded hd walk tight seq guard)
  obtain ⟨profile,runs,first⟩ := collect ev hp hd inv tight all steps fits n rfl
  have a := alt_sound alt
  have rot := (rotationTest_iff (ant c.band) c.visits).mpr ⟨c.alt,a.1,a.2.1,a.2.2.1⟩
  exact ⟨⟨hp,hd,primitive,a,classify ev hp hd walk least (Grouped.sound minimum) rot,
    bd,ev,final_interval profile step,runs⟩,first⟩

end AtlasFrontier.Short700.Pieces
