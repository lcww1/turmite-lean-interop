import Loss1662.Sharp

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def Span.least (s : Span) := s.cuts.headD 0
def Span.mixed (s : Span) := strips.any fun b =>
  decide (b.lo ≤ s.lo ∧ s.stop ≤ b.stop ∧ b.left ≠ [] ∧ b.erasers ≠ [])
def cost (m : Nat) := total (fun s => s.loss && s.least == m)

theorem totals :
    book.length = 267 ∧
    (book.countP fun s => decide (2 ≤ s.ms.length)) = 186 ∧
    total (fun s => decide (2 ≤ s.ms.length)) = 12270 ∧
    total (fun s => decide (2 ≤ s.ms.length ∧ s.shared = [])) = 3738 ∧
    total (fun s => decide (s.shared ≠ [] ∧ s.kept = s.shared)) = 6858 ∧
    total (fun s => decide (s.kept ≠ [] ∧ s.kept ≠ s.shared)) = 12 ∧
    total Span.loss = 1662 ∧ cost 0 = 360 ∧ cost 15 = 672 ∧
    total (fun s => s.loss && decide (15 < s.least)) = 630 ∧
    cost 16 = 152 ∧ cost 17 = 12 ∧ cost 18 = 2 ∧ cost 19 = 108 ∧
    cost 20 = 108 ∧ cost 22 = 248 ∧
    total (fun s => decide (s.cuts = [22])) = 248 ∧
    total (fun s => decide (2 ≤ s.cuts.length ∧ 67 ∉ s.cuts)) = 900 ∧
    total (fun s => decide (67 ∈ s.cuts)) = 154 ∧
    total Span.mixed = 240 := by decide +kernel

private theorem minima : (book.all fun s => decide (s.cuts = [] ∨
    (s.least ∈ s.cuts ∧ 0 < s.least ∧ s.least ≤ 67 ∧ ∀ j ∈ s.cuts, s.least ≤ j))) = true := by
  decide +kernel

/-- Zero records absence of *any* erasing singleton. -/
def Least (T i m : Nat) :=
  if m = 0 then ∀ j, ¬ Removes T i j
  else Removes T i m ∧ ∀ j, Removes T i j → m ≤ j

variable {s : Span} {T i m : Nat} (c : Entry T)
include c

theorem minimum (mem : s ∈ book) (atS : s.Has i) (loss : Loss T i) :
    Least T i m ↔ s.least = m := by
  obtain ⟨a,g⟩ := validated mem
  have n : 2 ≤ s.ms.length := by rw [constant a atS];exact loss.1
  have test (j : Nat) := removes (m:=j) c a atS (facts g n) n
  rcases of_decide_eq_true (List.all_eq_true.mp minima _ mem) with empty|⟨u,p,q,w⟩
  · have no (j : Nat) : ¬Removes T i j := by rw [test,empty];simp
    have h : s.least = 0 := by simp [Span.least,empty]
    unfold Least
    split
    · exact iff_of_true no (by omega)
    · exact iff_of_false (fun g => no _ g.1) (by omega)
  have best : Removes T i s.least := (test _).mpr ⟨p,by rwa [Nat.min_eq_left q]⟩
  have lower (j : Nat) (h : Removes T i j) : s.least ≤ j := by
    have := w _ ((test _).mp h).2
    omega
  unfold Least
  split
  · exact iff_of_false (fun no => no _ best) (by omega)
  exact ⟨fun h => Nat.le_antisymm (lower _ h.1) (h.2 _ best),
    by rintro rfl;exact ⟨best,lower⟩⟩

open Classical
noncomputable def num (pred : Nat → Prop) :=
  (List.range' 1270 17418).countP (fun i => decide (pred i))

omit c in
private theorem yes (p : Prop) : decide p = true ↔ p := by rw [decide_eq_true_eq]

theorem individual : num (Loss T) = 1662 := by
  have mass : total Span.loss = 1662 := totals.2.2.2.2.2.2.1
  unfold num
  refine Eq.trans (census Span.loss _ ?_) mass
  intro s mem i h
  rw [Bool.eq_iff_iff,yes]
  exact where_loss c mem h

theorem by_least (m : Nat) : num (fun i => Loss T i ∧ Least T i m) = cost m := by
  unfold num cost
  apply census
  intro s mem i h
  rw [Bool.eq_iff_iff,yes,Bool.and_eq_true,beq_iff_eq,← where_loss c mem h]
  exact and_congr_right fun l => minimum c mem h l

end AtlasFrontier.LastFailure.Loss1662
