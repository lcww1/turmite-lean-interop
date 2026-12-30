module

public import TurmiteInterop.VisitCount

/-! Every admissible phase at a late site. The chronological ranks and
drift classes use the work of Atharva Jillhewar and Tim McNamara credited
in NOTICE.md. Only the last corollary assumes a blank initial tape. -/
@[expose] public section
namespace AtlasFrontier.Short19
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

/-- List the symbols matching the first `m` turns from symbol `b`. -/
def phases (w : Word) (m b : Nat) : List Nat :=
  (List.range w.turns.length).filter fun a => decide (∀ j : Fin m,
    letter w ((a+j.val) % w.turns.length) = letter w ((b+j.val) % w.turns.length))

variable {w : Word} {s : State} {K t : Nat}

/-- The block count identifies all ranks of departures from the site. -/
theorem ranks (h : Plan w s) (clear : h.Clear K) (late : K ≤ t) (j : Nat) :
    (∃ u, pos w s u = pos w s t ∧ rank (pos w s) (pos w s t) u = j) ↔
    j < h.keys.count (driftKey h.v (pos w s t)) := by
  constructor
  · rintro ⟨u,atSite,rfl⟩
    exact h.rank_lt_count clear late atSite
  · rw [← h.visit_count clear late]
    exact occurs_rank

/-- Cyclic prefix test with the actual initial symbol of the site. -/
theorem fits_turns (h : Plan w s) (clear : h.Clear K) (late : K ≤ t) (a : Nat) :
    Fits w s (pos w s t) a ↔ a < w.turns.length ∧
      ∀ j, j < h.keys.count (driftKey h.v (pos w s t)) →
        letter w ((a+j) % w.turns.length) =
          letter w ((s.symbols (pos w s t)+j) % w.turns.length) := by
  constructor
  · rintro ⟨ok,fit⟩
    refine ⟨ok,fun j hj => ?_⟩
    obtain ⟨i,e,r⟩ := (ranks h clear late j).mpr hj
    have turn := fit i e
    rwa [read_rank h.valid rfl i,e,r] at turn
  · rintro ⟨ok,agree⟩
    refine ⟨ok,fun i e => ?_⟩
    rw [read_rank h.valid rfl i,e]
    exact agree _ (h.rank_lt_count clear late e)

/-- Soundness and completeness of enumerating compatible site phases. -/
theorem mem_phases (h : Plan w s) (clear : h.Clear K) (late : K ≤ t) (a : Nat) :
    a ∈ phases w (h.keys.count (driftKey h.v (pos w s t))) (s.symbols (pos w s t)) ↔
      Fits w s (pos w s t) a := by
  rw [fits_turns h clear late,phases,List.mem_filter,List.mem_range,decide_eq_true_iff]
  exact and_congr_right fun _ => ⟨fun u j hj => u ⟨j,hj⟩,fun u j => u j.val j.isLt⟩

theorem fits_count (h : Plan w blank) (clear : h.Clear K) (late : K ≤ t) (a : Nat) :
    Fits w blank (pos w blank t) a ↔ a < w.turns.length ∧
      Agrees w (h.keys.count (driftKey h.v (pos w blank t))) a := by
  rw [fits_turns h clear late]
  simp only [blank,Nat.zero_add,Agrees]

end AtlasFrontier.Short19
