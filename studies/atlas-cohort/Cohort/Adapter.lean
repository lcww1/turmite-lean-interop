import Cohort.Measurements
import PowerTransfer.Eighteen

/-! Link a checked prefix block to the literal interop walk and transfer
its geometry to suffixes or shorter words with the same position sequence. -/
namespace AtlasCohort
set_option autoImplicit false
open TurmiteInterop TurmiteInterop.Itinerary
open TurmiteLean.Highways (Atlas.Entry)

/-- Transport positional evidence between different words with the same blank path. -/
def copyPlan {u w : Word} (h : Plan u blank)
    (same : pos w blank = pos u blank) : Plan w blank where
  N := h.N
  p := h.p
  v := h.v
  valid := valid_blank w
  positive := h.positive
  moves := h.moves
  tr := by unfold Translates; rw [same]; exact h.tr
  minimal := by
    intro q hq
    apply h.minimal
    unfold PosPeriod Translates at hq ⊢
    rwa [same] at hq

abbrev source (e : TurmiteLean.Highways.Atlas.Entry) (s : List TurmiteLean.Rotor) :=
  PowerTransfer.word (e.word s)

theorem tracePosition (e : TurmiteLean.Highways.Atlas.Entry)
    (s : List TurmiteLean.Rotor) (t : Nat) :
    pos (source e s) blank t = (e.trace s t).cell := by
  change pos (PowerTransfer.word (e.word s)) (PowerTransfer.state TurmiteLean.Highways.blank) t = _
  rw [PowerTransfer.position]
  unfold TurmiteLean.Highways.Memory.pos
  rw [TurmiteLean.Highways.Memory.walk_blank]
  rfl

/-- Period, signed drift, and minimality for any certified opening and suffix. -/
def fromEntry (e : TurmiteLean.Highways.Atlas.Entry) (s : List TurmiteLean.Rotor) :
    Plan (source e s) blank where
  N := e.start
  p := e.period
  v := e.drift
  valid := valid_blank _
  positive := e.checked.period_pos
  moves := e.checked.drift_ne_zero
  tr := by
    intro t ht
    rw [tracePosition,tracePosition, TurmiteLean.Highways.PrefixCertificate.one_period e.checked s ht]
    simp [TurmiteLean.Highways.PrefixCertificate.translate,
      TurmiteLean.Highways.PrefixCertificate.shift, shift]
  minimal := by
    rintro q ⟨positive, v, _, N, tr⟩
    apply Nat.le_of_dvd positive
    apply e.period_dvd s N q v.1
    intro t ht
    rw [← tracePosition, ← tracePosition, tr t ht]
    rfl

theorem suffixPositions (e : TurmiteLean.Highways.Atlas.Entry) (a b : List TurmiteLean.Rotor) :
    pos (source e a) blank = pos (source e b) blank := by
  funext t
  rw [tracePosition, tracePosition, e.same_trace_from_blank a b t]

/-- Project to a shorter rule when a positive power has a certified prefix. -/
theorem powerPositions (e : TurmiteLean.Highways.Atlas.Entry)
    (w : TurmiteLean.Highways.Word) (s : List TurmiteLean.Rotor) (k : Nat) (hk : 0 < k)
    (eq : TurmiteLean.Highways.Short.power w k hk = e.word s) :
    pos (PowerTransfer.word w) blank = pos (source e []) blank := by
  apply Eq.trans _ (suffixPositions e s [])
  change pos (PowerTransfer.word w) (PowerTransfer.state TurmiteLean.Highways.blank) =
    pos (PowerTransfer.word (e.word s)) (PowerTransfer.state TurmiteLean.Highways.blank)
  rw [PowerTransfer.position, PowerTransfer.position, ← eq, TurmiteLean.Highways.Short.same_path]

open TurmiteLean.Highways (PrefixCertificate.Pattern)

/-- The history contains all p departures, including repeated cells. -/
theorem historyBlock (e : TurmiteLean.Highways.Atlas.Entry) (n : Nat) (hn : n ≤ e.period) :
    (TurmiteLean.Highways.PrefixCertificate.sample e.opening (e.start+n)).history.take n =
    block (pos (source e []) blank) e.start n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [← Nat.add_assoc, block_succ, tracePosition,
        TurmiteLean.Highways.PrefixCertificate.initial_trace e.checked [] (by omega)]
    exact congrArg (List.cons _) (ih (by omega))

theorem Family.counts (f : Family) :
    checkMinimum (fromEntry f.entry []).keys f.minimum = true := by
  obtain ⟨safe,test⟩ := Bool.and_eq_true_iff.mp f.checked
  rw [TurmiteLean.Highways.PackedReplay.departures_eq _ safe,
      historyBlock f.entry _ (Nat.le_refl _)] at test
  exact checkAt_sound test

structure Row where
  literal : TurmiteLean.Highways.Word
  trace : TurmiteLean.Highways.Word
  p : Nat
  v : Cell
  m : Nat

abbrev Row.ant (r : Row) := PowerTransfer.word r.literal

def Row.Geometry (r : Row) : Prop :=
  ∃ h : Plan r.ant blank, h.p = r.p ∧ h.v = r.v ∧
    ∀ K, h.Clear K → h.MinimumVisits K r.m

def Family.make (f : Family) (w : TurmiteLean.Highways.Word) : Row :=
  ⟨w, f.entry.opening, f.entry.period, f.entry.drift, f.minimum⟩

theorem Family.transport (f : Family) (w : TurmiteLean.Highways.Word)
    (same : pos (PowerTransfer.word w) blank = pos (source f.entry []) blank) :
    (f.make w).Geometry := by
  let h := fromEntry f.entry []
  refine ⟨copyPlan h same,rfl,rfl,fun K c => (copyPlan h same).minimum_of_check c ?_⟩
  unfold Plan.keys
  rw [same]
  exact f.counts

def Family.extend (f : Family) (s : List TurmiteLean.Rotor) : Row :=
  f.make (f.entry.word s)

theorem Family.extension (f : Family) (s : List TurmiteLean.Rotor) :
    (f.extend s).Geometry :=
  f.transport _ (suffixPositions _ _ _)

structure Projection where
  family : Family
  root : TurmiteLean.Highways.Word
  suffix : List TurmiteLean.Rotor
  exponent : Nat
  positive : 0 < exponent
  literal : TurmiteLean.Highways.Short.power root exponent positive = family.entry.word suffix

def Projection.row (d : Projection) : Row := { d.family.make d.root with trace := d.root }

theorem Projection.geometry (d : Projection) : d.row.Geometry :=
  d.family.transport _ (powerPositions _ _ _ _ d.positive d.literal)

end AtlasCohort
