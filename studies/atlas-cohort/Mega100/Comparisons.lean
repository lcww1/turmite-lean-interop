import Mega100.Lags

/-! Compute the complete discrepancy set throughout the southwest sector
containing every candidate rectangle. Two lags suffice. After two periods
the comparison site is in the region of the later certificate. -/
namespace AtlasFrontier.Mega100.Times
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open TurmiteInterop.Itinerary (scale)
open TurmiteInterop.SparseReplay (read)
open Mega56Handoff (cut grid)
open LastFailure Rectangle
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 32000000
set_option Elab.async false
attribute [local irreducible] orbit

def domain (z : Cell) := z.1 ≤ -299 ∧ z.2 ≤ -182
def patch : Panel := ⟨-301,-185,3,4⟩
def sample : Panel := ⟨-317,-275,19,94⟩

/-- Row-major digits, beginning in the southwest corner. -/
def left (z : Cell) := Panel.digit 0x0c0501000a07070d05020a (patch.slot z)
def right (m : Nat) (z : Cell) :=
  Panel.digit (if m = 1 then 0xd09070a0a090b0c0a000c09 else 0xa0907090a090b0c0a000c09)
    (patch.slot z)

/-- All twelve sites disagree. Two of the right-hand digits change
between the first and second lag. -/
def table (z : Cell) (a b c : Nat) : Bool :=
  if patch.Inside z then
    decide (a = left z ∧ b = right 1 z ∧ c = right 2 z ∧ a ≠ b ∧ a ≠ c)
  else decide (a = b ∧ a = c)

theorem samples : (sample.cells.all fun z => table z
    (read grid (cut 11 (by decide)).board z)
    (read grid (cut 219 (by decide)).board (shift (-2,-2) 1 z))
    (read grid (cut 427 (by decide)).board (shift (-2,-2) 2 z))) = true := by decide +kernel

def value (S m : Nat) (z : Cell) :=
  (orbit band.word (S+208*m)).symbols (shift (-2,-2) m z)

theorem value_zero (S : Nat) (z : Cell) : value S 0 z = (orbit band.word S).symbols z := by
  simp [value]

variable (pre : Prior)
include pre

theorem initial_table {z : Cell} (h : domain z) :
    table z (value 102375435 0 z) (value 102375435 1 z) (value 102375435 2 z) = true := by
  rw [value_zero]
  change table z ((orbit band.word (102375424+11)).symbols z)
    ((orbit band.word (102375424+219)).symbols (shift (-2,-2) 1 z))
    ((orbit band.word (102375424+427)).symbols (shift (-2,-2) 2 z)) = true
  rw [(fields pre 11 (by decide)).2.2,(fields pre 219 (by decide)).2.2,
    (fields pre 427 (by decide)).2.2]
  by_cases mem : sample.Inside z
  · exact List.all_eq_true.mp samples z (sample.covers mem)
  have off : ¬patch.Inside z ∧ ¬grid.Inside z ∧ ¬grid.Inside (shift (-2,-2) 1 z) ∧
      ¬grid.Inside (shift (-2,-2) 2 z) := by
    let f : TurmiteInterop.Replay.Frame := ⟨-317,-275,595,557,4⟩
    rw [show grid = f from rfl]
    simp only [domain,sample,patch,Panel.Inside,shift,f,TurmiteInterop.Replay.Frame.Inside] at *
    omega
  simp [table,off.1,TurmiteInterop.SparseReplay.read,off.2.1,off.2.2.1,off.2.2.2]

theorem stable {z : Cell} (h : domain z) (n : Nat) :
    value 102375435 (n+2) z = value 102375435 2 z := by
  have mem : sector (shift (-2,-2) 2 z) := by
    simp only [sector,domain,shift] at *
    omega
  have same := (passes pre).region_matches_from_events (region pre)
    (translated pre) (S := 102375435+208*2) (by omega) n
  unfold value
  rw [show 102375435+208*(n+2) = 102375435+208*2+208*n by omega,
      ← add_shift]
  exact same.field _ mem

theorem lag_table {z : Cell} (h : domain z) {m : Nat} (hm : 0 < m) :
    if patch.Inside z then
      value 102375435 0 z = left z ∧ value 102375435 m z = right m z ∧ left z ≠ right m z
    else value 102375435 0 z = value 102375435 m z := by
  have t := initial_table pre h
  unfold table at t
  split
  next mem =>
    rw [ite_eq_left mem,decide_eq_true_eq] at t
    obtain ⟨a,b,c,d,e⟩ := t
    cases m with
    | zero => omega
    | succ m =>
      cases m with
      | zero => exact ⟨a,b,fun eq => d (a.trans (eq.trans b.symm))⟩
      | succ n =>
        rw [stable pre h n,show right (n+2) z = right 2 z from rfl]
        exact ⟨a,c,fun eq => e (a.trans (eq.trans c.symm))⟩
  next off =>
    rw [ite_eq_right off,decide_eq_true_eq] at t
    by_cases hm1 : m = 1
    · exact hm1.symm ▸ t.1
    rw [show m = (m-2)+2 by omega,stable pre h]
    exact t.2

/-- All later discrepancies in the domain, including both digits. -/
theorem comparisons {S m : Nat} {z : Cell} (lo : 102375435 ≤ S) (hm : 0 < m)
    (h : domain z) (l r : Nat) :
    ((orbit band.word S).symbols z = l ∧
      (orbit band.word (S+208*m)).symbols (shift (scale (-2,-2) m) 1 z) = r ∧ l ≠ r) ↔
      patch.Inside z ∧ l = left z ∧ r = right m z := by
  have tr : Translation.Events band.word (scale (-2,-2) m) (208*m) 102375435 :=
    ((clocks pre).event_lags (by omega)).mpr ⟨by decide,m,hm,rfl,rfl⟩
  have t := lag_table pre h hm
  rw [value_zero] at t
  have atlag : value 102375435 m z =
      (orbit band.word (102375435+208*m)).symbols (shift (scale (-2,-2) m) 1 z) := by
    simp [value,shift,scale]
  rw [atlag] at t
  by_cases mem : patch.Inside z
  · rw [ite_eq_left mem] at t
    obtain ⟨a,b,bad⟩ := t
    obtain ⟨f,g⟩ := Clash.frozen (z := z) tr
      (fun eq => bad (a.symm.trans (eq.symm.trans b))) lo
    rw [f,g,a,b]
    constructor
    · rintro ⟨rfl,rfl,_⟩; exact ⟨mem,rfl,rfl⟩
    · rintro ⟨_,rfl,rfl⟩; exact ⟨rfl,rfl,bad⟩
  rw [ite_eq_right mem] at t
  rw [agreement tr t.symm S lo]
  exact iff_of_false (fun v => v.2.2 (v.1.symm.trans v.2.1)) (fun v => mem v.1)

end AtlasFrontier.Mega100.Times
