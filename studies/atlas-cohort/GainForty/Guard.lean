import GainForty.LLRRLLR
import GainForty.Records
import GainTwentyFour.Guard

/-! Three western records suffice for every northwest quadrant whose
eastern edge is at x ≤ −169, at every prefix through the new endpoint.
The bounds cover departures. An outside landing counts only on the
next move. -/
namespace AtlasFrontier.GainForty
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open LLRRLLR LastFailure.LLRRLLR GainTwentyFour.Columns Records
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] walk

abbrev path := pos w blank

private theorem relax {j k n : Nat} {f : Replay.Frame} {a b : Snapshot}
    (h : Guarded (permitted j) f w a b n) (le : j ≤ k) :
    Guarded (permitted k) f w a b n := by
  apply h.weaken
  intro z _ good
  simp only [permitted,decide_eq_true_eq] at good ⊢
  omega

private theorem start_guard :
    Guarded (permitted 1) grid0 w initial at41914193 41914193 := by
  apply of_frame prior0
  intro z hz
  simp only [Replay.Frame.Inside,grid0,pad0,Continue.Padding.source] at hz
  exact decide_eq_true (Or.inl (by omega : -169 < z.1))

/-- The new frame reaches west of the boundary. The last 28,847
departures are checked individually, including the westward exit. -/
theorem forty_guard :
    Guarded (permitted 1) grid1 w initial at41943040 41943040 :=
  (transfer start_guard lifted0).append continuation1

theorem forty_pose :
    path 41943040 = (-70,-136) ∧ (walk w blank 41943040).heading = .south := by
  unfold path pos
  rw [forty.from_blank.1]
  decide +kernel

theorem west1 : Guarded (permitted 1) grid1 w initial at42023453 42023453 :=
  forty_guard.append continuation2

theorem west2 : Guarded (permitted 2) grid1 w initial at42054927 42054927 :=
  (relax west1 (by decide : 1 ≤ 2)).append continuation3

theorem west3 : Guarded (permitted 3) grid1 w initial at42069243 42069243 :=
  (relax west2 (by decide : 2 ≤ 3)).append continuation4

theorem west : Guarded (permitted 3) grid w initial at42074112 42074112 :=
  (transfer west3 lifted1).append continuation5

private theorem implies_allow (k : Nat) (z : Cell) (h : permitted k z = true) : allow z = true := by
  simp only [permitted,allow,decide_eq_true_eq] at h ⊢
  omega

theorem guarded_forty : Guarded allow grid1 w initial at41943040 41943040 :=
  forty_guard.weaken (fun z _ => implies_allow 1 z)

theorem guarded : Guarded allow grid w initial at42074112 42074112 :=
  west.weaken (fun z _ => implies_allow 3 z)

def ledger : Log :=
  [(41914193,(-169,42)),(42023453,(-169,44)),(42054927,(-170,43))]

private theorem head_cell {n : Nat} {b : Snapshot} {f : Replay.Frame}
    (h : Segment f (ant band) initial b n) : path n = b.cell :=
  congrArg State.cell h.from_blank.1

theorem positions :
    path 41914193 = (-169,42) ∧ path 42023453 = (-169,44) ∧ path 42054927 = (-170,43) := by
  exact ⟨head_cell prior0,head_cell second,head_cell third⟩

theorem coverage : Cover path 42074112 (-169) ledger := by
  constructor
  · intro e mem
    simp only [ledger,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact positions.1
    · exact positions.2.1
    exact positions.2.2
  intro i lt left
  by_cases a : i < 41914193
  · have inside : grid0.Inside (path i) := first_exit0.1 i a
    simp only [Replay.Frame.Inside,grid0,pad0,Continue.Padding.source] at inside
    omega
  by_cases b : i < 42023453
  · have h : permitted 1 (path i) = true := west1.from_blank.2 i b
    simp only [permitted,decide_eq_true_eq] at h
    refine ⟨(41914193,(-169,42)),by decide,?_⟩
    simp only
    omega
  by_cases c : i < 42054927
  · have h : permitted 2 (path i) = true := west2.from_blank.2 i c
    simp only [permitted,decide_eq_true_eq] at h
    refine ⟨(42023453,(-169,44)),by decide,?_⟩
    simp only
    omega
  have h : permitted 3 (path i) = true := west.from_blank.2 i lt
  simp only [permitted,decide_eq_true_eq] at h
  by_cases last : (path i).1 = -170
  · refine ⟨(42054927,(-170,43)),by decide,?_⟩
    simp only
    omega
  refine ⟨(42023453,(-169,44)),by decide,?_⟩
  simp only
  omega

theorem minimal {ys : Log} (ok : Exact path 42074112 (-169) ys) :
    ledger ⊆ ys ∧ 3 ≤ ys.length := by
  have first : Irredundant 42074112 (-169) ledger := by
    simp [Irredundant,Reported,ledger]
  have sub := coverage.necessary first ok
  exact ⟨sub,(by decide : ledger.Nodup).length_le_of_subset sub⟩

/-- All three thresholds are strict in the prefix length. -/
theorem quadrants {n : Nat} (le : n ≤ 42074112) (x y : Int) (left : x ≤ -169) :
    Hits path n (x,y) ↔
      (41914193 < n ∧ -169 ≤ x ∧ y ≤ 42) ∨
      (42023453 < n ∧ -169 ≤ x ∧ y ≤ 44) ∨
      (42054927 < n ∧ -170 ≤ x ∧ y ≤ 43) := by
  rw [coverage.exact_log n le (x,y) left]
  simp [Reported,ledger]

/-- Even the 31 western sample cells are still untouched at this horizon. -/
theorem unmarked {n : Nat} (le : n ≤ 42074112) {z : Cell} (x : z.1 ≤ -169) (y : 45 ≤ z.2) :
    (walk w blank n).symbols z = 0 := by
  have safe : ∀ i, i < n → permitted 3 (pos w blank i) = true :=
    fun i hi => west.from_blank.2 i (by omega)
  have off : permitted 3 z = false := by
    simp only [permitted,decide_eq_false_iff_not]
    omega
  exact GuardedReplay.untouched safe off

end AtlasFrontier.GainForty
