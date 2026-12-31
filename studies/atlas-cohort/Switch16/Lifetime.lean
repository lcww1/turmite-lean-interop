import Switch16.Twins
import Switch16.CodaData
import Switch16.Clear

/-! The sole two-departure extremum at 2^24 is temporary. -/
namespace AtlasFrontier.SwitchGuard.Coda
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

private theorem inc (X : Nat → Cell) (z : Cell) {m n : Nat} (le : m ≤ n) :
    rank X z m ≤ rank X z n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; split <;> omega

private theorem strict (X : Nat → Cell) {z : Cell} {m n : Nat} (lt : m < n) (atM : X m = z) :
    rank X z m < rank X z n := by
  have h := inc X z lt
  rw [rank,ite_eq_left atM.symm] at h
  exact h

/-- Exhaust two known visits using just the count at the far end. -/
theorem two_only {X : Nat → Cell} {z : Cell} {a b n : Nat}
    (ha : X a = z) (hb : X b = z) (ab : a < b) (bn : b < n)
    (total : rank X z n = 2) {i : Nat} (lt : i < n) :
    X i = z ↔ i = a ∨ i = b := by
  refine ⟨fun eq => ?_,fun h => h.elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩
  have := strict X ab ha
  have := strict X bn hb
  by_cases lo : i < a
  · have := strict X lo eq
    omega
  by_cases hi : b < i
  · have := strict X hi hb
    have := strict X lt eq
    omega
  by_cases middle : a < i ∧ i < b
  · have := strict X middle.1 ha
    have := strict X middle.2 eq
    omega
  omega

def mark : Cell := (376,341)
def state := decode thin at17276019

theorem returns (i : Nat) (hi : i ≤ 217) :
    pos word state i = mark ↔ i = 84 ∨ i = 216 := by
  have ok : ((List.range 218).all fun j =>
    decide (pos word state j = mark ↔ j = 84 ∨ j = 216)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr (by omega)))

theorem turns :
    (walk word state 84).read = 2 ∧ (walk word state 216).read = 3 ∧
    pos word state 217 = (376,340) := by decide +kernel

attribute [local irreducible] walk
variable (progress : Advance.Run) (e : walk word blank 15728640 = decode thin Sixteenth.at15728640)
  (next : Guarded clear thin word at16777216 at17276019 498803)

include next progress in
theorem reaches : walk word blank 17276019 = state := by
  rw [show 17276019 = 16777216+498803 by decide,← join,
    Advance.prefix16 progress]
  exact next.segment.destination

include next progress in
theorem open_region (i : Nat) (lo : 16777216 ≤ i) (hi : i < 17276019) :
    ¬ Beyond true false mark (pos word blank i) := by
  have h := next.inside (i-16777216) (by omega)
  change clear (pos word (decode thin Sixteenth.at16777216) (i-16777216)) = true at h
  rw [← Advance.prefix16 progress,pos,join,show 16777216+(i-16777216) = i by omega] at h
  simp only [clear,decide_eq_true_eq] at h
  simp only [mark,Beyond,orient,ite_true,Bool.false_eq_true,ite_false,pos]
  omega

include progress e next

theorem prior (i : Nat) (hi : i < 17276019) :
    pos word blank i = mark ↔ i = 16329027 ∨ i = 16329031 := by
  by_cases lt : i < 16777216
  · exact two_only (Twins.marks e).1 (Twins.marks e).2 (by decide) (by decide)
      (Advance.exception progress).2 lt
  exact iff_of_false (fun eq => open_region progress next i (by omega) hi
    (by rw [eq]; exact ⟨Int.le_refl _,Int.le_refl _⟩)) (by omega)

theorem four (i : Nat) (hi : i ≤ 17276236) :
    pos word blank i = mark ↔ i = 16329027 ∨ i = 16329031 ∨ i = 17276103 ∨ i = 17276235 := by
  by_cases lt : i < 17276019
  · rw [prior progress e next i lt]; omega
  have h := returns (i-17276019) (by omega)
  rw [← reaches progress next,pos,join,show 17276019+(i-17276019)=i by omega] at h
  rw [pos,h]; omega

/-- The exact interval of southeast extremality, including the first
landing. Once the lower competitor appears it witnesses loss forever. -/
theorem lifetime (t : Nat) :
    Extreme true false (Reached word t) mark ↔ 16329027 ≤ t ∧ t < 17276019 := by
  constructor
  · rintro ⟨⟨i,le,hit⟩,ext⟩
    have bound : t < 17276019 := by
      apply Classical.byContradiction
      intro h
      have point : pos word blank 17276019 = (376,331) := by
        rw [pos,reaches progress next]
        rfl
      have eq := ext (376,331) ⟨17276019,by omega,point⟩
        (by unfold Beyond orient mark; decide)
      exact absurd eq (by decide)
    have := (prior progress e next i (by omega)).mp hit
    omega
  · rintro ⟨le,lt⟩
    refine ⟨⟨16329027,le,(Twins.marks e).1⟩,?_⟩
    rintro y ⟨i,hi,rfl⟩ beyond
    by_cases early : i < 16777216
    · exact (Advance.exception progress).1.2 _ ⟨i,by omega,rfl⟩ beyond
    exact (open_region progress next i (by omega) (by omega) beyond).elim

end AtlasFrontier.SwitchGuard.Coda
