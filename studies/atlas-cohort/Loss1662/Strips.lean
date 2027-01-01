import Loss1662.Partition

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

/-- Exactly the starts with a nonempty intersection erased by the waits.
An eraser of 67 represents the entire remaining ray. -/
structure Strip where
  lo : Nat
  stop : Nat
  erasers : List Nat
  left : List Nat
  right : List Nat

def strips : List Strip := [
  ⟨3750,3760,(List.range' 15 5) ++ (List.range' 29 10),[],[]⟩,
  ⟨3868,4020,(List.range' 15 5) ++ (List.range' 29 10),[],[]⟩,
  ⟨4020,4128,(List.range' 15 4) ++ (List.range' 29 9),[],[]⟩,
  ⟨4128,4130,(List.range' 15 5) ++ (List.range' 29 10),[],[]⟩,
  ⟨5060,5310,[],[22],[23]⟩,
  ⟨5320,5430,[],[22],[23]⟩,
  ⟨5430,5570,[22],[],[]⟩,
  ⟨5580,5688,[22],[],[]⟩,
  ⟨5950,6090,(List.range' 15 2) ++ [18] ++ (List.range' 21 47),[],[]⟩,
  ⟨6090,6100,(List.range' 15 2) ++ (List.range' 21 47),[],[]⟩,
  ⟨6880,6988,[20] ++ (List.range' 22 4),[15,16,17,18,19,21],List.range' 26 42⟩,
  ⟨6988,6990,(List.range' 18 50),[],[]⟩,
  ⟨7130,7140,(List.range' 17 9),[16],List.range' 26 42⟩,
  ⟨7140,7248,[19] ++ (List.range' 21 5),[17,18,20],List.range' 26 42⟩,
  ⟨7248,7250,(List.range' 17 9),[16],List.range' 26 42⟩,
  ⟨7250,7390,(List.range' 16 10),[],[]⟩,
  ⟨7390,7400,(List.range' 16 9),[15],[25]⟩,
  ⟨7508,7510,(List.range' 16 9),[15],[25]⟩,
  ⟨7510,7650,(List.range' 15 10),[],[]⟩,
  ⟨7660,7768,(List.range' 15 9),[],[]⟩,
  ⟨8288,8290,(List.range' 15 53),[],[]⟩]

def Strip.Has (b : Strip) (i : Nat) := b.lo ≤ i ∧ i < b.stop

def Span.loss (s : Span) := decide (2 ≤ s.ms.length ∧ s.shared ≠ [] ∧ s.kept = [])

def Strip.matching (b : Strip) (s : Span) :=
  decide (b.lo ≤ s.lo ∧ s.stop ≤ b.stop) && s.loss && b.erasers == s.cuts

private theorem link : (book.all fun s =>
    (strips.all fun b => decide (b.stop ≤ s.lo ∨ s.stop ≤ b.lo) || b.matching s) &&
    (!s.loss || strips.any fun b => b.matching s)) = true := by decide +kernel

private theorem limits : (strips.all fun b =>
    decide (1270 ≤ b.lo ∧ b.lo < b.stop ∧ b.stop ≤ 18688)) = true := by decide +kernel

variable {s : Span} {T i m : Nat} (c : Entry T)

include c in
theorem where_loss (mem : s ∈ book) (h : s.Has i) : Loss T i ↔ s.loss := by
  have ⟨a,g⟩ := validated mem
  simp only [Span.loss,decide_eq_true_eq]
  by_cases n : 2 ≤ s.ms.length
  · rw [lost c a h (facts g n) n];simp [n]
  simp only [Loss,← constant a h,n,false_and]

theorem on_strip {b : Strip} (mem : b ∈ strips) (h : b.Has i) :
    ∃ s ∈ book, s.Has i ∧ (s.loss = true ∧ b.erasers = s.cuts) := by
  have bnd := of_decide_eq_true (List.all_eq_true.mp limits _ mem)
  unfold Strip.Has at h
  obtain ⟨s,ms,a⟩ := cover partition (by omega : 1270 ≤ i) (by omega)
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp link _ ms)).1 _ mem
  simp only [Strip.matching,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  unfold Span.Has at a
  rcases hit with no|⟨⟨_,l⟩,e⟩
  · omega
  exact ⟨s,ms,a,l,e⟩

include c

theorem exactly : Loss T i ↔ ∃ b ∈ strips, b.Has i := by
  constructor
  · intro loss
    obtain ⟨s,ms,h,n⟩ := locate loss.1
    have l := (where_loss c ms h).mp loss
    have e := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp link _ ms)).2
    simp only [l,Bool.not_true,Bool.false_or,List.any_eq_true,Strip.matching,Bool.and_eq_true,
      decide_eq_true_eq] at e
    obtain ⟨b,mem,⟨⟨a,d⟩,_⟩,_⟩ := e
    exact ⟨b,mem,by unfold Strip.Has; unfold Span.Has at h; omega⟩
  rintro ⟨b,mem,h⟩
  obtain ⟨s,ms,a,l,_⟩ := on_strip mem h
  exact (where_loss c ms a).mpr l

theorem erasers {b : Strip} (mem : b ∈ strips) (h : b.Has i) :
    Removes T i m ↔ 0 < m ∧ min m 67 ∈ b.erasers := by
  obtain ⟨s,ms,a,l,r⟩ := on_strip mem h
  obtain ⟨b1,b2⟩ := validated ms
  have n := (of_decide_eq_true l).1
  rw [r]
  exact removes c b1 a (facts b2 n) n

end AtlasFrontier.LastFailure.Loss1662
