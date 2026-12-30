import LastFailure.Visit
import Corner.Tail

/-! Compare two blank segments one period apart. Only the part between
pose alignment and the first full observation needs a paired replay. -/
namespace AtlasFrontier.Short62
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier TurmiteInterop.Replay
set_option autoImplicit false
variable {b : Zone} {A T p i n : Nat} {f : Frame} {a c : Snapshot}
attribute [local irreducible] orbit

def Aligned (b : Zone) (p i : Nat) :=
  (orbit b.word (i+p)).cell = shift b.drift 1 (orbit b.word i).cell

def SameHead (b : Zone) (p i : Nat) :=
  (orbit b.word (i+p)).heading = (orbit b.word i).heading

def Seen (b : Zone) (p i : Nat) :=
  (orbit b.word (i+p)).observe = translate b.drift 1 (orbit b.word i).observe

private theorem pose (u : Seen b p i) : Aligned b p i ∧ SameHead b p i :=
  ⟨congrArg Reading.cell u,congrArg Reading.heading u⟩

/-- Check the interior in one pass, including the case of length zero. -/
def paired (b : Zone) (f : Frame) : Nat → Snapshot → Snapshot → Bool
  | 0, _, _ => true
  | k+1, x, y =>
    decide (y.cell = shift b.drift 1 x.cell ∧ y.heading = x.heading) &&
    match f.advance (ant b) x, f.advance (ant b) y with
    | some u, some v => paired b f k u v
    | _, _ => false

private theorem inj {x y : Side} (e : PowerTransfer.side x = PowerTransfer.side y) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem moved (u : f.Segment (ant b) initial a i) (v : f.Segment (ant b) initial c (i+p))
    (test : c.cell = shift b.drift 1 a.cell ∧ c.heading = a.heading) :
    Aligned b p i ∧ SameHead b p i := by
  obtain ⟨x,g,_⟩ := Comparison.state_at u
  obtain ⟨y,k,_⟩ := Comparison.state_at v
  exact ⟨by unfold Aligned; rw [x,y]; exact test.1,inj (by rw [g,k]; exact test.2)⟩

theorem paired_sound (early : f.Segment (ant b) initial a i)
    (late : f.Segment (ant b) initial c (i+p)) (ok : paired b f n a c = true) :
    ∀ t, i ≤ t → t < i+n → Aligned b p t ∧ SameHead b p t := by
  induction n generalizing i a c with
  | zero => intro t; omega
  | succ n ih =>
    rw [paired,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro t lo hi
    rcases Nat.eq_or_lt_of_le lo with rfl|lt
    · exact moved early late ok.1
    cases ha : f.advance (ant b) a with
    | none => simp [ha] at ok
    | some x =>
      cases hc : f.advance (ant b) c with
      | none => simp [ha,hc] at ok
      | some y =>
        have u := early.append (Frame.run_sound (by simp [Frame.run,ha] : f.run (ant b) 1 a = some x))
        have v := late.append (Frame.run_sound (by simp [Frame.run,hc] : f.run (ant b) 1 c = some y))
        rw [Nat.add_right_comm i p 1] at v
        exact ih u v (by simpa [ha,hc] using ok.2) t lt (by omega)

structure Boundary (b : Zone) (p A T : Nat) : Prop where
  ordered : A+1 ≤ T
  before : ¬ Aligned b p (A-1)
  aligned : Aligned b p A ∧ ¬ SameHead b p A
  middle : ∀ t, A+1 ≤ t → t < T → Aligned b p t ∧ SameHead b p t
  previous : ¬ Seen b p (T-1)

theorem misaligned (u : f.Segment (ant b) initial a i) (v : f.Segment (ant b) initial c (i+p))
    (test : c.cell ≠ shift b.drift 1 a.cell) : ¬ Aligned b p i := by
  unfold Aligned
  rw [(Comparison.state_at u).1,(Comparison.state_at v).1]
  exact test

theorem first (u : f.Segment (ant b) initial a i) (v : f.Segment (ant b) initial c (i+p))
    (test : c.cell = shift b.drift 1 a.cell ∧ c.heading ≠ a.heading) :
    Aligned b p i ∧ ¬ SameHead b p i := by
  refine ⟨?_,fun e => test.2 ?_⟩
  · unfold Aligned
    rw [(Comparison.state_at u).1,(Comparison.state_at v).1]
    exact test.1
  unfold SameHead at e
  rw [← (Comparison.state_at v).2.1,← (Comparison.state_at u).2.1,e]

theorem different (u : f.Segment (ant b) initial a i) (v : f.Segment (ant b) initial c (i+p))
    (test : c.heading ≠ a.heading ∨ (f.decode c).read ≠ (f.decode a).read) :
    ¬ Seen b p i := by
  intro h
  obtain ⟨x,g,z⟩ := Comparison.state_at u
  obtain ⟨y,k,r⟩ := Comparison.state_at v
  rcases test with no|no
  · apply no
    have e := (pose h).2
    unfold SameHead at e
    rw [← k,← g,e]
  · apply no
    have e : (orbit b.word (i+p)).read = (orbit b.word i).read := congrArg Reading.symbol h
    unfold State.read at e
    rw [x,y,z,r] at e
    exact e

theorem Boundary.onsets (bd : Boundary b p A T) (tr : Translation.Events b.word b.drift p T) :
    (∀ S, Translation.Positions b.word b.drift p S ↔ A ≤ S) ∧
    (∀ S, Translation.Poses b.word b.drift p S ↔ A+1 ≤ S) ∧
    (∀ S, Translation.Events b.word b.drift p S ↔ T ≤ S) := by
  have both (t) (ht : A+1 ≤ t) : Aligned b p t ∧ SameHead b p t := by
    by_cases he : t < T
    · exact bd.middle t ht he
    exact pose (tr t (by omega))
  refine ⟨fun S => ⟨?_,?_⟩,fun S => ⟨?_,?_⟩,fun S => ⟨?_,?_⟩⟩
  · intro h
    exact Nat.le_of_not_lt (fun e => bd.before (h _ (by omega)))
  · intro h t ht
    rcases Nat.eq_or_lt_of_le (Nat.le_trans h ht) with rfl|lt
    · exact bd.aligned.1
    exact (both t lt).1
  · intro h
    exact Nat.le_of_not_lt (fun e => bd.aligned.2 (h _ (by omega)).2)
  · exact fun h t ht => both t (by omega)
  · intro h
    exact Nat.le_of_not_lt (fun e => bd.previous (h _ (by omega)))
  exact fun h t ht => tr t (by omega)

end AtlasFrontier.Short62
