import LRPowers.Base

/-! A 100-comparison certificate for the entire gap between the pose
clock and the observation clock. Values are departure counts from blank,
read *before* the move, so they decode at every literal power. -/
namespace AtlasFrontier.LRPowers
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure TurmiteInterop.Replay TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
attribute [local irreducible] orbit
variable {k : Nat} (hk : 0 < k)

theorem imprimitive (h : 2 ≤ k) : AtlasCohort.primitive (rule k hk).turns = false := by
  rw [← Bool.not_eq_true,AtlasCohort.primitive_iff]
  exact fun bad => bad ⟨root,k,h,rfl⟩

theorem alternative (h : 2 ≤ k) : 2 < (ant (band k hk)).turns.length ∧
    Agrees (ant (band k hk)) 1 2 ∧ ¬ Agrees (ant (band k hk)) 1 1 := by
  have len : (ant (band k hk)).turns.length = k*root.turns.length := Tally.length root k hk
  have l (i : Nat) : TurmiteInterop.letter (ant (band k hk)) (i % (ant (band k hk)).turns.length) =
      TurmiteInterop.letter (PowerTransfer.word root) (i % 2) := by
    rw [len]; exact Tally.letter root k hk i
  refine ⟨by rw [len]; change 2 < k*2; omega,?_,?_⟩
  · intro i hi
    rw [l,l,show i=0 by omega]
  · intro bad
    have eq := bad 0 (by decide)
    rw [l,l] at eq
    contradiction

theorem classified (h : 2 ≤ k) :
    Classified (band k hk) TurmiteInterop.blank 10077 104 1 true := by
  have rot := (alternative hk h)
  exact LastFailure.classify (events hk) (by decide) (by change drift ≠ _;decide) (walk hk)
    (by simp only [band];decide +kernel) (Grouped.sound (key := (0,18)) (by simp only [band];decide +kernel))
    ((rotationTest_iff _ _).mpr ⟨2,by decide,rot.1,rot.2.1⟩)

private def old (a : Snapshot) := grid.read a.board a.cell

private def check (t x y : Nat) : Bool :=
  if t = 10075 then decide (x=3 ∧ y=5) else
  if t = 10076 then decide (x=7 ∧ y=9) else decide (x=y)

private def pairs : Nat → Nat → Snapshot → Snapshot → Bool
  | _, 0, _, _ => true
  | t, n+1, a, b => check t (old a) (old b) &&
    match Tally.advance grid root a, Tally.advance grid root b with
    | some x, some y => pairs (t+1) n x y
    | _, _ => false

include hk in
private theorem decode {t x y : Nat} (ok : check t x y = true) :
    (y % (k*2) = x % (k*2) ↔ k=1 ∨ t≠10075 ∧ t≠10076) := by
  unfold check at ok
  split at ok
  · obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
    have l : k=1 ∨ k=2 ∨ 3≤k := by omega
    rcases l with rfl|rfl|l <;> first | omega |
      (rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)];omega)
  split at ok
  · obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
    have l : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ 5≤k := by omega
    rcases l with rfl|rfl|rfl|rfl|l <;> first | omega |
      (rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)];omega)
  rw [of_decide_eq_true ok]
  omega

private theorem pairs_sound {T n : Nat} {a b : Snapshot}
    (x : Tally.Segment grid root initial a T)
    (y : Tally.Segment grid root initial b (T+104))
    (ok : pairs T n a b = true) (t : Nat) (lo : T ≤ t) (hi : t < T+n) :
    ((orbit (rule k hk) (t+104)).read = (orbit (rule k hk) t).read ↔
      k=1 ∨ t≠10075 ∧ t≠10076) := by
  induction n generalizing T a b with
  | zero => omega
  | succ n ih =>
    rw [pairs,Bool.and_eq_true] at ok
    by_cases eq : t=T
    · subst t
      rw [State.read,State.read,(x.state k hk).1,(y.state k hk).1,(x.state k hk).2.2,
        (y.state k hk).2.2]
      exact decode hk ok.1
    cases one : Tally.advance grid root a with
    | none => simp [one] at ok
    | some u =>
      cases two : Tally.advance grid root b with
      | none => simp [one,two] at ok
      | some v =>
        have step₁ : Tally.Segment grid root a u 1 := fun i h => Tally.advance_sound one i h
        have step₂ : Tally.Segment grid root b v 1 := fun i h => Tally.advance_sound two i h
        have second := y.append step₂
        rw [Nat.add_right_comm] at second
        exact ih (x.append step₁) second (by simpa [one,two] using ok.2) (by omega) (by omega)

theorem read_agreement {m t : Nat} (hm : 0 < m) (lo : 9977 ≤ t) :
    ((orbit (rule k hk) (t+104*m)).read = (orbit (rule k hk) t).read ↔
      k=1 ∨ t≠10075 ∧ t≠10076) := by
  cases m with
  | zero => omega
  | succ m =>
    have shiftRead : (orbit (rule k hk) (t+104*m.succ)).read =
        (orbit (rule k hk) (t+104)).read := by
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm]
      exact congrArg Reading.symbol (repeat_observe (events hk) _ (by omega) m)
    rw [shiftRead]
    by_cases hi : t < 10077
    · exact pairs_sound hk count9977 count10081 (n := 100) (by decide +kernel) t lo hi
    exact iff_of_true (congrArg Reading.symbol (events hk t (by omega))) (by omega)

def clock (k : Nat) := if k=1 then 9977 else 10077

theorem observations {q S : Nat} {v : Cell} (hq : 0 < q) :
    Translation.Events (rule k hk) v q S ↔ clock k ≤ S ∧ Allowed 104 drift q v := by
  by_cases one : k=1
  · subst k; exact root_clock.event_lags hq
  rw [clock,ite_eq_right one]
  constructor
  · intro e
    have allowed := ((positions hk (v := v) (S := S) hq).mp
      (fun t ht => congrArg Reading.cell (e t ht))).2
    refine ⟨?_,allowed⟩
    obtain ⟨m,hm,rfl,_⟩ := allowed
    by_cases lo : S ≤ 10076
    · have bad := (read_agreement hk hm (t := 10076) (by decide)).mp
        (congrArg Reading.symbol (e _ lo))
      omega
    omega
  · rintro ⟨lo,m,_,rfl,rfl⟩ t ht
    exact (repeat_observe (events hk) t (by omega) m).trans (by simp [translate,shift,scale])

end AtlasFrontier.LRPowers
