import GainForty.Records

/-! Keep a running certificate for a list of timed northwest records.
A stage is a guarded segment. The guard may consult the listed prefix
up to the first departure of the stage, never later entries. -/
namespace AtlasFrontier.GainForty.Records
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
set_option autoImplicit false

variable {w : Word} {p : Nat → Cell} {f : Replay.Frame} {cut : Int}
  {b c : Snapshot} {m n : Nat} {xs ys : Log}

/-- A proposed record starts a new stage. If there are several entries
for the same time, each must agree with the actual head. -/
def registered (xs : Log) (start finish : Nat) (head : Cell) : Bool :=
  xs.all fun e => decide (start ≤ e.1 → e.1 < finish → e = (start,head))

def verifyFirst (limit : Nat) (cut : Int) (xs : Log) : Bool :=
  xs.all fun e => decide (e.1 < limit ∧ e.2.1 ≤ cut) &&
    xs.all fun a => decide (a.1 < e.1 → a.2.1 ≤ e.2.1 → a.2.2 < e.2.2)

theorem first_sound (ok : verifyFirst n cut xs = true) : Irredundant n cut xs := by
  simp only [verifyFirst,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro e mem
  obtain ⟨⟨lt,left⟩,earlier⟩ := ok e mem
  refine ⟨lt,left,?_⟩
  rintro ⟨a,ha,time,x,y⟩
  have := earlier a ha time x
  omega

/-- A certificate for every departure below n, ignoring later proposed
entries until the first stage that can test them. -/
structure Scan (xs : Log) (cut : Int) (w : Word) (f : Replay.Frame)
    (n : Nat) (b : Snapshot) : Prop where
  reaches : Segment f w initial b n
  seen : ∀ e ∈ xs, e.1 < n → pos w blank e.1 = e.2
  explains : ∀ i, i < n → (pos w blank i).1 ≤ cut → Reported xs (i+1) (pos w blank i)

theorem Scan.start (checked : Segment f w initial b n)
    (old : Cover (pos w blank) n cut ys)
    (same : xs.filter (fun e => decide (e.1 < n)) = ys) : Scan xs cut w f n b := by
  subst ys
  refine ⟨checked,?_,?_⟩
  · intro e mem lt
    exact old.occurs e (List.mem_filter.mpr ⟨mem,decide_eq_true lt⟩)
  intro i lt left
  obtain ⟨e,mem,h⟩ := old.covers i lt left
  exact ⟨e,(List.mem_filter.mp mem).1,h⟩

theorem Scan.extend {allow : Cell → Bool}
    (a : Scan xs cut w f m b) (step : Guarded allow f w b c n)
    (seen : registered xs m (m+n) b.cell = true)
    (safe : ∀ z : Cell, z.1 ≤ cut → allow z = true → Reported xs (m+1) z) :
    Scan xs cut w f (m+n) c := by
  refine ⟨a.reaches.append step.segment,?_,?_⟩
  · intro e mem lt
    by_cases past : e.1 < m
    · exact a.seen e mem past
    simp only [registered,List.all_eq_true,decide_eq_true_eq] at seen
    rw [seen e mem (by omega) lt]
    exact congrArg State.cell a.reaches.from_blank.1
  intro i lt left
  by_cases past : i < m
  · exact a.explains i past left
  have ok := step.inside (i-m) (by omega)
  unfold pos at ok
  rw [← a.reaches.from_blank.1] at ok
  have join (j : Nat) : walk w (walk w blank m) j = walk w blank (m+j) := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (TurmiteInterop.step w) ih
  rw [join,show m+(i-m)=i by omega] at ok
  obtain ⟨e,mem,t,h⟩ := safe (pos w blank i) left ok
  exact ⟨e,mem,by omega,h⟩

theorem Scan.finish (a : Scan xs cut w f n b) (first : Irredundant n cut xs) :
    Cover (pos w blank) n cut xs :=
  ⟨fun e mem => a.seen e mem (first e mem).1,a.explains⟩

/-- The proposed times are exactly the first northwest records from
the history. Even the converse follows from the cover property alone. -/
theorem Cover.record_iff (h : Cover p n cut xs) (first : Irredundant n cut xs) (i : Nat) :
    (i,p i) ∈ xs ↔ i < n ∧ (p i).1 ≤ cut ∧ ¬ Hits p i (p i) := by
  constructor
  · intro mem
    obtain ⟨lt,left,no⟩ := first _ mem
    exact ⟨lt,left,fun found => no ((h.exact_log i (Nat.le_of_lt lt) _ left).mp found)⟩
  rintro ⟨lt,left,no⟩
  obtain ⟨⟨j,z⟩,mem,time,x,y⟩ := h.covers i lt left
  have posAt : p j = z := h.occurs _ mem
  subst z
  have same : j = i := by
    change j < i+1 at time
    exact Nat.le_antisymm (by omega) (Nat.le_of_not_lt fun before => no ⟨j,before,x,y⟩)
  subst j
  exact mem

end AtlasFrontier.GainForty.Records
