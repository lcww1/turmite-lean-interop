module

public import TurmiteInterop.SegmentedReplay

/-!
# Transfer a blank prefix from its endpoint alone

One move can raise the sum of phases over distinct sites by at most
one. A sum equal to the elapsed time therefore accounts for every move
and rules out every wrap. Each turn used a phase strictly smaller than
its site's final value. Agreement on that range suffices to transport
the complete run, without reducing either walk again.
-/
@[expose] public section
namespace TurmiteInterop.SeedTransfer
set_option autoImplicit false

def total (s : State) (sites : List Cell) : Nat :=
  (sites.map s.symbols).sum

variable {sites : List Cell} {w w' : Word} {s : State} {n t k : Nat}

private theorem outside (h : s.cell ∉ sites) :
    total (step w s) sites = total s sites := by
  unfold total
  congr 1
  apply List.map_congr_left
  intro z hz
  have ne : z ≠ s.cell := fun eq => h (eq ▸ hz)
  simp [step,ne]

private theorem inside (nd : sites.Nodup) (h : s.cell ∈ sites) :
    total (step w s) sites + s.read =
      total s sites + (s.read+1) % w.turns.length := by
  induction sites with
  | nil => simp at h
  | cons z zs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.mem_cons] at h
    have cons (q : State) : total q (z::zs) = q.symbols z + total q zs := rfl
    rw [cons,cons]
    rcases h with eq|mem
    · subst z
      rw [outside fresh]
      have head : (step w s).symbols s.cell = (s.read+1) % w.turns.length := by
        simp [step]
      rw [head]
      unfold State.read
      omega
    · have ne : z ≠ s.cell := fun eq => fresh (eq.symm ▸ mem)
      have head : (step w s).symbols z = s.symbols z := by simp [step,ne]
      rw [head]
      have := ih tail mem
      omega

theorem total_step_le (w : Word) (s : State) (nd : sites.Nodup) :
    total (step w s) sites ≤ total s sites + 1 := by
  by_cases h : s.cell ∈ sites
  · have := inside (w := w) nd h
    have bound := Nat.mod_le (s.read+1) w.turns.length
    omega
  · rw [outside h]
    omega

theorem total_le (w : Word) (nd : sites.Nodup) (n : Nat) :
    total (walk w blank n) sites ≤ n := by
  induction n with
  | zero =>
    clear nd
    induction sites with
    | nil => exact Nat.le_refl _
    | cons z zs ih => simpa [walk,total,blank] using ih
  | succ n ih =>
    rw [walk]
    exact Nat.le_trans (total_step_le w _ nd) (Nat.succ_le_succ ih)

/-- Every departure was recorded, and its write increased the phase
by exactly one. There is no requirement on the final landing. -/
theorem exact_write (nd : sites.Nodup) (sum : total (walk w blank n) sites = n)
    (lt : t < n) :
    pos w blank t ∈ sites ∧ (old w blank t + 1) % w.turns.length = old w blank t + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [walk] at sum
    have prev := total_le w nd n
    have bound := total_step_le w (walk w blank n) nd
    by_cases earlier : t < n
    · exact ih (by omega) earlier
    have eq : t = n := by omega
    subst t
    have mem : (walk w blank n).cell ∈ sites := by
      apply Classical.byContradiction
      intro no
      rw [outside no] at sum
      omega
    refine ⟨mem,?_⟩
    have := inside (w := w) nd mem
    unfold old
    omega

theorem read_lt_final (nd : sites.Nodup) (sum : total (walk w blank n) sites = n)
    (lt : t < n) : old w blank t < ink w blank n (pos w blank t) := by
  have inc (i : Nat) (hi : i < n) (z : Cell) :
      ink w blank (i+1) z =
        if z = pos w blank i then ink w blank i z + 1 else ink w blank i z := by
    have h := (exact_write nd sum hi).2
    unfold old at h
    simp only [ink,walk,step,h,pos]
    split
    · next eq => rw [eq]; rfl
    · rfl
  have aux (i : Nat) (lo : t < i) (hi : i ≤ n) :
      old w blank t < ink w blank i (pos w blank t) := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [inc i (by omega)]
      by_cases earlier : t < i
      · have := ih earlier (by omega)
        split <;> omega
      · have eq : t = i := by omega
        subst i
        rw [ite_eq_left (Eq.refl _)]
        exact Nat.lt_succ_self _
  exact aux n lt (Nat.le_refl _)

/-- The endpoint and a finite phase bound force equality of all states
up to and including the endpoint, with unrestricted positions on the grid. -/
theorem walk_eq (nd : sites.Nodup) (sum : total (walk w blank n) sites = n)
    (bound : ∀ z ∈ sites, ink w blank n z ≤ k)
    (len : w.turns.length = w'.turns.length)
    (agree : ∀ i, i < k → letter w i = letter w' i)
    (le : t ≤ n) : walk w' blank t = walk w blank t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have lt : t < n := le
    have mem := (exact_write nd sum lt).1
    have same := agree _ (Nat.lt_of_lt_of_le (read_lt_final nd sum lt) (bound _ mem))
    unfold letter old at same
    rw [walk,walk,ih (by omega)]
    simp only [step,same,len]

/-- Check just the supplied endpoint, the site list and the two words.
The source proof which authenticates this endpoint is supplied separately. -/
def check (f : Replay.Frame) (w w' : Word) (b : Replay.Snapshot)
    (n k : Nat) (sites : List Cell) : Bool :=
  decide (w.turns.length = w'.turns.length) &&
  (List.range k).all (fun i => decide (letter w i = letter w' i)) &&
  decide sites.Nodup &&
  decide (total (f.decode b) sites = n) &&
  sites.all (fun z => decide ((f.decode b).symbols z ≤ k))

variable {f : Replay.Frame} {b : Replay.Snapshot}

theorem sound (src : f.Segment w Replay.initial b n)
    (ok : check f w w' b n k sites = true) (le : t ≤ n) :
    walk w' blank t = walk w blank t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨len,agree⟩,nd⟩,sum⟩,bound⟩ := ok
  have endState := src.destination
  rw [Replay.Frame.start] at endState
  apply walk_eq nd (by rwa [endState]) (k := k) _ len _ le
  · intro z hz
    unfold ink
    rw [endState]
    exact bound z hz
  · intro i hi
    exact agree i (List.mem_range.mpr hi)

/-- Preserve the same frame, packed destination and number of moves.
The only traversal in the check is over letters and endpoint sites. -/
theorem certify (src : f.Segment w Replay.initial b n)
    (ok : check f w w' b n k sites = true) : f.Segment w' Replay.initial b n := by
  constructor
  · rw [Replay.Frame.start,sound src ok (Nat.le_refl _),← src.destination,Replay.Frame.start]
  · intro i hi
    have h := src.bounded i hi
    unfold pos at h ⊢
    rw [Replay.Frame.start] at h ⊢
    rw [sound src ok (Nat.le_of_lt hi)]
    exact h

end TurmiteInterop.SeedTransfer
