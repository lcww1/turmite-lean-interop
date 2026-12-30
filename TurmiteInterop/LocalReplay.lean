module

public import TurmiteInterop.SparseReplay

/-!
# Reusing a finite computation on another tape

A certificate records the duration, endpoint and a finite list covering
all departures. A target must match the initial phases on that list after
translation. All other cells can be arbitrary. The final landing need not
belong to the list. Repeated departures only need one entry.

The source is replayed once. A sparse target check reads and writes the
listed cells and compares the complete resulting snapshot. The semantic
transport theorem also works on infinite tapes, without a packing scheme.
-/
@[expose] public section
namespace TurmiteInterop.LocalReplay
open SparseReplay
set_option autoImplicit false

/-- A reusable computation. The footprint can contain extra sites. -/
structure Certificate (w : Word) (s t : State) (n : Nat) (sites : List Cell) : Prop where
  destination : walk w s n = t
  covered : ∀ i, i < n → pos w s i ∈ sites

variable {w : Word} {s t u : State} {n : Nat} {sites : List Cell} {v : Cell}

/-- The actual departures suffice, even with duplicates. For executable
reuse a smaller list of distinct sites is often convenient. -/
def departures (w : Word) (s : State) (n : Nat) : List Cell :=
  (List.range n).map (pos w s)

theorem of_walk (h : walk w s n = t) :
    Certificate w s t n (departures w s n) :=
  ⟨h,fun _ hi => List.mem_map_of_mem (List.mem_range.mpr hi)⟩

/-- Initial agreement on the translated footprint and incoming pose. -/
structure Match (s u : State) (sites : List Cell) (v : Cell) : Prop where
  cell : u.cell = shift v s.cell
  heading : u.heading = s.heading
  phases : ∀ z ∈ sites, u.symbols (shift v z) = s.symbols z

def unshift (v z : Cell) : Cell := (z.1-v.1,z.2-v.2)

@[simp] theorem unshift_shift (v z : Cell) : unshift v (shift v z) = z := by
  simp [unshift,shift]

@[simp] theorem shift_unshift (v z : Cell) : shift v (unshift v z) = z := by
  simp [unshift,shift]

/-- Overlay a translated local state on the target's original tape. -/
def splice (sites : List Cell) (v : Cell) (t u : State) : State :=
  ⟨shift v t.cell, t.heading, fun y =>
    if unshift v y ∈ sites then t.symbols (unshift v y) else u.symbols y⟩

theorem splice_inside (t u : State) {z : Cell} (mem : z ∈ sites) :
    (splice sites v t u).symbols (shift v z) = t.symbols z := by
  simp [splice,mem]

theorem splice_outside (t u : State) {y : Cell} (away : unshift v y ∉ sites) :
    (splice sites v t u).symbols y = u.symbols y := by
  simp [splice,away]

theorem Match.start (h : Match s u sites v) : splice sites v s u = u := by
  have board : (splice sites v s u).symbols = u.symbols := by
    funext y
    by_cases mem : unshift v y ∈ sites
    · have eq := h.phases _ mem
      rw [shift_unshift] at eq
      simpa [splice,mem] using eq.symm
    · exact splice_outside _ _ mem
  change State.mk (shift v s.cell) s.heading (splice sites v s u).symbols = _
  rw [board,← h.cell,← h.heading]

private theorem move (v z : Cell) (d : Side) :
    neighbour (shift v z) d = shift v (neighbour z d) := by
  cases d <;> apply Prod.ext <;> simp [shift,neighbour] <;> omega

theorem step_splice (w : Word) (s u : State) (v : Cell) (mem : s.cell ∈ sites) :
    step w (splice sites v s u) = splice sites v (step w s) u := by
  have same : (splice sites v s u).read = s.read := splice_inside s u mem
  simp only [step,same]
  simp only [splice,move]
  congr 1
  funext y
  by_cases hit : y = shift v s.cell
  · subst y; simp [mem]
  · have other : unshift v y ≠ s.cell := fun e => hit (by rw [← e,shift_unshift])
    simp [hit,other]

/-- Transport every prefix, including the final landing. -/
theorem Certificate.prefix (proof : Certificate w s t n sites)
    (h : Match s u sites v) {i : Nat} (le : i ≤ n) :
    walk w u i = splice sites v (walk w s i) u := by
  induction i with
  | zero => exact h.start.symm
  | succ i ih =>
    rw [walk,ih (by omega),step_splice w _ _ _ (proof.covered i le)]
    rfl

/-- Interior reads, headings and positions are preserved up to translation. -/
theorem Certificate.observation (proof : Certificate w s t n sites)
    (h : Match s u sites v) {i : Nat} (lt : i < n) :
    pos w u i = shift v (pos w s i) ∧ dir w u i = dir w s i ∧ old w u i = old w s i := by
  unfold pos dir old
  rw [proof.prefix h (Nat.le_of_lt lt)]
  exact ⟨rfl,rfl,splice_inside _ _ (proof.covered i lt)⟩

theorem Certificate.transport (proof : Certificate w s t n sites)
    (h : Match s u sites v) :
    walk w u n = splice sites v t u := by
  rw [proof.prefix h (Nat.le_refl n),proof.destination]

/-- Source-side mask with one bit per frame position. Ignoring extra sites
outside the frame prevents their truncated coordinates from marking a site. -/
def mask (f : Replay.Frame) : List Cell → Nat
  | [] => 0
  | z :: zs =>
    if f.Inside z then 2 ^ f.slot z ||| mask f zs else mask f zs

variable {f g : Replay.Frame} {a b c d : Snapshot}

theorem mask_iff {z : Cell} (inside : f.Inside z) :
    (mask f sites).testBit (f.slot z) = true ↔ z ∈ sites := by
  induction sites with
  | nil => simp [mask]
  | cons y ys ih =>
    by_cases hy : f.Inside y
    · have eq : f.slot y = f.slot z ↔ z = y :=
        ⟨fun h => (f.separate hy inside h).symm,fun h => h ▸ rfl⟩
      simp [mask,hy,Nat.testBit_or,Nat.testBit_two_pow,ih,eq]
    · have diff : z ≠ y := fun h => hy (h ▸ inside)
      simp [mask,hy,diff,ih]

/-- A source departure must be covered and pass the ordinary sparse step. -/
def run (f : Replay.Frame) (w : Word) (marked : Nat) : Nat → Snapshot → Option Snapshot
  | 0, a => some a
  | k+1, a =>
    if marked.testBit (f.slot a.cell) then
      (advance f w a).bind (run f w marked k)
    else none

def sourceCheck (f : Replay.Frame) (w : Word) (a : Snapshot) (n : Nat) (b : Snapshot)
    (sites : List Cell) : Bool :=
  decide (run f w (mask f sites) n a = some b)

private theorem tail (w : Word) (s : State) (i : Nat) :
    walk w s (i+1) = walk w (step w s) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (step w) ih

theorem run_sound (ok : run f w (mask f sites) n a = some b) :
    Segment f w a b n ∧ (∀ i, i < n → pos w (SparseReplay.decode f a) i ∈ sites) := by
  induction n generalizing a with
  | zero =>
    cases Option.some.inj ok
    exact ⟨⟨rfl,by omega⟩,by omega⟩
  | succ n ih =>
    rw [run] at ok
    split at ok
    next marked =>
      cases h : advance f w a with
      | none => simp [h] at ok
      | some e =>
        obtain ⟨inside,step_eq⟩ := advance_sound f h
        have first : Segment f w a e 1 := by
          refine ⟨step_eq,?_⟩
          intro i lt
          rw [show i = 0 by omega]
          exact inside
        obtain ⟨last,rest⟩ := ih (a := e) (by simpa [h] using ok)
        refine ⟨Nat.add_comm 1 n ▸ first.append last,?_⟩
        intro i lt
        cases i with
        | zero => exact (mask_iff inside).mp marked
        | succ i =>
          unfold pos
          rw [tail,step_eq]
          exact rest i (by omega)
    next => contradiction

theorem sourceSegment (ok : sourceCheck f w a n b sites = true) :
    Segment f w a b n :=
  (run_sound (of_decide_eq_true ok)).1

theorem source (ok : sourceCheck f w a n b sites = true) :
    Certificate w (SparseReplay.decode f a) (SparseReplay.decode f b) n sites :=
  ⟨(sourceSegment ok).destination,(run_sound (of_decide_eq_true ok)).2⟩

/-- Read and compare on the original target tape. Check each substituted
phase fits the target digit and every target write is in frame. -/
def fits (g : Replay.Frame) (s t : State) (v : Cell) (c : Snapshot) (z : Cell) : Bool :=
  decide (g.Inside (shift v z) ∧
    read g c.board (shift v z) = s.symbols z ∧ t.symbols z < 2 ^ g.bits)

/-- Write the source endpoint phases on the translated footprint, starting
from the target board. A duplicate site writes the same value twice. -/
def overlay (g : Replay.Frame) (t : State) (v : Cell) (base : Board) : List Cell → Board
  | [] => base
  | z :: zs => put g (overlay g t v base zs) (shift v z) (t.symbols z)

/-- The full target endpoint derived from a source endpoint. -/
def replace (g : Replay.Frame) (t : State) (sites : List Cell) (v : Cell)
    (c : Snapshot) : Snapshot :=
  ⟨shift v t.cell,t.heading,overlay g t v c.board sites⟩

/-- A hit checks only initial compatibility and replacement. It makes no
recursive call to the dynamics. -/
def check (g : Replay.Frame) (s t : State) (sites : List Cell) (v : Cell)
    (c d : Snapshot) : Bool :=
  decide (c.cell = shift v s.cell ∧ c.heading = s.heading) &&
    sites.all (fits g s t v c) && decide (replace g t sites v c = d)

theorem read_overlay (base : Board) (y : Cell)
    (safe : ∀ z ∈ sites, g.Inside (shift v z) ∧ t.symbols z < 2 ^ g.bits) :
    read g (overlay g t v base sites) y =
      if unshift v y ∈ sites then t.symbols (unshift v y) else read g base y := by
  induction sites with
  | nil => simp [overlay]
  | cons z zs ih =>
    have hz := safe z (by simp)
    rw [overlay,read_put _ _ _ _ _ hz.1 hz.2,ih (fun z' h => safe z' (by simp [h]))]
    by_cases hit : y = shift v z
    · subst y; simp
    · have other : unshift v y ≠ z := fun e => hit (by rw [← e,shift_unshift])
      simp [hit,other]

theorem decode_replace (c : Snapshot)
    (safe : ∀ z ∈ sites, g.Inside (shift v z) ∧ t.symbols z < 2 ^ g.bits) :
    SparseReplay.decode g (replace g t sites v c) =
      splice sites v t (SparseReplay.decode g c) := by
  simp only [SparseReplay.decode,replace,splice]
  congr 1
  funext y
  exact read_overlay c.board y safe

/-- Transport covers every target departure through the same duration.
The exact target board and pose allow ordinary segment composition. -/
theorem certify (proof : Certificate w s t n sites)
    (ok : check g s t sites v c d = true) : Segment g w c d n := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,fits] at ok
  obtain ⟨⟨⟨cell,heading⟩,good⟩,rfl⟩ := ok
  have matchTarget : Match s (SparseReplay.decode g c) sites v :=
    ⟨cell,heading,fun z mem => (good z mem).2.1⟩
  constructor
  · rw [proof.transport matchTarget,decode_replace]
    exact fun z mem => ⟨(good z mem).1,(good z mem).2.2⟩
  · intro i lt
    rw [(proof.observation matchTarget lt).1]
    exact (good _ (proof.covered i lt)).1

end TurmiteInterop.LocalReplay
