module

public import Tests.BusyAntFirstReads
public import Tests.BusyAntSeeds

/-!
# Recovering the standard highway geometry from a binary walk

Only the read word is supplied. The current pose gives a rigid placement.
At a positive onset the previous site cannot occur in the continuation.
Two blocks detect every excluded phase, including five late returns.
-/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Tests.BusyAnt
open Onset
open FirstReads (events Follows tailBlock oneBlock eligible)
open SmallSeeds (letters)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Rotate north to h and send the origin to u. -/
def place (u : Cell) (h : Side) (z : Cell) : Cell :=
  match h with
  | .north => (u.1+z.1,u.2+z.2)
  | .east => (u.1+z.2,u.2-z.1)
  | .south => (u.1-z.1,u.2-z.2)
  | .west => (u.1-z.2,u.2+z.1)

private def face (h : Side) (d : Side) : Side :=
  match d with
  | .north => h
  | .east => Parity.turnRight h
  | .south => opposite h
  | .west => Parity.turnLeft h

theorem place_injective (u : Cell) (h : Side) : Function.Injective (place u h) := by
  intro a b eq
  cases h <;> simp only [place,Prod.mk.injEq] at eq <;> apply Prod.ext <;> omega

private theorem moves (u z : Cell) (h d : Side) :
    neighbour (place u h z) (face h d) = place u h (neighbour z d) := by
  cases h <;> cases d <;>
    simp only [neighbour,place,face,Parity.turnRight,Parity.turnLeft,opposite,Prod.mk.injEq] <;>
    constructor <;> first | trivial | omega

private theorem turns (h d : Side) (r : Rotor) :
    Parity.turn r (face h d) = face h (Parity.turn r d) := by
  cases h <;> cases d <;> cases r <;> rfl

def reads (s : State) (t n : Nat) :=
  (List.range n).map fun i => if old binary s (t+i) = 0 then 'R' else 'L'

private theorem more (s : State) (t n : Nat) :
    reads s t (n+1) =
      (if old binary s t = 0 then 'R' else 'L') :: reads s (t+1) n := by
  unfold reads
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,show t+i.succ=t+1+i by omega]

private theorem read_turn {s : State} (ok : Valid binary s) (t : Nat) :
    letter binary (old binary s t) =
      if (if old binary s t = 0 then 'R' else 'L') = 'L' then .left else .right := by
  have lt : old binary s t < 2 := read_valid ok t
  rcases show old binary s t = 0 ∨ old binary s t = 1 by omega with h|h <;> rw [h] <;> decide

private theorem transport {s : State} (ok : Valid binary s) (u : Cell) (h : Side)
    (n t : Nat) (z : Cell) (d : Side) (x : pos binary s t = place u h z)
    (y : dir binary s t = face h d) :
    Follows (place u h) (walk binary s t) (events (z,d) (reads s t n)) := by
  induction n generalizing t z d with
  | zero => trivial
  | succ n ih =>
    rw [more,events]
    refine ⟨x,?_,?_⟩
    · change (((if old binary s t = 0 then 'R' else 'L') == 'L') = true ↔ old binary s t ≠ 0)
      by_cases zero : old binary s t = 0 <;> simp [zero]
    · let r : Rotor := if (if old binary s t = 0 then 'R' else 'L') = 'L' then .left else .right
      have dh : dir binary s (t+1) = face h (Parity.turn r d) := by
        rw [next_dir,read_turn ok,y,turns]
      exact ih (t+1) (neighbour z (Parity.turn r d)) (Parity.turn r d)
        (by rw [next_pos,x,dh,moves]) dh

def frame (s : State) (t : Nat) := place (pos binary s t) (dir binary s t)

theorem observed_events {s : State} (ok : Valid binary s) (t n : Nat) :
    Follows (frame s t) (walk binary s t) (events ((0,0),.north) (reads s t n)) := by
  apply transport ok
  · cases e : dir binary s t <;> simp [place]
  · rfl

private theorem doubled {s : State} {v : Cell} (rep : Repeats binary s 1 104 v) :
    reads s 1 (104+104) = letters s 1 ++ letters s 1 := by
  unfold reads letters
  rw [List.range_add,List.map_append,List.map_map]
  apply congrArg (List.append _)
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,show 1+(104+i)=1+i+104 by omega,(rep (1+i) (by omega)).2.2]

private theorem seen {s : State} {f : Cell → Cell} {z : Cell} {es : List FirstReads.Event}
    (follow : Follows f s es) (mem : z ∈ es.map Prod.fst) :
    ∃ i, pos binary s i = f z := by
  induction es generalizing s with
  | nil => simp at mem
  | cons e es ih =>
    obtain ⟨x,b⟩ := e
    obtain ⟨here,_,later⟩ := follow
    simp only [List.map_cons,List.mem_cons] at mem
    rcases mem with rfl|mem
    · exact ⟨0,here⟩
    · obtain ⟨i,hit⟩ := ih later mem
      exact ⟨1+i, by rw [pos,← join]; exact hit⟩

private theorem behind (s : State) : frame s 1 (0,-1) = s.cell := by
  unfold frame
  rw [show 1=0+1 by rfl,next_pos]
  change place (neighbour s.cell (dir binary s 1)) (dir binary s 1) (0,-1) = s.cell
  cases dir binary s 1 <;> simp only [place,neighbour] <;> apply Prod.ext <;> simp <;> omega

def twice (j : Nat) :=
  let w := cycle.rotateLeft j
  events ((0,0),.north) (w ++ w)

set_option maxHeartbeats 40000000 in
theorem return_table : ((List.range 104).all fun j =>
    decide (j ∈ eligible) || decide ((0,-1) ∈ (twice j).map Prod.fst)) = true := by
  decide +kernel

theorem eligible_of_entry {s : State} {j : Nat} {v : Cell}
    (ok : Valid binary s) (hj : j < 104) (word : letters s 1 = cycle.rotateLeft j)
    (entry : ObservationStart binary s 104 v 1) : j ∈ eligible := by
  have test := List.all_eq_true.mp return_table j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with yes|hit
  · exact yes
  have h := observed_events ok 1 (104+104)
  rw [doubled entry.1,word] at h
  obtain ⟨i,e⟩ := seen h hit
  rw [pos,join,behind] at e
  exact False.elim (last_of_entry (t := 0) ok entry (1+i) (by omega) e)

private theorem prior_char : ((List.range 104).all fun j =>
    decide ((cycle.rotateLeft j)[103]? = cycle[(j+103)%104]?)) = true := by decide +kernel

private theorem changed_read {s : State} {j : Nat} {v : Cell}
    (ok : Valid binary s) (hj : j < 104) (word : letters s 1 = cycle.rotateLeft j)
    (entry : ObservationStart binary s 104 v 1) :
    (cycle[(j+103)%104]? == some 'R') = true ↔ s.read ≠ 0 := by
  have ch := List.all_eq_true.mp prior_char j (List.mem_range.mpr hj)
  rw [decide_eq_true_eq,← word] at ch
  unfold letters at ch
  rw [List.getElem?_map,List.getElem?_range (by decide),Option.map_some] at ch
  rw [← ch]
  have ne : old binary s 104 ≠ s.read := (entry_boundary (t := 0) entry).2
  have a : old binary s 104 < 2 := read_valid ok _
  have b : s.read < 2 := ok s.cell
  change (some (if old binary s 104 = 0 then 'R' else 'L') == some 'R') = true ↔ _
  split <;> simp <;> omega

theorem actual_block {s : State} {t j : Nat} (ok : Valid binary s)
    (word : letters s t = cycle.rotateLeft j) :
    Follows (frame s t) (walk binary s t) (tailBlock j) := by
  unfold tailBlock
  rw [← word]
  exact observed_events ok t 104

theorem actual_one {s : State} {j : Nat} {v : Cell}
    (ok : Valid binary s) (hj : j < 104) (word : letters s 1 = cycle.rotateLeft j)
    (entry : ObservationStart binary s 104 v 1) :
    Follows (frame s 1) s (oneBlock j) :=
  ⟨(behind s).symm,changed_read ok hj word entry,actual_block ok word⟩

end TurmiteInterop.Tests.BusyAnt
