module

public import TurmiteInterop.LocalReplay
public import TurmiteInterop.Itinerary

/-!
# Reusing a computation when initial phases differ

The finite version of the sitewise phase choice in `Itinerary` checks
only the turns required by each site during this segment. Its visit
count fixes the final phase on the target tape. Initial agreement of
the actual phases is unnecessary, even at the first departure.
-/
@[expose] public section
namespace TurmiteInterop.TurnReplay
open SparseReplay Itinerary
set_option autoImplicit false

/-- A source coordinate paired with its number of departures. -/
abbrev Entry := Cell × Nat

structure Certificate (w : Word) (s t : State) (n : Nat) (xs : List Entry) : Prop where
  base : LocalReplay.Certificate w s t n (xs.map Prod.fst)
  tally : ∀ p ∈ xs, rank (pos w s) p.1 n = p.2

variable {w : Word} {s t u : State} {n i : Nat} {xs : List Entry} {v : Cell}
  {f g : Replay.Frame} {a b c d : Snapshot}

/-- The first j turns, starting from two phases at one site. -/
def agrees (w : Word) (a b j : Nat) : Bool :=
  decide (a < w.turns.length ∧ b < w.turns.length) &&
    (a == b || (List.range j).all (fun k =>
      letter w ((a+k) % w.turns.length) == letter w ((b+k) % w.turns.length)))

theorem agrees_iff {a b j : Nat} :
    agrees w a b j = true ↔
      a < w.turns.length ∧ b < w.turns.length ∧ ∀ k, k < j →
      letter w ((a+k) % w.turns.length) = letter w ((b+k) % w.turns.length) := by
  simp only [agrees,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨⟨ha,hb⟩,e|ok⟩
    · subst b; exact ⟨ha,hb,fun _ _ => rfl⟩
    · exact ⟨ha,hb,ok⟩
  · rintro ⟨ha,hb,ok⟩
    exact ⟨⟨ha,hb⟩,Or.inr ok⟩

/-- Only the listed sites need to have valid starting phases. -/
structure Match (w : Word) (s u : State) (xs : List Entry) (v : Cell) : Prop where
  cell : u.cell = shift v s.cell
  heading : u.heading = s.heading
  turns : ∀ p ∈ xs, agrees w (s.symbols p.1) (u.symbols (shift v p.1)) p.2 = true

/-- Positions and incoming headings correspond. Both tapes have advanced
by the same number of writes on each site. The target retains all cells
outside the translated footprint. -/
structure Result (w : Word) (s u : State) (xs : List Entry) (v : Cell) (i : Nat) : Prop where
  cell : pos w u i = shift v (pos w s i)
  heading : dir w u i = dir w s i
  phases : ∀ p ∈ xs, let k := rank (pos w s) p.1 i
    ink w s i p.1 = (s.symbols p.1 + k) % w.turns.length ∧
    ink w u i (shift v p.1) = (u.symbols (shift v p.1) + k) % w.turns.length
  quiet : ∀ y, (∀ p ∈ xs, y ≠ shift v p.1) → ink w u i y = u.symbols y

private theorem rank_mono (X : Nat → Cell) (z : Cell) (le : i ≤ n) :
    rank X z i ≤ rank X z n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; split <;> omega

theorem Certificate.prefix (h : Certificate w s t n xs) (m : Match w s u xs v) (le : i ≤ n) :
    Result w s u xs v i := by
  induction i with
  | zero =>
    refine ⟨m.cell,m.heading,?_,fun _ _ => rfl⟩
    intro p hp
    obtain ⟨ha,hb,_⟩ := agrees_iff.mp (m.turns p hp)
    exact ⟨(Nat.mod_eq_of_lt ha).symm,(Nat.mod_eq_of_lt hb).symm⟩
  | succ i ih =>
    have prev := ih (by omega)
    obtain ⟨p,hp,at_i⟩ := List.mem_map.mp (h.base.covered i le)
    have same : letter w (old w s i) = letter w (old w u i) := by
      have lt := rank_mono (pos w s) p.1 le
      rw [h.tally p hp,rank,ite_eq_left at_i] at lt
      have ok := (agrees_iff.mp (m.turns p hp)).2.2 _ lt
      change letter w (ink w s i (pos w s i)) = letter w (ink w u i (pos w u i))
      rw [prev.cell,← at_i,(prev.phases p hp).1,(prev.phases p hp).2]
      exact ok
    have face : dir w u (i+1) = dir w s (i+1) := by
      rw [next_dir,next_dir w s,prev.heading,same]
    refine ⟨?_,face,?_,?_⟩
    · rw [next_pos,next_pos w s,face,prev.cell,shift_neighbour]
    · intro q hq
      obtain ⟨src,dst⟩ := prev.phases q hq
      dsimp only
      rw [next_ink,next_ink w u,rank,prev.cell]
      by_cases hit : q.1 = pos w s i
      · have srcRead : old w s i = ink w s i q.1 := by rw [hit]; rfl
        have dstRead : old w u i = ink w u i (shift v q.1) := by
          rw [hit,← prev.cell]; rfl
        rw [ite_eq_left hit,ite_eq_left (congrArg (shift v) hit),ite_eq_left hit,srcRead,dstRead,src,dst,
          Nat.mod_add_mod,Nat.mod_add_mod,Nat.add_assoc,Nat.add_assoc]
        exact ⟨rfl,rfl⟩
      · have miss : shift v q.1 ≠ shift v (pos w s i) := fun e => hit (shift_injective v e)
        simp only [ite_eq_right hit,ite_eq_right miss,src,dst,and_self]
    · intro y away
      rw [next_ink,prev.cell,← at_i,ite_eq_right (away p hp)]
      exact prev.quiet y away

/-- Source-only sparse replay retaining the departures in reverse order. -/
def trace (f : Replay.Frame) (w : Word) (a : Snapshot) : Nat → Option (Snapshot × List Cell)
  | 0 => some (a,[])
  | k+1 => do
    let (e,ps) ← trace f w a k
    let next ← advance f w e
    return (next,e.cell::ps)

theorem trace_sound {ps : List Cell} (ok : trace f w a n = some (b,ps)) :
    Segment f w a b n ∧ ps = (LocalReplay.departures w (SparseReplay.decode f a) n).reverse := by
  induction n generalizing b ps with
  | zero =>
    simp [trace] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨⟨rfl,by omega⟩,rfl⟩
  | succ n ih =>
    cases hx : trace f w a n with
    | none => simp [trace,hx] at ok
    | some pair =>
      obtain ⟨e,ls⟩ := pair
      cases last : advance f w e with
      | none => simp [trace,hx,last] at ok
      | some exit =>
        simp [trace,hx,last] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨first,eq⟩ := ih hx
        obtain ⟨inside,step_eq⟩ := advance_sound f last
        have final : Segment f w e exit 1 := by
          refine ⟨step_eq,?_⟩
          intro i lt
          rw [show i = 0 by omega]
          exact inside
        refine ⟨first.append final,?_⟩
        rw [eq]
        simp [LocalReplay.departures,List.range_succ,pos,first.destination]
        rfl

theorem count_eq (w : Word) (s : State) (n : Nat) (z : Cell) :
    (LocalReplay.departures w s n).reverse.count z = rank (pos w s) z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : (LocalReplay.departures w s (n+1)).reverse =
        pos w s n :: (LocalReplay.departures w s n).reverse := by
      simp [LocalReplay.departures,List.range_succ]
    by_cases e : z = pos w s n
    · subst z; simp [eq,rank] at ih ⊢; exact ih
    · simp [eq,rank,ih,e,Ne.symm e]

/-- Every departure must be covered. Every proposed multiplicity must
equal its actual count, including repeated visits to one site. -/
def sourceCheck (f : Replay.Frame) (w : Word) (a : Snapshot) (n : Nat) (b : Snapshot)
    (xs : List Entry) : Bool :=
  match trace f w a n with
  | none => false
  | some (last,ps) =>
    decide (last = b) && ps.all (fun z => decide (z ∈ xs.map Prod.fst)) &&
      xs.all (fun p => ps.count p.1 == p.2)

theorem source_sound (h : sourceCheck f w a n b xs = true) :
    Segment f w a b n ∧
    Certificate w (SparseReplay.decode f a) (SparseReplay.decode f b) n xs := by
  unfold sourceCheck at h
  split at h
  · contradiction
  next e ps ok =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,covered⟩,counts⟩ := h
    obtain ⟨seg,eq⟩ := trace_sound ok
    subst ps
    refine ⟨seg,⟨⟨seg.destination,?_⟩,?_⟩⟩
    · intro i lt
      exact covered _ (List.mem_reverse.mpr ((LocalReplay.of_walk seg.destination).covered i lt))
    · intro p hp
      rw [← count_eq]
      exact counts p hp

theorem sourceSegment (h : sourceCheck f w a n b xs = true) : Segment f w a b n :=
  (source_sound h).1

theorem source (h : sourceCheck f w a n b xs = true) :
    Certificate w (SparseReplay.decode f a) (SparseReplay.decode f b) n xs :=
  (source_sound h).2

/-- The target's own initial phase is incremented according to the
source visit count. A source endpoint phase may be different. -/
def value (g : Replay.Frame) (w : Word) (v : Cell) (c : Snapshot) (p : Entry) : Nat :=
  (SparseReplay.read g c.board (shift v p.1) + p.2) % w.turns.length

def fits (g : Replay.Frame) (w : Word) (s : State) (v : Cell) (c : Snapshot) (p : Entry) : Bool :=
  decide (g.Inside (shift v p.1) ∧ value g w v c p < 2 ^ g.bits) &&
    agrees w (s.symbols p.1) (SparseReplay.read g c.board (shift v p.1)) p.2

def overlay (g : Replay.Frame) (w : Word) (v : Cell) (c : Snapshot) : List Entry → Board
  | [] => c.board
  | p :: ps => put g (overlay g w v c ps) (shift v p.1) (value g w v c p)

def replace (g : Replay.Frame) (w : Word) (t : State) (xs : List Entry) (v : Cell)
    (c : Snapshot) : Snapshot :=
  ⟨shift v t.cell,t.heading,overlay g w v c xs⟩

/-- A cache hit performs finite turn comparisons and one target write
per table entry. No target walk is unfolded in this Boolean. -/
def check (g : Replay.Frame) (w : Word) (s t : State) (xs : List Entry)
    (v : Cell) (c d : Snapshot) : Bool :=
  decide (c.cell = shift v s.cell ∧ c.heading = s.heading) &&
  xs.all (fits g w s v c) && decide (replace g w t xs v c = d)

/-- Duplicates are harmless when every entry specifies the correct value. -/
theorem read_overlay {final : Cell → Nat} (y : Cell)
    (inside : ∀ p ∈ xs, g.Inside (shift v p.1) ∧ value g w v c p < 2 ^ g.bits ∧
      final (shift v p.1) = value g w v c p)
    (away : (∀ p ∈ xs, y ≠ shift v p.1) → final y = SparseReplay.read g c.board y) :
    final y = SparseReplay.read g (overlay g w v c xs) y := by
  induction xs with
  | nil => exact away (by simp)
  | cons p ps ih =>
    have hp := inside p (by simp)
    rw [overlay,read_put _ _ _ _ _ hp.1 hp.2.1]
    by_cases hit : y = shift v p.1
    · simp [hit,hp.2.2]
    · rw [ite_eq_right hit]
      refine ih (fun q hq => inside q (by simp [hq])) (fun quiet => away ?_)
      intro q hq
      rcases List.mem_cons.mp hq with e|h
      · subst q; exact hit
      · exact quiet q h

theorem match_of_check (ok : check g w s t xs v c d = true) :
    Match w s (SparseReplay.decode g c) xs v := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,fits] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,fun p mem => (ok.1.2 p mem).2⟩

theorem certify (h : Certificate w s t n xs) (ok : check g w s t xs v c d = true) :
    Segment g w c d n := by
  have m := match_of_check ok
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,fits] at ok
  obtain ⟨⟨_,good⟩,rfl⟩ := ok
  have result := h.prefix m (Nat.le_refl n)
  constructor
  · have finish := result.cell
    unfold pos at finish
    rw [h.base.destination] at finish
    have face := result.heading
    unfold dir at face
    rw [h.base.destination] at face
    have board : (walk w (SparseReplay.decode g c) n).symbols =
        SparseReplay.read g (overlay g w v c xs) := by
      funext y
      refine read_overlay y ?_ (result.quiet y)
      intro p hp
      have eq := (result.phases p hp).2
      rw [h.tally p hp] at eq
      exact ⟨(good p hp).1.1,(good p hp).1.2,eq⟩
    change _ = State.mk (shift v t.cell) t.heading (SparseReplay.read g (overlay g w v c xs))
    rw [← finish,← face,← board]
  · intro i lt
    rw [(h.prefix m (Nat.le_of_lt lt)).cell]
    obtain ⟨p,hp,at_i⟩ := List.mem_map.mp (h.base.covered i lt)
    rw [← at_i]
    exact (good p hp).1.1

end TurmiteInterop.TurnReplay
