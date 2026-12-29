module

public import TurmiteInterop.SegmentedReplay

/-!
# Exact replay with sparse tiled checkpoints

A 16 × 16 tile stores phase digits using the same bit update as
`Replay.Frame`. Nonzero tiles live in a binary trie indexed by their
row-major tile numbers. A zero tile with no descendants is removed.
`Board.ext_lookup` gives uniqueness for a pruned trie given *all tile
values*, including any padding. It makes no injectivity claim for the
decoding of arbitrary snapshots with unused bits.
Each comparison checks the entire trie, pose and incoming heading.

As in the rectangular checker, departing the frame or overflowing a
phase digit fails the check. State equalities concern the whole lattice.
-/
@[expose] public section
namespace TurmiteInterop.SparseReplay
set_option autoImplicit false

/-- The key at the root is zero. Odd keys go left, positive even keys go
right. Both children reindex a positive key k by (k-1)/2. -/
inductive Board where
  | empty
  | node (value : Nat) (left right : Board)
  deriving DecidableEq, Repr

namespace Board

/-- The first argument bounds the recursion. Each nonzero key is
reduced to its parent, so the key itself is sufficient fuel. -/
def route : Nat → Nat → List Bool
  | 0, _ => []
  | _+1, 0 => []
  | n+1, k+1 => decide (k%2 = 1) :: route n (k/2)

/-- Inverse path encoding used to prove uniqueness. -/
def recover : List Bool → Nat
  | [] => 0
  | right::xs => 2 * recover xs + (if right then 2 else 1)

private theorem recover_route (k n : Nat) (le : k ≤ n) :
    recover (route n k) = k := by
  induction n generalizing k with
  | zero => rw [show k = 0 by omega]; rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [route,recover,ih (k/2) (by omega)]
      simp only [decide_eq_true_eq]
      split <;> omega

private theorem route_recover (xs : List Bool) (n : Nat) (le : recover xs ≤ n) :
    route n (recover xs) = xs := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons d ds ih =>
    cases n with
    | zero => simp only [recover] at le; split at le <;> omega
    | succ n =>
      cases d
      · change 2 * recover ds + 1 ≤ n+1 at le
        change route (n+1) (2 * recover ds + 1) = _
        rw [route,show 2 * recover ds / 2 = recover ds by omega,ih n (by omega)]
        simp
      · change 2 * recover ds + 2 ≤ n+1 at le
        change route (n+1) (2 * recover ds + 2) = _
        rw [route,show (2 * recover ds + 1) / 2 = recover ds by omega,ih n (by omega)]
        simp [show (2 * recover ds + 1) % 2 = 1 by omega]

/-- Path from the root. A false bit takes the left branch. -/
def address (key : Nat) : List Bool := route key key

theorem address_inj {i j : Nat} (h : address i = address j) : i = j := by
  have eq := congrArg recover h
  rwa [address,address,recover_route _ _ (Nat.le_refl _),recover_route _ _ (Nat.le_refl _)] at eq

def here : Board → Nat
  | .empty => 0
  | .node v _ _ => v

def child : Board → Bool → Board
  | .empty, _ => .empty
  | .node _ l r, d => if d then r else l

def compact (v : Nat) (l r : Board) : Board :=
  match v, l, r with
  | 0, .empty, .empty => .empty
  | _, _, _ => .node v l r

private theorem here_compact (v : Nat) (l r : Board) : (compact v l r).here = v := by
  cases v <;> cases l <;> cases r <;> rfl

private theorem child_compact (v : Nat) (l r : Board) (d : Bool) :
    (compact v l r).child d = if d then r else l := by
  cases v <;> cases l <;> cases r <;> cases d <;> rfl

def get (b : Board) : List Bool → Nat
  | [] => b.here
  | d::ds => get (b.child d) ds

def set (b : Board) (v : Nat) : List Bool → Board
  | [] => compact v (b.child false) (b.child true)
  | false::ds => compact b.here (set (b.child false) v ds) (b.child true)
  | true::ds => compact b.here (b.child false) (set (b.child true) v ds)

private theorem get_set (b : Board) (v : Nat) (i j : List Bool) :
    (b.set v i).get j = if j = i then v else b.get j := by
  induction i generalizing b j with
  | nil =>
    cases j with
    | nil => simp [set,get,here_compact]
    | cons d ds => cases d <;> simp [set,get,child_compact]
  | cons a xs ih =>
    cases j with
    | nil => cases a <;> simp [set,get,here_compact]
    | cons d ds => cases a <;> cases d <;> simp [set,get,child_compact,ih]

/-- Find a packed tile. Missing tiles have value zero. -/
def lookup (b : Board) (i : Nat) : Nat := b.get (address i)

/-- Replace a packed tile and remove any empty branches. -/
def write (b : Board) (i v : Nat) : Board := b.set v (address i)

@[simp] theorem lookup_empty (i : Nat) : empty.lookup i = 0 := by
  unfold lookup
  induction address i with
  | nil => rfl
  | cons d ds ih => exact ih

theorem lookup_write (b : Board) (i j v : Nat) :
    (b.write i v).lookup j = if j = i then v else b.lookup j := by
  unfold write lookup
  simp only [get_set,show address j = address i ↔ j = i from ⟨address_inj,congrArg address⟩]

/-- Every stored subtree has some nonzero value. Blank descendants
are pruned even when the last write is to a deep leaf. -/
def Pruned : Board → Prop
  | .empty => True
  | .node v l r => l.Pruned ∧ r.Pruned ∧ ¬(v = 0 ∧ l = .empty ∧ r = .empty)

private theorem pruned_child {b : Board} (ok : b.Pruned) (d : Bool) :
    (b.child d).Pruned := by
  cases b with
  | empty => exact ok
  | node v l r => cases d; exact ok.1; exact ok.2.1

private theorem pruned_compact {l r : Board} (v : Nat) (hl : l.Pruned) (hr : r.Pruned) :
    (compact v l r).Pruned := by
  unfold compact
  split
  · exact True.intro
  · exact ⟨hl,hr,by simp_all⟩

theorem write_pruned {b : Board} (ok : b.Pruned) (i v : Nat) :
    (b.write i v).Pruned := by
  unfold write
  induction address i generalizing b with
  | nil => exact pruned_compact v (pruned_child ok false) (pruned_child ok true)
  | cons d ds ih =>
    cases d
    · exact pruned_compact _ (ih (pruned_child ok false)) (pruned_child ok true)
    · exact pruned_compact _ (pruned_child ok false) (ih (pruned_child ok true))

private theorem ext_get {b c : Board} (pb : b.Pruned) (pc : c.Pruned)
    (eq : ∀ xs, b.get xs = c.get xs) : b = c := by
  induction b generalizing c with
  | empty =>
    induction c with
    | empty => rfl
    | node v l r ihl ihr =>
      exact (pc.2.2 ⟨(eq []).symm, (ihl pc.1 fun xs => eq (false::xs)).symm,
        (ihr pc.2.1 fun xs => eq (true::xs)).symm⟩).elim
  | node v l r ihl ihr =>
    have ll := ihl pb.1 (pruned_child pc false) fun xs => eq (false::xs)
    have rr := ihr pb.2.1 (pruned_child pc true) fun xs => eq (true::xs)
    cases c with
    | empty => exact (pb.2.2 ⟨eq [],ll,rr⟩).elim
    | node u l' r' => exact Board.node.injEq .. |>.mpr ⟨eq [],ll,rr⟩

/-- A pruned trie is a canonical representation of all its tile values. -/
theorem ext_lookup {b c : Board} (pb : b.Pruned) (pc : c.Pruned)
    (eq : ∀ i, b.lookup i = c.lookup i) : b = c := by
  apply ext_get pb pc
  intro xs
  simpa only [lookup,address,route_recover xs _ (Nat.le_refl _)] using eq (recover xs)

/-- Restoring the original tile value restores the exact trie, even for
a zero tile on a path opened by the first write. -/
theorem write_restore {b : Board} (ok : b.Pruned) (i v : Nat) :
    (b.write i v).write i (b.lookup i) = b := by
  apply ext_lookup (write_pruned (write_pruned ok _ _) _ _) ok
  intro j
  by_cases eq : j = i <;> simp [lookup_write,eq]
end Board

structure Snapshot where
  cell : Cell
  heading : Side
  board : Board
  deriving DecidableEq, Repr

def initial : Snapshot := ⟨(0,0), .north, .empty⟩

variable (f : Replay.Frame)

/-- Row-major index of a tile, rounding the number of tiles per row up. -/
def tile (z : Cell) : Nat :=
  (z.1-f.west).toNat / 16 + ((f.width+15)/16)*((z.2-f.south).toNat / 16)

/-- Row-major phase slot within a 16 × 16 tile. -/
def slot (z : Cell) : Nat :=
  (z.1-f.west).toNat % 16 + 16*((z.2-f.south).toNat % 16)

theorem separate {z y : Cell} (hz : f.Inside z) (hy : f.Inside y)
    (key : tile f z = tile f y) (localEq : slot f z = slot f y) : z = y := by
  unfold Replay.Frame.Inside at hz hy
  unfold tile at key
  unfold slot at localEq
  have left : (z.1-f.west).toNat / 16 < (f.width+15)/16 := by omega
  have right : (y.1-f.west).toNat / 16 < (f.width+15)/16 := by omega
  have dx := congrArg (fun a : Nat => a % ((f.width+15)/16)) key
  have dy := congrArg (fun a : Nat => a / ((f.width+15)/16)) key
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right] at dx
  have pos : 0 < (f.width+15)/16 := by omega
  simp [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt left,Nat.div_eq_of_lt right] at dy
  exact Prod.ext (by omega) (by omega)

def read (b : Board) (z : Cell) : Nat :=
  if f.Inside z then f.digit (b.lookup (tile f z)) (slot f z) else 0

def put (b : Board) (z : Cell) (v : Nat) : Board :=
  let i := tile f z
  b.write i (f.put (b.lookup i) (slot f z) v)

/-- A slot addresses one of 256 digits even in a partial tile.
The dense digit update lemma works at any index, independently of frame area. -/
theorem read_put (b : Board) (c z : Cell) (v : Nat)
    (inside : f.Inside c) (small : v < 2^f.bits) :
    read f (put f b c v) z = if z = c then v else read f b z := by
  by_cases h : z = c
  · subst z; simp [read,inside,put,Board.lookup_write,f.digit_put,small]
  · by_cases hz : f.Inside z
    · by_cases eq : tile f z = tile f c
      · have localNe : slot f z ≠ slot f c := fun e => h (separate f hz inside eq e)
        simp [read,put,Board.lookup_write,h,hz,eq,f.digit_put,small,localNe]
      · simp [read,put,Board.lookup_write,h,hz,eq]
    · simp [read,h,hz]

def decode (a : Snapshot) : State := ⟨a.cell,a.heading,read f a.board⟩

@[simp] theorem start : decode f initial = blank := by
  have eq : read f .empty = fun _ => 0 := by
    funext z
    simp [read,Replay.Frame.digit]
  simp [decode,initial,eq,blank]

/-- Only departures must be inside. The last move may leave the frame. -/
def advance (w : Word) (a : Snapshot) : Option Snapshot :=
  let old := read f a.board a.cell
  let v := (old+1) % w.turns.length
  if f.Inside a.cell ∧ v < 2^f.bits then
    let heading := Parity.turn (letter w old) a.heading
    some ⟨neighbour a.cell heading,heading,put f a.board a.cell v⟩
  else none

theorem advance_sound {w : Word} {a b : Snapshot} (h : advance f w a = some b) :
    f.Inside a.cell ∧ step w (decode f a) = decode f b := by
  simp only [advance] at h
  split at h
  next ok =>
    cases h
    refine ⟨ok.1,?_⟩
    simp only [step,decode,State.read,letter]
    congr 1
    funext z
    exact (read_put f _ _ _ _ ok.1 ok.2).symm
  next => contradiction

theorem advance_pruned {w : Word} {a b : Snapshot} (ok : a.board.Pruned)
    (h : advance f w a = some b) : b.board.Pruned := by
  simp only [advance] at h
  split at h
  · cases h
    exact Board.write_pruned ok _ _
  · contradiction

def run (w : Word) : Nat → Snapshot → Option Snapshot
  | 0, a => some a
  | n+1, a => (advance f w a).bind (run w n)

/-- A single independently reducible segment. The endpoint comparison includes
every bit of the board, the exact coordinates and the incoming heading. -/
def check (w : Word) (a : Snapshot) (n : Nat) (b : Snapshot) : Bool :=
  decide (run f w n a = some b)

/-- Semantic interface. All earlier writes stay inside the rectangle and
the final *infinite* mathematical state is the decoded endpoint. -/
structure Segment (w : Word) (a b : Snapshot) (n : Nat) : Prop where
  destination : walk w (decode f a) n = decode f b
  bounded : ∀ i, i < n → f.Inside (pos w (decode f a) i)

variable {f} {w : Word} {a b c : Snapshot} {m n : Nat}

private theorem join (w : Word) (s : State) (m n : Nat) :
    walk w (walk w s m) n = walk w s (m+n) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (step w) ih

theorem Segment.append (x : Segment f w a b m) (y : Segment f w b c n) :
    Segment f w a c (m+n) := by
  refine ⟨by rw [← join,x.destination,y.destination],?_⟩
  intro i hi
  by_cases first : i < m
  · exact x.bounded i first
  · unfold pos
    rw [show i=m+(i-m) by omega,← join,x.destination]
    exact y.bounded (i-m) (by omega)

theorem run_sound (ok : run f w n a = some b) : Segment f w a b n := by
  induction n generalizing a with
  | zero =>
    cases Option.some.inj ok
    exact ⟨rfl,fun _ hi => by omega⟩
  | succ n ih =>
    rw [run] at ok
    cases h : advance f w a with
    | none => simp [h] at ok
    | some next =>
      obtain ⟨inside,eq⟩ := advance_sound f h
      have first : Segment f w a next 1 := by
        refine ⟨eq,fun i hi => ?_⟩
        rw [show i = 0 by omega]
        exact inside
      rw [Nat.add_comm]
      exact first.append (ih (by simpa [h] using ok))

/-- In particular every result of replay from `initial` is pruned. -/
theorem run_pruned (clean : a.board.Pruned) (ok : run f w n a = some b) : b.board.Pruned := by
  induction n generalizing a with
  | zero => cases Option.some.inj ok; exact clean
  | succ n ih =>
    rw [run] at ok
    cases h : advance f w a with
    | none => simp [h] at ok
    | some next => exact ih (advance_pruned f clean h) (by simpa [h] using ok)

theorem certify (ok : check f w a n b = true) : Segment f w a b n :=
  run_sound (of_decide_eq_true ok)

/-- A compact verifier for a list of (length, endpoint) pairs. For a long
proof, certify individual pieces and use Segment.append in a balanced tree. -/
def chain (f : Replay.Frame) (w : Word) (a : Snapshot) : List (Nat × Snapshot) → Option (Nat × Snapshot)
  | [] => some (0,a)
  | (k,b)::rest =>
    if check f w a k b then
      (chain f w b rest).map fun r => (k+r.1,r.2)
    else none

theorem chain_sound {parts : List (Nat × Snapshot)}
    (ok : chain f w a parts = some (n,b)) : Segment f w a b n := by
  induction parts generalizing a n with
  | nil =>
    have eq : (0,a) = (n,b) := Option.some.inj ok
    cases eq
    exact ⟨rfl,fun _ hi => by omega⟩
  | cons part rest ih =>
    obtain ⟨k,q⟩ := part
    rw [chain] at ok
    split at ok
    next pass =>
      cases h : chain f w q rest with
      | none => simp [h] at ok
      | some pair =>
        obtain ⟨t,r⟩ := pair
        simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact (certify pass).append (ih h)
    next => contradiction

theorem Segment.from_blank (proof : Segment f w initial b n) :
    walk w blank n = decode f b ∧ ∀ i, i < n → f.Inside (pos w blank i) := by
  simpa only [start] using And.intro proof.destination proof.bounded

/-- Resume the mathematical walk from the exact saved tape, even when
later steps leave the rectangle used to certify the prefix. -/
theorem Segment.resume (proof : Segment f w initial b n) (k : Nat) :
    walk w blank (n+k) = walk w (decode f b) k := by
  rw [← join, proof.from_blank.1]

end TurmiteInterop.SparseReplay
