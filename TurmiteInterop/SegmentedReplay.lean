module

public import TurmiteInterop.Model

/-!
# Exact segmented replay of literal word ants

Each checkpoint stores the pose and all phases in a fixed rectangle, with
zero outside. A segment checks every departure and fails on an out-of-frame
write or an unrepresentable phase. Independent kernel proofs compose by
matching entire checkpoints. No hash or simulated entrance is trusted.

The packing uses the bit update from TurmiteLean's PackedReplay, generalised
to configurable widths and cyclic phases. The slot proof follows its Atlas
frontier panels. See NOTICE.md.
-/
@[expose] public section
namespace TurmiteInterop.Replay
set_option autoImplicit false

structure Frame where
  west : Int
  south : Int
  width : Nat
  height : Nat
  bits : Nat

structure Snapshot where
  cell : Cell
  heading : Side
  board : Nat
  deriving DecidableEq, Repr

def initial : Snapshot := ⟨(0,0), .north, 0⟩

namespace Frame
variable (f : Frame)

def Inside (z : Cell) : Prop :=
  f.west ≤ z.1 ∧ z.1 < f.west+f.width ∧ f.south ≤ z.2 ∧ z.2 < f.south+f.height

instance (z : Cell) : Decidable (f.Inside z) := by unfold Inside; infer_instance

def slot (z : Cell) : Nat := (z.1-f.west).toNat + f.width*(z.2-f.south).toNat

theorem separate {z y : Cell} (hz : f.Inside z) (hy : f.Inside y)
    (e : f.slot z = f.slot y) : z = y := by
  unfold Inside at hz hy
  unfold slot at e
  have left : (z.1-f.west).toNat < f.width := by omega
  have right : (y.1-f.west).toNat < f.width := by omega
  have dx := congrArg (fun a : Nat => a % f.width) e
  have dy := congrArg (fun a : Nat => a / f.width) e
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right] at dx
  have pos : 0 < f.width := by omega
  simp [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt left,Nat.div_eq_of_lt right] at dy
  exact Prod.ext (by omega) (by omega)

def digit (n i : Nat) : Nat := (n >>> (f.bits*i)) % 2^f.bits

def put (n i v : Nat) : Nat := n ^^^ ((f.digit n i ^^^ v) <<< (f.bits*i))

private theorem bit (n i k : Nat) :
    (f.digit n i).testBit k = (decide (k < f.bits) && n.testBit (f.bits*i+k)) := by
  simp only [digit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem digit_put (n i j v : Nat) (small : v < 2^f.bits) :
    f.digit (f.put n i v) j = if j = i then v else f.digit n j := by
  apply Nat.eq_of_testBit_eq
  intro k
  have high (u : Nat) (hu : f.bits ≤ u) : v.testBit u = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) hu))
  by_cases same : j = i
  · subst j
    simp only [ite_true,bit,put,Nat.testBit_xor,Nat.testBit_shiftLeft]
    by_cases hk : k < f.bits
    · simp [hk]
    · simp [hk,high k (by omega)]
  · simp only [ite_eq_right same,bit,put,Nat.testBit_xor,Nat.testBit_shiftLeft]
    by_cases hk : k < f.bits
    · by_cases lt : j < i
      · have h := Nat.mul_le_mul_left f.bits lt
        rw [Nat.mul_succ] at h
        simp [hk,show ¬f.bits*j+k ≥ f.bits*i by omega]
      · have h := Nat.mul_le_mul_left f.bits (show i+1 ≤ j by omega)
        rw [Nat.mul_succ] at h
        have up : f.bits ≤ f.bits*j+k-f.bits*i := by omega
        simp [hk,show ¬f.bits*j+k-f.bits*i < f.bits by omega,high _ up]
    · simp [hk]

def read (n : Nat) (z : Cell) : Nat := if f.Inside z then f.digit n (f.slot z) else 0

theorem read_put (n : Nat) (c z : Cell) (v : Nat)
    (inside : f.Inside c) (small : v < 2^f.bits) :
    f.read (f.put n (f.slot c) v) z = if z = c then v else f.read n z := by
  by_cases h : z = c
  · subst z; simp [read,inside,digit_put,small]
  · by_cases hz : f.Inside z
    · have idx : f.slot z ≠ f.slot c := fun e => h (f.separate hz inside e)
      simp [read,h,digit_put,small,idx]
    · simp [read,h,hz]

def decode (a : Snapshot) : State := ⟨a.cell,a.heading,f.read a.board⟩

@[simp] theorem start : f.decode initial = blank := by
  have eq : f.read 0 = fun _ => 0 := by
    funext z
    simp [read,digit]
  simp [decode,initial,eq,blank]

/-- Only departures must be inside. The last move may leave the frame. -/
def advance (w : Word) (a : Snapshot) : Option Snapshot :=
  let i := f.slot a.cell
  let old := f.digit a.board i
  let v := (old+1) % w.turns.length
  if f.Inside a.cell ∧ v < 2^f.bits then
    let heading := Parity.turn (letter w old) a.heading
    some ⟨neighbour a.cell heading,heading,f.put a.board i v⟩
  else none

theorem advance_sound {w : Word} {a b : Snapshot} (h : f.advance w a = some b) :
    f.Inside a.cell ∧ step w (f.decode a) = f.decode b := by
  simp only [advance] at h
  split at h
  next ok =>
    cases h
    have eq : (f.decode a).read = f.digit a.board (f.slot a.cell) := by
      simp [State.read,decode,read,ok.1]
    refine ⟨ok.1,?_⟩
    simp only [step,eq]
    simp only [decode,letter]
    congr 1
    funext z
    exact (f.read_put _ _ _ _ ok.1 ok.2).symm
  next => contradiction

def run (w : Word) : Nat → Snapshot → Option Snapshot
  | 0, a => some a
  | n+1, a => (f.advance w a).bind (run w n)

/-- A single independently reducible segment. The endpoint comparison includes
every bit of the board, the exact coordinates and the incoming heading. -/
def check (w : Word) (a : Snapshot) (n : Nat) (b : Snapshot) : Bool :=
  decide (f.run w n a = some b)

/-- Semantic interface. All earlier writes stay inside the rectangle and
the final *infinite* mathematical state is the decoded endpoint. -/
structure Segment (w : Word) (a b : Snapshot) (n : Nat) : Prop where
  destination : walk w (f.decode a) n = f.decode b
  bounded : ∀ i, i < n → f.Inside (pos w (f.decode a) i)

variable {f} {w : Word} {a b c : Snapshot} {m n : Nat}

private theorem join (w : Word) (s : State) (m n : Nat) :
    walk w (walk w s m) n = walk w s (m+n) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (step w) ih

theorem Segment.append (x : f.Segment w a b m) (y : f.Segment w b c n) :
    f.Segment w a c (m+n) := by
  refine ⟨by rw [← join,x.destination,y.destination],?_⟩
  intro i hi
  by_cases first : i < m
  · exact x.bounded i first
  · unfold pos
    rw [show i=m+(i-m) by omega,← join,x.destination]
    exact y.bounded (i-m) (by omega)

theorem run_sound (ok : f.run w n a = some b) : f.Segment w a b n := by
  induction n generalizing a with
  | zero =>
    cases Option.some.inj ok
    exact ⟨rfl,fun _ hi => by omega⟩
  | succ n ih =>
    rw [run] at ok
    cases h : f.advance w a with
    | none => simp [h] at ok
    | some next =>
      obtain ⟨inside,eq⟩ := f.advance_sound h
      have first : f.Segment w a next 1 := by
        refine ⟨eq,fun i hi => ?_⟩
        rw [show i = 0 by omega]
        exact inside
      rw [Nat.add_comm]
      exact first.append (ih (by simpa [h] using ok))

theorem certify (ok : f.check w a n b = true) : f.Segment w a b n :=
  run_sound (of_decide_eq_true ok)

/-- A compact verifier for a list of (length, endpoint) pairs. For a long
proof, certify individual pieces and use Segment.append in a balanced tree. -/
def chain (f : Frame) (w : Word) (a : Snapshot) : List (Nat × Snapshot) → Option (Nat × Snapshot)
  | [] => some (0,a)
  | (k,b)::rest =>
    if f.check w a k b then
      (chain f w b rest).map fun r => (k+r.1,r.2)
    else none

theorem chain_sound {parts : List (Nat × Snapshot)}
    (ok : f.chain w a parts = some (n,b)) : f.Segment w a b n := by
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
      cases h : f.chain w q rest with
      | none => simp [h] at ok
      | some pair =>
        obtain ⟨t,r⟩ := pair
        simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact (certify pass).append (ih h)
    next => contradiction

theorem Segment.from_blank (proof : f.Segment w initial b n) :
    walk w blank n = f.decode b ∧ ∀ i, i < n → f.Inside (pos w blank i) := by
  simpa only [start] using And.intro proof.destination proof.bounded

/-- Resume the mathematical walk from the exact saved tape, even when
later steps leave the rectangle used to certify the prefix. -/
theorem Segment.resume (proof : f.Segment w initial b n) (k : Nat) :
    walk w blank (n+k) = walk w (f.decode b) k := by
  rw [← join, proof.from_blank.1]

end Frame
end TurmiteInterop.Replay
