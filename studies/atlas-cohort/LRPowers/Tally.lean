import LastFailure.Visit

/-! A single segmented replay for every literal power of the same turn word.
Store departure counts before cyclic reduction. Overflow rejects the
certificate. The decoding theorem holds at all positive powers, with no
requirement that the phase count of one power divides that of another. -/

namespace AtlasFrontier.LRPowers.Tally
open TurmiteLean.Highways TurmiteLean.Highways.Short
open TurmiteInterop.Replay
set_option autoImplicit false

variable {f : Frame} {w : Word} {k : Nat} {hk : 0 < k} {a b c : Snapshot} {n j : Nat}

theorem length (w : Word) (k : Nat) (hk : 0 < k) :
    (PowerTransfer.word (power w k hk)).turns.length = k*w.turns.length := by
  simp only [PowerTransfer.word,List.length_map,power,length_blocks]

theorem letter (w : Word) (k : Nat) (hk : 0 < k) (x : Nat) :
    TurmiteInterop.letter (PowerTransfer.word (power w k hk)) (x % (k*w.turns.length)) =
      TurmiteInterop.letter (PowerTransfer.word w) (x % w.turns.length) := by
  have pos := List.length_pos_iff.mpr w.nonempty
  have h : x % (k*w.turns.length) < (blocks w k).length := by
    rw [length_blocks]; exact Nat.mod_lt _ (Nat.mul_pos hk pos)
  simp only [TurmiteInterop.letter, PowerTransfer.word, power, List.getElem?_map,
    read_block _ _ _ h, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)]

def reduce (f : Frame) (m : Nat) (a : Snapshot) : TurmiteInterop.State :=
  ⟨a.cell,a.heading,fun z => f.read a.board z % m⟩

def advance (f : Frame) (w : Word) (a : Snapshot) : Option Snapshot :=
  let i := f.slot a.cell
  let x := f.digit a.board i
  if f.Inside a.cell ∧ x+1 < 2^f.bits then
    let turn := TurmiteInterop.letter (PowerTransfer.word w) (x % w.turns.length)
    let h := TurmiteInterop.Parity.turn turn a.heading
    some ⟨TurmiteInterop.neighbour a.cell h,h,f.put a.board i (x+1)⟩
  else none

theorem advance_sound (ok : advance f w a = some b) (k : Nat) (hk : 0 < k) :
    TurmiteInterop.step (PowerTransfer.word (power w k hk)) (reduce f (k*w.turns.length) a) =
      reduce f (k*w.turns.length) b := by
  simp only [advance] at ok
  split at ok
  next h =>
    cases ok
    have rd : (reduce f (k*w.turns.length) a).read =
        f.digit a.board (f.slot a.cell) % (k*w.turns.length) := by
      simp [reduce, TurmiteInterop.State.read, Frame.read, h.1]
    have l := letter w k hk (f.digit a.board (f.slot a.cell))
    unfold TurmiteInterop.letter at l
    simp only [TurmiteInterop.step,rd,l,length]
    simp only [reduce, TurmiteInterop.letter]
    congr 1
    funext z
    rw [f.read_put _ _ _ _ h.1 h.2]
    by_cases eq : z = a.cell <;> simp [eq,Nat.mod_add_mod]
  next => contradiction

def run (f : Frame) (w : Word) : Nat → Snapshot → Option Snapshot
  | 0, a => some a
  | n+1, a => (advance f w a).bind (run f w n)

def Segment (f : Frame) (w : Word) (a b : Snapshot) (n : Nat) : Prop :=
  ∀ k (hk : 0 < k), TurmiteInterop.walk (PowerTransfer.word (power w k hk))
    (reduce f (k*w.turns.length) a) n = reduce f (k*w.turns.length) b

private theorem join (W : TurmiteInterop.Word) (s : TurmiteInterop.State) (m n : Nat) :
    TurmiteInterop.walk W s (m+n) =
    TurmiteInterop.walk W (TurmiteInterop.walk W s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (TurmiteInterop.step W) ih

theorem Segment.append (first : Segment f w a b n) (last : Segment f w b c j) :
    Segment f w a c (n+j) := by
  intro k hk
  rw [join,first k hk,last k hk]

theorem certify (ok : run f w n a = some b) : Segment f w a b n := by
  induction n generalizing a with
  | zero => cases Option.some.inj ok; exact fun _ _ => rfl
  | succ n ih =>
    cases one : advance f w a with
    | none => simp [run,one] at ok
    | some u =>
      have h : Segment f w a u 1 := fun k hk => advance_sound one k hk
      rw [Nat.add_comm]
      exact h.append (ih (a := u) (by simpa [run,one] using ok))

theorem Segment.state (s : Segment f w initial a n) (k : Nat) (hk : 0 < k) :
    (orbit (power w k hk) n).cell = a.cell ∧
    PowerTransfer.side (orbit (power w k hk) n).heading = a.heading ∧
    ∀ z, (orbit (power w k hk) n).symbols z = f.read a.board z % (k*w.turns.length) := by
  have ini : reduce f (k*w.turns.length) initial = PowerTransfer.state blank := by
    have h : ∀ z, f.read 0 z = 0 := by intro z; simp [Frame.read,Frame.digit]
    simp [reduce,initial,h,PowerTransfer.state,blank,PowerTransfer.side]
  have e := s k hk
  rw [ini,PowerTransfer.walk_eq,Memory.walk_blank] at e
  exact ⟨congrArg TurmiteInterop.State.cell e,congrArg TurmiteInterop.State.heading e,
    congrFun (congrArg TurmiteInterop.State.symbols e)⟩

def trace (f : Frame) (w : Word) : Nat → Snapshot → Option (List TurmiteLean.Cell)
  | 0, _ => some []
  | j+1, s => do
    let u ← advance f w s
    return s.cell :: (← trace f w j u)

theorem Segment.trace_sound {xs : List TurmiteLean.Cell}
    (s : Segment f w initial a n) (ok : trace f w j a = some xs) (k : Nat) (hk : 0 < k) :
    LastFailure.Path (power w k hk) n j xs := by
  induction j generalizing a n xs with
  | zero => simp [trace] at ok; subst xs; simp [LastFailure.Path]
  | succ p ih =>
    cases one : advance f w a with
    | none => simp [trace,one] at ok
    | some u =>
      cases rest : trace f w p u with
      | none => simp [trace,one,rest] at ok
      | some tail =>
        simp [trace,one,rest] at ok
        subst xs
        have next : Segment f w a u 1 := fun k hk => advance_sound one k hk
        obtain ⟨len,body⟩ := ih (s.append next) rest
        refine ⟨by simp [len],?_⟩
        intro i hi
        cases i with
        | zero => exact (s.state k hk).1.symm
        | succ i =>
          rw [List.getElem_cons_succ,body,show n+1+i=n+i.succ by omega]

end AtlasFrontier.LRPowers.Tally
