import Frontier.Block

/-! A four-left-turn square can be traversed an arbitrary number of
times while all four phases stay below the first right turn. We track
the number of departures in every subset of the plane. -/

namespace AtlasFrontier.SingleRight
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

def rule (k : Nat) : Word :=
  ⟨List.replicate k .left ++ [.right], by simp⟩

@[simp] theorem length (k : Nat) : (rule k).turns.length = k+1 := by simp [rule]

theorem left {k j : Nat} (h : j < k) :
    (rule k).turns[j]?.getD .left = .left := by
  simp [rule,List.getElem?_append_left (by simpa using h : j < (List.replicate k Rotor.left).length),
    h]

theorem right (k : Nat) : (rule k).turns[k]?.getD .left = .right := by
  simp [rule]

structure Pose where
  z : Cell
  h : Side
  deriving DecidableEq

abbrev Paint := Cell → Nat
def start (p : Pose) (a : Paint) : State := ⟨p.z,p.h,a⟩

def move (p : Pose) (r : Rotor) : Pose :=
  let h := Parity.turn r p.h
  ⟨neighbour p.z h,h⟩

def set (a : Paint) (z : Cell) (m : Nat) : Paint := fun x => if x = z then m else a x

theorem step_left {p : Pose} {k : Nat} {a : Paint} (ok : a p.z < k) :
    step (rule k) (start p a) = start (move p .left) (set a p.z (a p.z + 1)) := by
  simp only [start,step,State.read,left ok,length,Nat.mod_eq_of_lt (show a p.z + 1 < k+1 by omega)]
  rfl

theorem step_right {p : Pose} {k : Nat} {a : Paint} (ok : a p.z = k) :
    step (rule k) (start p a) = start (move p .right) (set a p.z 0) := by
  simp only [start,step,State.read,ok,right,length,Nat.mod_self]
  rfl

def sites (k : Nat) (s : State) (m : Nat) : List Cell :=
  (List.range m).map (fun i => (runFrom (rule k) s i).cell)

theorem sites_add (k m n : Nat) (s : State) :
    sites k s (m+n) = sites k s m ++ sites k (runFrom (rule k) s m) n := by
  simp only [sites,List.range_add,List.map_append,List.map_map,Function.comp_def,run_add]

def L (p : Pose) := move p .left
def square (p : Pose) := [p.z,(L p).z,(L (L p)).z,(L (L (L p))).z]
def add (a : Paint) (cs : List Cell) (n : Nat) : Paint :=
  fun z => if z ∈ cs then a z + n else a z

theorem geometry (p : Pose) :
    L (L (L (L p))) = p ∧ (square p).Nodup := by
  rcases p with ⟨⟨x,y⟩,h⟩
  cases h <;> simp [square,L,move,Parity.turn,Parity.turnLeft,neighbour] <;> omega

def reads (k : Nat) (s : State) (m : Nat) : List Nat :=
  (List.range m).map (fun i => (runFrom (rule k) s i).read)

theorem reads_add (k m n : Nat) (s : State) :
    reads k s (m+n) = reads k s m ++ reads k (runFrom (rule k) s m) n := by
  simp only [reads,List.range_add,List.map_append,List.map_map,Function.comp_def,run_add]

theorem lap {k : Nat} (p : Pose) (a : Paint)
    (ok : ∀ z ∈ square p, a z < k) :
    runFrom (rule k) (start p a) 4 = start p (add a (square p) 1) ∧
    sites k (start p a) 4 = square p ∧ reads k (start p a) 4 = (square p).map a := by
  obtain ⟨loop,dist⟩ := geometry p
  simp only [square,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at dist
  rcases dist with ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd,_⟩
  let b := L p
  let c := L b
  let d := L c
  let a₁ := set a p.z (a p.z + 1)
  let a₂ := set a₁ b.z (a b.z + 1)
  let a₃ := set a₂ c.z (a c.z + 1)
  have e₁ : runFrom (rule k) (start p a) 1 = start b a₁ :=
    step_left (ok _ (by simp [square]))
  have rb : a₁ b.z = a b.z := ite_eq_right (Ne.symm ab)
  have rc : a₂ c.z = a c.z := by
    exact (ite_eq_right (Ne.symm bc) : a₂ c.z = a₁ c.z).trans (ite_eq_right (Ne.symm ac))
  have rd : a₃ d.z = a d.z := by
    exact (ite_eq_right (Ne.symm cd) : a₃ d.z = a₂ d.z).trans
      ((ite_eq_right (Ne.symm bd) : a₂ d.z = a₁ d.z).trans (ite_eq_right (Ne.symm ad)))
  have e₂ : runFrom (rule k) (start p a) 2 = start c a₂ := by
    rw [show 2 = 1+1 from rfl,runFrom,e₁,step_left (by rw [rb]; exact ok _ (by simp [square,b])),rb]
    rfl
  have e₃ : runFrom (rule k) (start p a) 3 = start d a₃ := by
    rw [show 3 = 2+1 from rfl,runFrom,e₂,step_left (by rw [rc]; exact ok _ (by simp [square,c,b])),rc]
    rfl
  constructor
  · rw [show 4 = 3+1 from rfl,runFrom,e₃,step_left (by rw [rd]; exact ok _ (by simp [square,d,c,b])),rd]
    change start (L (L (L (L p)))) _ = _
    rw [loop]
    apply congrArg (start p)
    funext z
    simp only [add,square,List.mem_cons,List.not_mem_nil,or_false,a₃,a₂,a₁,set,d,c,b]
    split
    · subst z; simp
    split
    · subst z; simp
    split
    · subst z; simp
    split
    · subst z; simp
    · rename_i a b c d; simp [a,b,c,d]
  · simp only [sites,reads,show List.range 4 = [0,1,2,3] from rfl,
      List.map_cons,List.map_nil,e₁,e₂,e₃]
    refine ⟨rfl,?_⟩
    change [a p.z,a₁ b.z,a₂ c.z,a₃ d.z] = _
    rw [rb,rc,rd]
    rfl

theorem laps {k : Nat} (p : Pose) (a : Paint) (n : Nat)
    (ok : ∀ z ∈ square p, a z + n ≤ k) :
    runFrom (rule k) (start p a) (4*n) = start p (add a (square p) n) ∧
    ∀ f, (sites k (start p a) (4*n)).countP f = (square p).countP f * n := by
  induction n with
  | zero =>
    have h : add a (square p) 0 = a := by funext; simp [add]
    simp [sites,runFrom,h]
  | succ n ih =>
    obtain ⟨s,e⟩ := ih (fun z hz => by have := ok z hz; omega)
    obtain ⟨x,y,_⟩ := lap (k := k) p (add a (square p) n) (by
      intro z hz
      have := ok z hz
      rw [add,ite_eq_left hz]
      omega)
    rw [Nat.mul_succ,← run_add,s, x,sites_add]
    constructor
    · apply congrArg (start p)
      funext z
      simp only [add]
      split <;> simp [Nat.add_assoc]
    · intro f
      rw [s,y,List.countP_append,e,Nat.mul_succ]

end AtlasFrontier.SingleRight
