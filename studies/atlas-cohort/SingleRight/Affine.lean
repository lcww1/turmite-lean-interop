import SingleRight.Squares

/-! Symbolic replay. The parameter u ranges over all naturals. An affine
quantity is a constant plus a nonnegative multiple of u. Guards compare
both coefficients. A passing program certifies every instantiation. -/
namespace AtlasFrontier.SingleRight
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

structure Aff where
  base : Nat
  slope : Nat
  deriving DecidableEq, Repr

def Aff.val (x : Aff) (u : Nat) := x.base + x.slope*u
def Aff.plus (x y : Aff) : Aff := ⟨x.base+y.base,x.slope+y.slope⟩
def Aff.times (x : Aff) (n : Nat) : Aff := ⟨x.base*n,x.slope*n⟩
def Aff.le (x y : Aff) : Bool := decide (x.base ≤ y.base ∧ x.slope ≤ y.slope)

theorem Aff.bound {x y : Aff} (h : x.le y = true) (u : Nat) : x.val u ≤ y.val u := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact Nat.add_le_add a (Nat.mul_le_mul_right u b)

@[simp] theorem Aff.sum (x y : Aff) (u : Nat) :
    (x.plus y).val u = x.val u + y.val u := by
  simp only [plus,val,Nat.add_mul]
  omega

@[simp] theorem Aff.product (x : Aff) (n u : Nat) :
    (x.times n).val u = n*x.val u := by
  simp [times,val,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm]

def one : Aff := ⟨1,0⟩
def zero : Aff := ⟨0,0⟩
@[simp] theorem val_one (u : Nat) : one.val u = 1 := by simp [one,Aff.val]
@[simp] theorem val_zero (u : Nat) : zero.val u = 0 := by simp [zero,Aff.val]

structure Config where
  pose : Pose
  tape : Cell → Aff

def Config.atN (s : Config) (u : Nat) : State :=
  start s.pose (fun z => (s.tape z).val u)

inductive Op where
  | l
  | r
  | spin (n : Aff)

def Op.ticks : Op → Aff
  | .spin n => n.times 4
  | _ => one

def Op.guard (k : Aff) (s : Config) : Op → Bool
  | .l => ((s.tape s.pose.z).plus one).le k
  | .r => decide (s.tape s.pose.z = k)
  | .spin n => (square s.pose).all fun z => ((s.tape z).plus n).le k

def Op.go (s : Config) : Op → Config
  | .l => ⟨L s.pose, fun z => if z = s.pose.z then (s.tape z).plus one else s.tape z⟩
  | .r => ⟨move s.pose .right, fun z => if z = s.pose.z then zero else s.tape z⟩
  | .spin n => ⟨s.pose, fun z => if z ∈ square s.pose then (s.tape z).plus n else s.tape z⟩

def Op.tally (p : Pose) (f : Cell → Bool) : Op → Aff
  | .spin n => n.times ((square p).countP f)
  | _ => if f p.z then one else zero

theorem Op.sound {s : Config} {k : Aff} {o : Op} (ok : o.guard k s = true) (u : Nat) :
    runFrom (rule (k.val u)) (s.atN u) (o.ticks.val u) = (o.go s).atN u ∧
    ∀ f, (sites (k.val u) (s.atN u) (o.ticks.val u)).countP f = (o.tally s.pose f).val u := by
  cases o with
  | spin n =>
    have h := laps (k := k.val u) s.pose (fun z => (s.tape z).val u) (n.val u)
      (fun z hz => by simpa using Aff.bound (List.all_eq_true.mp ok z hz) u)
    simp only [ticks,tally,Aff.product,Config.atN,go]
    rw [h.1]
    refine ⟨?_,h.2⟩
    apply congrArg (start s.pose)
    funext z
    simp only [add]
    split <;> simp
  | l =>
    have le := Aff.bound (x := (s.tape s.pose.z).plus one) (y := k) ok u
    simp at le
    simp only [ticks,val_one,Config.atN,go,tally]
    constructor
    · rw [runFrom,runFrom,step_left (by exact le)]
      apply congrArg (start (L s.pose))
      funext z
      simp only [set]
      split <;> simp_all
    · intro f
      rw [sites,show List.range 1 = [0] by rfl]
      simp only [List.map_cons,List.map_nil,runFrom,start,List.countP_cons,List.countP_nil]
      split <;> simp
  | r =>
    have eq := congrArg (fun x : Aff => x.val u) (of_decide_eq_true
      (show decide (s.tape s.pose.z = k) = true from ok))
    simp only [ticks,val_one,Config.atN,go,tally]
    constructor
    · rw [runFrom,runFrom,step_right (by exact eq)]
      apply congrArg (start (move s.pose .right))
      funext z
      simp only [set]
      split <;> simp
    · intro f
      rw [sites,show List.range 1 = [0] by rfl]
      simp only [List.map_cons,List.map_nil,runFrom,start,List.countP_cons,List.countP_nil]
      split <;> simp

abbrev Code := List Op
def safe (k : Aff) : Config → Code → Bool
  | _, [] => true
  | s, a::xs => a.guard k s && safe k (a.go s) xs
def finish : Config → Code → Config
  | s, [] => s
  | s, a::xs => finish (a.go s) xs
def duration : Code → Aff
  | [] => zero
  | a::xs => a.ticks.plus (duration xs)
def total (f : Cell → Bool) : Config → Code → Aff
  | _, [] => zero
  | s, a::xs => (a.tally s.pose f).plus (total f (a.go s) xs)

theorem sound {k : Aff} {s : Config} {xs : Code}
    (ok : safe k s xs = true) (u : Nat) :
    runFrom (rule (k.val u)) (s.atN u) ((duration xs).val u) = (finish s xs).atN u ∧
    ∀ f, (sites (k.val u) (s.atN u) ((duration xs).val u)).countP f = (total f s xs).val u := by
  induction xs generalizing s with
  | nil => simp [sites,finish,duration,total,runFrom]
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨first,count⟩ := Op.sound (o := a) (s := s) (k := k) ha u
    obtain ⟨last,rest⟩ := ih hb
    simp only [duration,finish,total,Aff.sum]
    constructor
    · rw [← run_add,first,last]
    · intro f; rw [sites_add,first,List.countP_append,count,rest]

end AtlasFrontier.SingleRight
