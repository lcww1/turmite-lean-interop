import GapTypes.Power

/-! Reduce the hypotheses for all powers to the existing entrance, a
bound on the exterior marks and finite checks on the known period. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
variable {a : Diagonal} {w : Word} {T p m S wait : Nat} {B : Panel} {D xs M : List Cell}

/-- The stronger entrance hypothesis outside the moving corridor. The
listed extremal sites are in addition to the exact local entrance. -/
structure Exterior (a : Diagonal) (w : Word) (T : Nat) (B : Panel) (M : List Cell)
    : Prop extends a.Boundary w T M where
  clear : ∀ z, a.Q z → ¬ a.idle z → ¬ Sweep B a.d z → (orbit w T).symbols z = 0

/-- Finite checks on the period and the local conflict list. -/
def check (a : Diagonal) (B : Panel) (p wait : Nat) (D xs : List Cell) : Bool :=
  (D.all fun z => decide (¬ a.Q z ∨ a.idle z)) &&
  (xs.all fun z => decide (B.Inside z ∧ ¬ a.idle z)) &&
  (xs.zipIdx.all fun e => decide (a.Q (shift a.d ((wait+p-1-e.2)/p) e.1)))

theorem certified (inv : Inventory w T p a.d B D) (walk : Path w T p xs)
    (tr : Translation.Events w a.d p T) (pos : 0 < a.u)
    (hp : 0 < p) (moves : a.d ≠ (0,0))
    (ext : a.Exterior w T B M)
    (back : ∀ z, a.Q z → B.Inside (shift a.d 1 z) → B.Inside z)
    (ok : a.check B p wait D xs = true) :
    a.Tail w T (T+wait) p := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨conflicts,visits⟩,later⟩ := ok
  have inside (i : Nat) (hi : i < p) :
      B.Inside (orbit w (T+i)).cell ∧ ¬ a.idle (orbit w (T+i)).cell := by
    have h : i < xs.length := by rw [walk.1];exact hi
    rw [← walk.2 i h]
    exact visits _ (List.getElem_mem h)
  have atTime (t : Nat) (h : T ≤ t) :
      ∃ i k, i < p ∧ t = T+i+p*k ∧
        (orbit w t).cell = shift a.d k (orbit w (T+i)).cell := by
    let i := (t-T)%p
    let k := (t-T)/p
    have eq : t = T+i+p*k := by
      have := Nat.mod_add_div (t-T) p
      unfold i k
      omega
    refine ⟨i,k,Nat.mod_lt _ hp,eq,?_⟩
    exact (congrArg (fun n => (orbit w n).cell) eq).trans
      (congrArg Reading.cell (repeat_observe tr _ (by omega) k))
  refine ⟨pos,hp,moves,tr,?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,k,hi,_,e⟩ := atTime t ht
    rw [e,line]
    exact (inside i hi).2
  · intro t ht
    obtain ⟨i,k,hi,eq,e⟩ := atTime t (by omega)
    have h : i < xs.length := by rw [walk.1];exact hi
    have hm : i < xs.zipIdx.length := by rw [List.length_zipIdx];exact h
    have q := later _ (List.getElem_mem hm)
    rw [List.getElem_zipIdx] at q
    simp only [Nat.zero_add,walk.2] at q
    let j := (wait+p-1-i)/p
    have le : j ≤ k := by
      have bound : wait+p-1-i < (k+1)*p := by rw [Nat.succ_mul,Nat.mul_comm k p];omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr bound)
    rw [e,show k=k-j+j by omega,← add_shift]
    exact a.forward pos q _
  · intro z here active
    by_cases hz : Sweep B a.d z
    · exact Classical.byContradiction fun bad =>
        (conflicts _ ((inv z hz).mpr bad)).elim (fun no => no here) (fun off => active off)
    have away : ¬ Sweep B a.d (shift a.d 1 z) := by
      rintro ⟨x,(_|k),hx,eq⟩
      · rw [shift_zero] at eq
        exact hz ⟨z,0,back z here (by rw [eq];exact hx),by simp⟩
      · rw [← next_shift] at eq
        exact hz ⟨x,k,hx,by simp [shift,Prod.ext_iff,Int.add_mul] at eq ⊢; omega⟩
    have fixed (j : Nat) (hj : j ≤ p) :
        (orbit w (T+j)).symbols (shift a.d 1 z) = (orbit w T).symbols (shift a.d 1 z) := by
      induction j with
      | zero => rfl
      | succ i ih =>
        have ne : shift a.d 1 z ≠ (orbit w (T+i)).cell := by
          intro eq
          exact away ⟨_,0,(inside i hj).1,by simpa using eq⟩
        rw [Nat.add_succ,orbit]
        simp only [step,ite_eq_right ne,ih (by omega)]
    rw [fixed _ (by omega),ext.clear z here active hz,
      ext.clear _ (a.forward pos here 1) (by rwa [line]) away]

/-- A checked interval of residues uses exactly the proposed bounding box. -/
def profileCheck (a : Diagonal) (p : Nat) (B : Panel) (xs : List Cell)
    (plan : List Profile) : Bool :=
  (plan.all fun g => g.check B p (xs ++ xs.map (shift a.d 1))) &&
    (List.range p).all fun i => plan.any fun g => decide (g.lo ≤ i ∧ i < g.stop)

/-- The time argument i is relative to the proposed observation onset.
m is the lag multiplier, which must be positive. -/
def query (a : Diagonal) (M : List Cell) (plan : List Profile) (p wait i m : Nat) :=
  decide (wait ≤ i) && plan.any fun g =>
    decide (g.lo ≤ i%p ∧ i%p < g.stop) && a.passes M g.box (i/p) m

structure Solver (a : Diagonal) (w : Word) (T wait p : Nat) (M : List Cell)
    (plan : List Profile) : Prop where
  phase : Spectrum w T p a.d
  tail : a.Tail w T (T+wait) p
  boundary : a.Boundary w T M
  early : ∀ t, (∃ q v, Good w t q v) → T+wait ≤ t
  cover : ∀ i, i < p → ∃ g ∈ plan, g.lo ≤ i ∧ i < g.stop
  hulls : ∀ g ∈ plan, ∀ i, g.lo ≤ i → i < g.stop → Hull w (T+i) p g.box

variable {plan : List Profile}

theorem compile (c : Spectrum w T p a.d) (e : a.Tail w T (T+wait) p)
    (boundary : a.Boundary w T M) (walk : Path w T p xs)
    (early : ∀ t, (∃ q v, Good w t q v) → T+wait ≤ t)
    (ok : a.profileCheck p B xs plan = true) : a.Solver w T wait p M plan := by
  simp only [profileCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    List.any_eq_true,decide_eq_true_eq] at ok
  refine ⟨c,e,boundary,early,ok.2,?_⟩
  intro g mem i lo hi
  exact ((Profile.sound (walk.twice e.tr) (ok.1 g mem)).2.2 i lo hi).1

namespace Solver
variable (s : a.Solver w T wait p M plan)
include s

theorem correct (i : Nat) (hm : 0 < m) :
    Good w (T+i) (p*m) (scale a.d m) ↔ a.query M plan p wait i m = true := by
  let j := i%p
  let k := i/p
  have eq : T+j+p*k = T+i := by rw [Nat.add_assoc,Nat.mod_add_div]
  have toBox (lo : wait ≤ i) (g : Profile) (mem : g ∈ plan) (l : g.lo ≤ j) (h : j < g.stop) :
      Good w (T+i) (p*m) (scale a.d m) ↔ a.passes M g.box k m = true := by
    rw [← eq]
    exact s.tail.passes_iff s.boundary (by omega) hm (s.hulls g mem _ l h)
  simp only [query,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · intro yes
    have bound := s.early _ ⟨_,_,yes⟩
    have lo : wait ≤ i := by omega
    obtain ⟨g,mem,l,h⟩ := s.cover _ (Nat.mod_lt i s.phase.positive)
    exact ⟨lo,g,mem,⟨l,h⟩,(toBox lo g mem l h).mp yes⟩
  rintro ⟨lo,g,mem,⟨l,h⟩,ok⟩
  exact (toBox lo g mem l h).mpr ok

/-- Exact decision for every absolute clock, lag and signed displacement. -/
theorem all (S q : Nat) (v : Cell) :
    Good w S q v ↔ T ≤ S ∧ 0 < q ∧ p ∣ q ∧ v = scale a.d (q/p) ∧
      a.query M plan p wait (S-T) (q/p) = true := by
  constructor
  · intro yes
    obtain ⟨lo,m,hm,rfl,rfl⟩ := (s.phase.lags yes.choose_spec.positive).mp yes.choose_spec.readings
    rw [Nat.mul_div_cancel_left _ s.phase.positive]
    exact ⟨lo,yes.choose_spec.positive,⟨m,rfl⟩,rfl,(s.correct _ hm).mp
      (by rw [Nat.add_sub_of_le lo];exact yes)⟩
  rintro ⟨lo,pos,div,rfl,test⟩
  have eq := Nat.mul_div_cancel' div
  have hm : 0 < q/p := by apply Nat.pos_of_mul_pos_left (a := p);rwa [eq]
  have ok := (s.correct _ hm).mpr test
  rwa [eq,Nat.add_sub_of_le lo] at ok

end Solver
end AtlasFrontier.LastFailure.Diagonal
