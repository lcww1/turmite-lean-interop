import Short38.Join
import LastFailure.Automatic

/-! Sliding hulls from short pieces.

A piece records only the exact hull of the departures in its interval.
For a run of sliding windows we test all pieces meeting the union.
For minimality, witnesses from pieces in the intersection suffice.
All intervals are half-open. -/
namespace AtlasFrontier.Short350.Intervals
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Rectangle LastFailure Short62
set_option autoImplicit false
attribute [local irreducible] orbit

variable {w : Word} {T p i j : Nat} {d : Cell}
variable {parts rows : List Profile} {r : Profile} {B : Panel}

def chain (endAt : Nat) : Nat → List Profile → Bool
  | i, [] => decide (i = endAt)
  | i, a::l => decide (i = a.lo ∧ i < a.stop) && chain endAt a.stop l

def member (r : Profile) (i : Nat) := r.lo ≤ i ∧ i < r.stop
instance (r : Profile) (i : Nat) : Decidable (member r i) := by
  unfold member
  infer_instance

theorem at_index (h : chain j i rows = true) {n : Nat} (lo : i ≤ n) (hi : n < j) :
    ∃ r ∈ rows, member r n := by
  induction rows generalizing i with
  | nil => simp [chain] at h; omega
  | cons a l ih =>
    obtain ⟨a0,rest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,_⟩ := of_decide_eq_true a0
    by_cases test : n < a.stop
    · exact ⟨a,by simp,by unfold member;omega⟩
    obtain ⟨b,m,t⟩ := ih rest (by omega)
    exact ⟨b,List.mem_cons_of_mem _ m,t⟩

theorem bounds (h : chain j i rows = true) (m : r ∈ rows) : i ≤ r.lo ∧ r.stop ≤ j := by
  have mono {u v : Nat} {l : List Profile} (test : chain v u l = true) : u ≤ v := by
    induction l generalizing u with
    | nil => simp [chain] at test; omega
    | cons a l ih =>
      obtain ⟨a0,rest⟩ := Bool.and_eq_true_iff.mp test
      have := of_decide_eq_true a0
      exact Nat.le_trans (Nat.le_of_lt this.2) (ih rest)
  induction rows generalizing i with
  | nil => simp at m
  | cons a l ih =>
    obtain ⟨a0,rest⟩ := Bool.and_eq_true_iff.mp h
    have := of_decide_eq_true a0
    rcases List.mem_cons.mp m with rfl | m
    · have := mono rest; omega
    have := ih rest m
    omega

theorem nonempty (start : chain j i rows = true) (m : r ∈ rows) : r.lo < r.stop := by
  induction rows generalizing i with
  | nil => simp at m
  | cons g gs ih =>
    obtain ⟨x,xs⟩ := Bool.and_eq_true_iff.mp start
    rcases List.mem_cons.mp m with rfl|u
    · have := of_decide_eq_true x; omega
    exact ih xs u

theorem panel (h : chain j i rows = true) (m : r ∈ rows) {n : Nat} (nmem : member r n) :
    panelAt B rows n = r.box := by
  induction rows generalizing i with
  | nil => simp at m
  | cons a l ih =>
    obtain ⟨_,rest⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp m with eq | m
    · subst a
      simp [panelAt,show r.lo ≤ n ∧ n < r.stop from nmem]
    have lt : ¬(a.lo ≤ n ∧ n < a.stop) := by
      have := bounds rest m
      unfold member at nmem
      omega
    simpa only [panelAt,List.find?_cons,decide_eq_false lt] using ih rest m

/-- Count one contribution per run, without testing every start. -/
def charge (f : Nat → Panel) (r : Profile) :=
  if r.lo = 0 then 0 else changed (f (r.lo-1)) (f r.lo)

theorem tally {f : Nat → Panel} (h : chain j i rows = true)
    (same : ∀ a ∈ rows, ∀ n, member a n → f n = a.box) :
    changes f (j-1) = changes f (i-1) + (rows.map (charge f)).sum := by
  induction rows generalizing i with
  | nil => simp [chain] at h; simp [h]
  | cons a l ih =>
    obtain ⟨a0,rest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,lt⟩ := of_decide_eq_true a0
    subst i
    have eq := same a (by simp)
    have flat (n : Nat) (lo : a.lo ≤ n) (hi : n < a.stop) :
        changes f n = changes f a.lo := by
      induction lo with
      | refl => rfl
      | @step n lo ih =>
        rw [changes,ih (by omega),eq _ ⟨lo,by omega⟩,eq (n+1) ⟨Nat.le_trans lo (Nat.le_succ _),hi⟩]
        simp [changed]
    have head : changes f a.lo = changes f (a.lo-1) + charge f a := by
      unfold charge
      split
      · next hz => simp [hz]
      · conv => lhs; rw [show a.lo = (a.lo-1)+1 by omega,changes]
        rw [show a.lo-1+1 = a.lo by omega]
    rw [ih rest (fun b m => same b (List.mem_cons_of_mem _ m)),
        flat _ (by omega) (by omega),head,List.map_cons,List.sum_cons,Nat.add_assoc]

def sub (P Q : Panel) :=
  decide (Q.west ≤ P.west ∧ P.west + P.width ≤ Q.west + Q.width ∧
    Q.south ≤ P.south ∧ P.south + P.height ≤ Q.south + Q.height)

theorem inside {P Q : Panel} (fit : sub P Q = true) {z : Cell} (hz : P.Inside z) :
    Q.Inside z := by
  have := of_decide_eq_true fit
  unfold Panel.Inside at *
  omega

def Tight (w : Word) (T : Nat) (parts : List Profile) :=
  ∀ a ∈ parts, Hull w (T+a.lo) (a.stop-a.lo) a.box

def advance (p : Nat) (d : Cell) (a : Profile) : Profile :=
  ⟨a.lo+p,a.stop+p,⟨a.box.west+d.1,a.box.south+d.2,a.box.width,a.box.height⟩⟩

def twice (parts : List Profile) (p : Nat) (d : Cell) :=
  parts ++ parts.map (advance p d)

theorem translated (tr : Translation.Events w d p T) (pieces : Tight w T parts) :
    Tight w T (twice parts p d) := by
  intro r m
  rcases List.mem_append.mp m with old|m
  · exact pieces _ old
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp m
  have h := pieces _ mem
  have move (i : Nat) :
      (orbit w (T+(advance p d a).lo+i)).cell = shift d 1 (orbit w (T+a.lo+i)).cell := by
    rw [show T+(advance p d a).lo+i = T+a.lo+i+p by simp only [advance];omega]
    exact congrArg Reading.cell (tr _ (by omega))
  simp only [show (advance p d a).stop - (advance p d a).lo = a.stop - a.lo by
    simp only [advance];omega]
  constructor
  · intro i hi
    rw [move]
    have := h.cover i hi
    simp only [Panel.Inside,advance,shift,Int.natCast_one,Int.one_mul] at *
    omega
  intro R closed hits z hz
  have stable : BoxClosed (fun x => R (shift d 1 x)) := by
    intro a b c e x ha hb hc he hx
    apply closed _ _ _ _ _ ha hb hc he
    simp only [Between,shift] at *
    omega
  have pre : a.box.Inside (back d 1 z) := by
    simp only [Panel.Inside,advance,back,Int.natCast_one,Int.one_mul] at *
    omega
  have here := h.minimal _ stable (fun i hi => by rw [← move]; exact hits i hi) _ pre
  simpa only [shift_back] using here

def span (p : Nat) (a : Profile) (b : Profile) :=
  decide (a.stop-1 ≤ b.lo ∧ b.stop ≤ a.lo+p)

def low (a : Profile) : Cell := (a.box.west,a.box.south)
def high (a : Profile) : Cell :=
  (a.box.west+a.box.width-1,a.box.south+a.box.height-1)

def check (B : Panel) (p : Nat) (parts : List Profile) (a : Profile) :=
  let common := parts.filter (span p a)
  sub a.box B &&
    (parts.all fun b => decide (b.stop ≤ a.lo ∨ a.stop-1+p ≤ b.lo) || sub b.box a.box) &&
    (common.any fun b => decide ((low b).1 = (low a).1)) &&
    (common.any fun b => decide ((high b).1 = (high a).1)) &&
    (common.any fun b => decide ((low b).2 = (low a).2)) &&
    (common.any fun b => decide ((high b).2 = (high a).2))

theorem sound (pieces : Tight w T parts) (coverage : chain (p+p) 0 parts = true)
    (ok : check B p parts r = true) (limit : r.stop ≤ p) (n : Nat) (whereAt : member r n) :
    Hull w (T+n) p r.box ∧ ∀ x, r.box.Inside x → B.Inside x := by
  simp only [check,span,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_filter,decide_eq_true_eq,Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨subB,all⟩,a,ma,xa⟩,b,mb,xb⟩,c,mc,yc⟩,e,me,ye⟩ := ok
  unfold member at whereAt
  refine ⟨⟨?_,?_⟩,fun _ => inside subB⟩
  · intro i hi
    have limit : n < p := by omega
    obtain ⟨v,m,hit⟩ := at_index coverage (n:=n+i) (by omega) (by omega)
    unfold member at hit
    have yes := (all _ m).resolve_left (by omega)
    rw [show T+n+i=T+v.lo+(n+i-v.lo) by omega]
    exact inside yes ((pieces _ m).cover _ (by omega))
  intro R closed hits z hz
  have full (v : Profile) (h : v ∈ parts ∧ (r.stop-1 ≤ v.lo ∧ v.stop ≤ r.lo+p)) :
      R (low v) ∧ R (high v) := by
    have t := pieces v h.1
    have pos := nonempty coverage h.1
    have first := t.cover 0 (by omega)
    have yes (i : Nat) (hi : i < v.stop-v.lo) : R (orbit w (T+v.lo+i)).cell := by
      rw [show T+v.lo+i=T+n+(v.lo+i-n) by omega]
      exact hits _ (by omega)
    constructor <;> apply t.minimal R closed yes <;>
      simp only [low,high,Panel.Inside] at * <;> omega
  apply closed _ _ _ _ z (full _ ma).1 (full _ mb).2 (full _ mc).1 (full _ me).2
  simp only [low,high,Panel.Inside,Between] at *
  omega

/-- All starts are covered by the runs. Only run boundaries need a test
for a change of hull. The initial hull is included for diagnostics. -/
theorem collect {c : Claim} {D : List Cell} {start : Panel}
    (tr : Translation.Events c.word c.drift c.lag c.obs)
    (hp : 0 < c.lag) (hd : c.drift ≠ (0,0))
    (inv : Inventory c.word c.obs c.lag c.drift B D)
    (pieces : Tight c.word c.obs parts)
    (coverage : chain (c.lag+c.lag) 0 (twice parts c.lag c.drift) = true)
    (steps : chain c.lag 0 rows = true)
    (ok : rows.all (check B c.lag (twice parts c.lag c.drift)) = true)
    (n : 1 + (rows.map (charge (panelAt B rows))).sum = c.boxes)
    (initial : panelAt B rows 0 = start) :
    Correct c.word c.obs c.lag c.drift (compile c.drift D rows) ∧ boxes c ∧
      Hull c.word c.obs c.lag start := by
  have valid (r) (m : r ∈ rows) :=
    sound (translated tr pieces) coverage (List.all_eq_true.mp ok r m) (bounds steps m).2
  have ready (i) (lt : i < c.lag) : Hull c.word (c.obs+i) c.lag (panelAt B rows i) := by
    obtain ⟨r,m,z⟩ := at_index steps (Nat.zero_le i) lt
    rw [panel steps m z]
    exact (valid _ m i z).1
  refine ⟨⟨hp,?_,?_⟩,⟨panelAt B rows,ready,?_⟩,by rw [← initial]; exact ready _ hp⟩
  · intro i hi
    obtain ⟨r,m,z⟩ := at_index steps (Nat.zero_le i) hi
    exact ⟨_,List.mem_map_of_mem m,z⟩
  · intro a ma
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp ma
    refine ⟨nonempty steps m,(bounds steps m).2,?_⟩
    intro i l u k
    obtain ⟨hull,sub⟩ := valid _ m i ⟨l,u⟩
    exact cycle tr hp hd inv hull sub k
  rw [tally steps (fun _ m _ z => panel steps m z)]
  simpa [changes] using n

end AtlasFrontier.Short350.Intervals
