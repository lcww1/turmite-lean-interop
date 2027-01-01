import Short2500Wide.Hulls

/-! Linear sliding-window validation. Within a run [lo, stop), the portion
up to stop-1 may use several short pieces. The last departure stands alone.
An exact prefix and suffix are passed between neighbouring runs. Therefore
no run has to scan all the pieces, even to witness minimality. -/
namespace AtlasFrontier.Short2500Wide.Rolling
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle Short62 Short350.Intervals Hulls
set_option autoImplicit false
attribute [local irreducible] orbit

structure Run where
  target : Profile
  pre : Panel
  post : Panel
  core : List Profile
  last : Profile

def Run.parts (r : Run) := r.core ++ [r.last]
def Run.beforeLast (r : Run) := unite r.pre (union r.core)
def Run.atLast (r : Run) := unite r.last.box r.post
def Run.first (r : Run) := unite (union r.core) r.atLast
def Run.after (r : Run) := unite r.beforeLast r.last.box

def tailBox : List Run → Panel
  | [] => empty
  | r::_ => r.first

def plan (rs : List Run) := rs.map Run.target
def parts (rs : List Run) := rs.flatMap Run.parts

open Short350.Pieces (same)

def valid (B : Panel) (d : Cell) : Panel → List Run → Bool
  | _,[] => true
  | prior,r::rs =>
    same r.pre prior && same r.post (tailBox rs) &&
    chain (r.target.stop-1) r.target.lo r.core &&
    decide (r.last.lo = r.target.stop-1 ∧ r.last.stop = r.target.stop) &&
    same (unite r.first (move d r.beforeLast)) r.target.box &&
    same (unite r.atLast (move d r.pre)) r.target.box &&
    sub r.target.box B && valid B d r.after rs

variable {w : Word} {B : Panel} {d : Cell} {T p i : Nat} {rs : List Run}
    {rows : List Profile} {c : Claim} {D : List Cell}

theorem eq {A B : Panel} (h : same A B = true) : A = B := by
  cases A
  cases B
  simpa [same] using h

theorem sound {prior : Panel}
    (ev : Translation.Events w d p T) (tight : Tight w T (parts rs))
    (steps : chain p i (plan rs) = true)
    (rolling : valid B d prior rs = true) (pre : Span w T 0 i prior) :
    Span w T i p (tailBox rs) ∧
    ∀ r ∈ plan rs, ∀ n, member r n →
      Hull w (T+n) p r.box ∧ ∀ z, r.box.Inside z → B.Inside z := by
  induction rs generalizing prior i with
  | nil =>
    simp [plan,chain] at steps
    subst i
    exact ⟨zero,by simp [plan]⟩
  | cons r rs ih =>
    rw [plan,List.map_cons,chain,Bool.and_eq_true,decide_eq_true_eq] at steps
    obtain ⟨⟨rfl,positive⟩,rest⟩ := steps
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at rolling
    obtain ⟨⟨⟨⟨⟨⟨⟨before,after⟩,seq⟩,lo,hi⟩,outer⟩,inner⟩,fit⟩,ok⟩ := rolling
    rw [← eq before] at pre
    rw [parts,List.flatMap_cons,Run.parts] at tight
    have core := contiguous seq (w:=w) (T:=T) (fun z m =>
      tight z (List.mem_append_left _ (List.mem_append_left _ m)))
    have last : Span w T (r.target.stop-1) r.target.stop r.last.box := by
      rw [← lo,← hi]
      exact ⟨by omega,tight _ (by simp)⟩
    have first : Span w T 0 (r.target.stop-1) r.beforeLast := pre.append core
    obtain ⟨tail,further⟩ := ih (fun z m => tight z (List.mem_append_right _ m))
      rest ok (first.append last)
    rw [← eq after] at tail
    have post : Span w T (r.target.stop-1) p r.atLast := last.append tail
    have full : Span w T r.target.lo p r.first := core.append post
    refine ⟨full,?_⟩
    intro z mem n hn
    rw [plan,List.map_cons,List.mem_cons] at mem
    rcases mem with rfl|later
    · have a := full.append (first.shifted ev)
      have b := post.append (pre.shifted ev)
      rw [eq outer] at a
      rw [eq inner] at b
      exact ⟨interval a b hn,fun _ => inside fit⟩
    exact further _ later _ hn

/-- Compare neighbouring runs only. The initial panel counts separately. -/
def jumps : Panel → List Profile → Nat
  | _,[] => 0
  | A,r::rest => (if r.lo = 0 then 0 else changed A r.box) + jumps r.box rest

theorem jumps_eq {A : Panel} {f : Nat → Panel}
    (steps : chain p i rows = true)
    (start : i ≠ 0 → f (i-1) = A)
    (each : ∀ r ∈ rows, ∀ n, member r n → f n = r.box) :
    jumps A rows = (rows.map (charge f)).sum := by
  induction rows generalizing i A with
  | nil => rfl
  | cons r rs ih =>
    rw [chain,Bool.and_eq_true,decide_eq_true_eq] at steps
    obtain ⟨⟨rfl,lt⟩,rest⟩ := steps
    have here := each r (by simp)
    rw [jumps,List.map_cons,List.sum_cons,charge,here r.lo (by unfold member;omega)]
    rw [ih rest (fun _ => here _ (by unfold member;omega))
      (fun z m => each _ (List.mem_cons_of_mem _ m))]
    by_cases h : r.lo = 0
    · simp [h]
    rw [start h]

theorem collect (tr : Translation.Events c.word c.drift c.lag c.obs)
    (hp : 0 < c.lag) (hd : c.drift ≠ (0,0))
    (inv : Inventory c.word c.obs c.lag c.drift B D)
    (tight : Tight c.word c.obs (parts rs))
    (steps : chain c.lag 0 (plan rs) = true)
    (ok : valid B c.drift empty rs = true)
    (n : 1 + jumps empty (plan rs) = c.boxes) :
    Correct c.word c.obs c.lag c.drift (compile c.drift D (plan rs)) ∧ boxes c ∧
      Hull c.word c.obs c.lag (panelAt B (plan rs) 0) := by
  obtain ⟨_,good⟩ := sound tr tight steps ok zero
  have sameBox := fun r m i h => panel (B:=B) steps (r:=r) m (n:=i) h
  have ready (i : Nat) (lt : i < c.lag) :
      Hull c.word (c.obs+i) c.lag (panelAt B (plan rs) i) := by
    obtain ⟨r,m,z⟩ := at_index steps (Nat.zero_le i) lt
    rw [sameBox _ m _ z]
    exact (good _ m i z).1
  refine ⟨⟨hp,?_,?_⟩,⟨panelAt B (plan rs),ready,?_⟩,ready _ hp⟩
  · intro i hi
    obtain ⟨r,m,z⟩ := at_index steps (Nat.zero_le i) hi
    exact ⟨_,List.mem_map_of_mem m,z⟩
  · intro a ma
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp ma
    refine ⟨nonempty steps m,(bounds steps m).2,?_⟩
    intro i l u k
    obtain ⟨hull,sub⟩ := good _ m i ⟨l,u⟩
    exact cycle tr hp hd inv hull sub k
  rw [tally steps sameBox]
  rw [jumps_eq steps (by simp) sameBox] at n
  simpa [changes] using n

end AtlasFrontier.Short2500Wide.Rolling
