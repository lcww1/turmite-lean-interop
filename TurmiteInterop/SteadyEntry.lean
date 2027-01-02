module

public import TurmiteInterop.SingleSite
public import TurmiteInterop.Speed

/-! Last departures for the existing finite-state Steady model on any grid.
The head consists of the position and the entire finite control. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Steady

variable {d Q A : Nat} {M : Machine d Q A}
abbrev Head (d Q : Nat) := Pos d × Fin Q

def single (M : Machine d Q A) : SingleSite.Rule (Head d Q) (Pos d) (Fin A) where
  site := Prod.fst
  next e := (shift e.1.1 (M.move e.1.2 e.2), M.next e.1.2 e.2)
  write e := M.write e.1.2 e.2

def pack (c : Config d Q A) : SingleSite.Config (Head d Q) (Pos d) (Fin A) :=
  ⟨(c.pos,c.state),c.board⟩

def unpack (c : SingleSite.Config (Head d Q) (Pos d) (Fin A)) : Config d Q A :=
  ⟨c.head.1,c.head.2,c.tape⟩

theorem pack_run (M : Machine d Q A) (c : Config d Q A) (i : Nat) :
    pack (run M c i) = SingleSite.run (single M) (pack c) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run,SingleSite.run,← ih]; rfl

theorem pack_injective : Function.Injective (step M) ↔
    Function.Injective (SingleSite.step (single M)) := by
  constructor
  · intro h c b eq
    exact congrArg pack (h (a₁ := unpack c) (a₂ := unpack b) (congrArg unpack eq))
  · intro h c b eq
    exact congrArg unpack (h (a₁ := pack c) (a₂ := pack b) (congrArg pack eq))

private def back (x u : Pos d) : Pos d := fun i => x i - u i

private theorem back_shift (x u : Pos d) : shift (back x u) u = x := by
  funext i; simp [back,shift]

/-- A local characterisation. The outgoing control fixes the displacement.
For that control each written symbol identifies at most one input pair. -/
theorem injective_iff : Function.Injective (step M) ↔
    ∀ q a r b, M.next q a = M.next r b →
      M.move q a = M.move r b ∧ (M.write q a = M.write r b → q = r ∧ a = b) := by
  rw [pack_injective,SingleSite.injective_iff]
  constructor
  · intro h q a r b eq
    let z : Pos d := fun _ => 0
    have pair := h ((back z (M.move q a),q),a) ((back z (M.move r b),r),b)
      (by simp [single,back_shift,eq])
    refine ⟨?_,fun he => ?_⟩
    · funext i
      have ht : z i - M.move q a i = z i - M.move r b i :=
        congrFun pair.1 i
      omega
    · have e := pair.2 he
      exact ⟨congrArg (fun t => t.1.2) e,congrArg Prod.snd e⟩
  · rintro localRule ⟨⟨x,q⟩,a⟩ ⟨⟨y,r⟩,b⟩ eq
    obtain ⟨p,h⟩ := Prod.mk.inj eq
    obtain ⟨move,unique⟩ := localRule q a r b h
    change shift x (M.move q a) = shift y (M.move r b) at p
    rw [move] at p
    have xy := shift_inj p
    refine ⟨xy,fun he => ?_⟩
    obtain ⟨rfl,rfl⟩ := unique he
    rw [xy]

/-- The global tape may be infinite, but the local table is finite. -/
private theorem onto_finite {B : Type} (xs : List B) (cover : ∀ x, x ∈ xs)
    {f : B → B} (inj : Function.Injective f) : Function.Surjective f := by
  classical
  have cycle (ys : List B) (closed : ∀ x ∈ ys, f x ∈ ys) (y : B) (hy : y ∈ ys) :
      ∃ x ∈ ys, f x = y := by
    induction ys using (measure List.length).wf.induction generalizing y with
    | h ys ih =>
      apply Classical.byContradiction
      intro miss
      have avoid (x : B) (hx : x ∈ ys) : f x ≠ y := fun e => miss ⟨x,hx,e⟩
      let zs := ys.filter fun x => decide (x ≠ y)
      have lt : zs.length < ys.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨y,hy,by simp⟩
      have sub (x : B) (hx : x ∈ ys) : f x ∈ zs :=
        List.mem_filter.mpr ⟨closed x hx,decide_eq_true (avoid x hx)⟩
      obtain ⟨x,hx,eq⟩ := ih zs lt (fun x h => sub x (List.mem_filter.mp h).1)
        (f y) (sub y hy)
      exact (of_decide_eq_true (List.mem_filter.mp hx).2) (inj eq)
  intro y
  obtain ⟨x,_,eq⟩ := cycle xs (fun x _ => cover _) y (cover y)
  exact ⟨x,eq⟩

theorem onto_of_injective (inj : Function.Injective (step M)) :
    Function.Surjective (step M) := by
  let pairs := (List.finRange Q).flatMap fun q => (List.finRange A).map fun a => (q,a)
  have cover : ∀ x : Fin Q × Fin A, x ∈ pairs := fun x => List.mem_flatMap.mpr
    ⟨x.1,List.mem_finRange _,List.mem_map.mpr ⟨x.2,List.mem_finRange _,rfl⟩⟩
  let table := fun x : Fin Q × Fin A => (M.next x.1 x.2,M.write x.1 x.2)
  have localRule := injective_iff.mp inj
  have unique : Function.Injective table := by
    intro x y eq
    obtain ⟨q,a⟩ := (localRule x.1 x.2 y.1 y.2 (congrArg Prod.fst eq)).2 (congrArg Prod.snd eq)
    exact Prod.ext q a
  have onto := onto_finite pairs cover unique
  intro c
  obtain ⟨⟨q,a⟩,one⟩ := onto (c.state,c.read)
  let z := back c.pos (M.move q a)
  obtain ⟨⟨r,b⟩,two⟩ := onto (c.state,c.board z)
  obtain ⟨ctrl,write⟩ := Prod.mk.inj two
  have move := (localRule r b q a (ctrl.trans (congrArg Prod.fst one).symm)).1
  let pred : Config d Q A := ⟨z,r,SingleSite.put c.board z b⟩
  have read : pred.read = b := by simp [Config.read,pred,SingleSite.put]
  refine ⟨pred,?_⟩
  have pos : shift z (M.move r b) = c.pos := by rw [move]; exact back_shift _ _
  change M.next r b = c.state at ctrl
  change M.write r b = c.board z at write
  simp only [step,read,show pred.pos = z from rfl,show pred.state = r from rfl,pos,ctrl,write]
  congr 1
  funext x
  by_cases hit : x = z <;> simp [hit,pred,SingleSite.put]

private theorem bound (z : Pos d) :
    ∃ r : Int, ∀ i, -r ≤ z i ∧ z i ≤ r := by
  have bounded (xs : List (Fin d)) : ∃ r : Int, ∀ i ∈ xs, -r ≤ z i ∧ z i ≤ r := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons i xs ih =>
      obtain ⟨r,h⟩ := ih
      refine ⟨max r (max (z i) (-z i)),fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl|mem
      · omega
      · have := h j mem; omega
  obtain ⟨r,h⟩ := bounded (List.finRange d)
  exact ⟨r,fun i => h i (List.mem_finRange i)⟩

private def finiteBoard (bg : Fin A) (b : Pos d → Fin A) : Prop :=
  ∃ r : Int, ∀ z, (∃ i, r < z i ∨ z i < -r) → b z = bg

private theorem stable (bg : Fin A) : SingleSite.Stable (finiteBoard (d := d) bg) := by
  rintro b ⟨r,h⟩ z a
  obtain ⟨l,inside⟩ := bound z
  refine ⟨max r l,?_⟩
  rintro x ⟨i,out⟩
  have miss : x ≠ z := by
    intro eq; subst x; have := inside i; omega
  exact (show SingleSite.put b z a x = b x from ite_eq_right miss).trans (h x ⟨i,by omega⟩)

def event (c : Config d Q A) : Head d Q × Fin A := ((c.pos,c.state),c.read)
def translate (v : Pos d) (e : Head d Q × Fin A) : Head d Q × Fin A :=
  ((shift e.1.1 v,e.1.2),e.2)

def Last (M : Machine d Q A) (c : Config d Q A) (k : Nat) :=
  ∀ t, k < t → (run M c t).pos ≠ (run M c k).pos

def Repeats (M : Machine d Q A) (c : Config d Q A) (p : Nat) (v : Pos d) (N : Nat) :=
  ∀ i, N ≤ i → event (run M c (i+p)) = translate v (event (run M c i))

def Entry (M : Machine d Q A) (c : Config d Q A) (p : Nat) (v : Pos d) (k : Nat) :=
  Repeats M c p v (k+1) ∧ event (run M c (k+p)) ≠ translate v (event (run M c k))

variable {c : Config d Q A} {v : Pos d} {p k : Nat}

private theorem event_run (M : Machine d Q A) (c : Config d Q A) (i : Nat) :
    SingleSite.obs (single M) (SingleSite.run (single M) (pack c) i) =
      event (run M c i) := by rw [← pack_run]; rfl

private theorem last_iff :
    Last M c k ↔ SingleSite.Last (single M) (pack (run M c k)) := by
  have pos (i : Nat) :
      (single M).site (SingleSite.run (single M)
        (SingleSite.step (single M) (pack (run M c k))) i).head = (run M c (k+1+i)).pos := by
    rw [pack_run]
    change (single M).site (SingleSite.run (single M)
      (SingleSite.run (single M) (pack c) (k+1)) i).head = _
    rw [← SingleSite.run_add,← pack_run]; rfl
  constructor
  · intro h i
    rw [pos]
    exact h _ (by omega)
  · intro h t ht
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [← pos]
    exact h i

/-- The full observation is position, internal state and the pre-write symbol.
The exact entry is k+1. The witness can have any finite amount of paint. -/
theorem realizable_iff (inj : Function.Injective (step M)) {bg : Fin A}
    (paint : FinitelyMany c bg) (hp : 0 < p) (rep : Repeats M c p v 0) (k : Nat) :
    (∃ r, FinitelyMany r bg ∧
      (∀ i, event (run M r (k+1+i)) = event (run M c (1+i))) ∧ Entry M r p v k) ↔
    Last M c 0 ∧ 2 ≤ A := by
  have onto : Function.Surjective (SingleSite.step (single M)) := by
    intro y
    obtain ⟨x,h⟩ := onto_of_injective inj (unpack y)
    exact ⟨pack x, congrArg pack h⟩
  have hf : Function.Injective (translate (Q := Q) (A := A) v) := by
    rintro ⟨⟨x,q⟩,a⟩ ⟨⟨y,r⟩,b⟩ h
    simp only [translate,Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (shift_inj h.1.1) h.1.2) h.2
  have tail : SingleSite.Repeats (single M) (pack c) (translate v) p 0 := by
    intro i hi
    rw [event_run,event_run]
    exact rep i hi
  have colors (a : Fin A) : (∃ b, b ≠ a) ↔ 2 ≤ A := by
    constructor
    · rintro ⟨b,ne⟩
      exact Nat.le_of_not_gt fun h => ne (Fin.ext (by omega))
    · intro h
      by_cases z : a.val = 0
      · exact ⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this; omega⟩
      · exact ⟨⟨0,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this; omega⟩
  have h := SingleSite.realizable_iff (c := pack c) (pack_injective.mp inj) onto
    (stable bg) paint hf hp tail k
  rw [colors,← show Last M c 0 ↔ SingleSite.Last (single M) (pack c) from last_iff] at h
  rw [← h]
  have align (r : Config d Q A) :
      SingleSite.Same (single M) (SingleSite.step (single M) (pack c))
        (SingleSite.run (single M) (pack r) (k+1)) ↔
        ∀ i, event (run M r (k+1+i)) = event (run M c (1+i)) := by
    change SingleSite.Same (single M) (SingleSite.run (single M) (pack c) 1) _ ↔ _
    simp only [SingleSite.Same,← SingleSite.run_add,event_run]
    exact ⟨fun eq i => (eq i).symm,fun eq i => (eq i).symm⟩
  have entry (r : Config d Q A) : SingleSite.Entry (single M) (pack r) (translate v) p k ↔
      Entry M r p v k := by
    simp only [SingleSite.Entry,SingleSite.Repeats,event_run,Entry,Repeats]
  constructor
  · rintro ⟨r,hr,s,e⟩
    exact ⟨pack r,hr,(align r).mpr s,(entry r).mpr e⟩
  · rintro ⟨r,hr,s,e⟩
    exact ⟨unpack r,hr,(align _).mp s,(entry _).mp e⟩

private theorem shifted (v : Pos d) (M : Machine d Q A) (c : Config d Q A) :
    ∃ b, ∀ i, event (run M c i) = translate v (event (run M b i)) := by
  let b : Config d Q A := ⟨back c.pos v,c.state,fun x => c.board (shift x v)⟩
  have agree (i : Nat) : Same (fun _ => 0) 0 v (run M b i) (run M c i) := by
    induction i with
    | zero => exact ⟨rfl,(back_shift _ _).symm,fun _ _ => rfl⟩
    | succ i ih => exact ih.step M (ih.read (by decide))
  refine ⟨b,fun i => ?_⟩
  have h := agree i
  exact Prod.ext (Prod.ext h.pos h.state) (h.read (by decide))

/-- Necessity even without a reference tail, finite paint or a nonzero drift.
Translate the later start back and compare two walks in the same frame. -/
theorem last_of_entry (inj : Function.Injective (step M)) (entry : Entry M c p v k) :
    Last M c k := by
  obtain ⟨b,shiftedRun⟩ := shifted v M (run M c (k+p))
  have ref (i : Nat) : event (run M c (k+i+p)) = translate v (event (run M b i)) := by
    rw [← shiftedRun,show k+i+p = k+p+i by omega]
    have eq := SingleSite.run_add (single M) (pack c) (k+p) i
    rw [← pack_run,← pack_run,← pack_run] at eq
    exact congrArg (fun r => event (unpack r)) eq
  have same : SingleSite.Same (single M) (SingleSite.step (single M) (pack (run M c k)))
      (SingleSite.step (single M) (pack b)) := by
    intro i
    rw [pack_run]
    change SingleSite.obs _ (SingleSite.run _
      (SingleSite.run (single M) (pack c) (k+1)) i) =
      SingleSite.obs _ (SingleSite.run _ (SingleSite.run (single M) (pack b) 1) i)
    rw [← SingleSite.run_add,← SingleSite.run_add,event_run,event_run,Nat.add_assoc]
    have eq := (entry.1 (k+(1+i)) (by omega)).symm.trans (ref (1+i))
    simp only [translate,Prod.mk.injEq] at eq
    exact Prod.ext (Prod.ext (shift_inj eq.1.1) eq.1.2) eq.2
  have diff : event (run M c k) ≠ event b := by
    intro e
    apply entry.2
    rw [e]; exact ref 0
  exact last_iff.mpr (SingleSite.last_of_merge (pack_injective.mp inj)
    (c := pack (run M c k)) (d := pack b) same diff).2.2

/-- All cyclic colour ants satisfy the local criterion, including words
with several phases prescribing the same turn. -/
theorem ant_injective (n : Nat) (right : Fin (n+1) → Bool) :
    Function.Injective (step (ant n right)) := by
  rw [injective_iff]
  intro q a r b head
  change (if right a then q+1 else q+3) = (if right b then r+1 else r+3) at head
  refine ⟨congrArg dir head,?_⟩
  intro ink
  change a+1 = b+1 at ink
  have inc (x : Fin (n+1)) : (x+1).val = (x.val+1)%(n+1) := by
    rw [Fin.val_add]
    change (x.val + 1%(n+1))%(n+1) = _
    rw [Nat.add_mod_mod]
  have he := congrArg Fin.val ink
  rw [inc,inc] at he
  have read : a = b := by
    have wrap (x : Fin (n+1)) :
        (x.val+1)%(n+1) = if x.val = n then 0 else x.val+1 := by
      split
      · rename_i h; rw [h,Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [wrap,wrap] at he
    apply Fin.ext
    split at he <;> split at he <;> omega
  subst b
  refine ⟨?_,rfl⟩
  have turn : ∀ (x y : Fin 4) (b : Bool),
      (if b then x+1 else x+3) = (if b then y+1 else y+3) → x = y := by decide
  exact turn q r (right a) head

end TurmiteInterop.Steady
