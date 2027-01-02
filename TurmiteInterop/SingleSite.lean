module

/-!
# Which observations can immediately precede a given future?

A generalisation of Merlin's last-departure argument. The head contains the
entire control, including the address of the site read and written. No
geometry, period or finiteness is required. See docs/LastDeparture.md.
-/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.SingleSite
universe u v w

structure Rule (H : Type u) (X : Type v) (A : Type w) where
  site : H → X
  next : H × A → H
  write : H × A → A

structure Config (H : Type u) (X : Type v) (A : Type w) where
  head : H
  tape : X → A

variable {H : Type u} {X : Type v} {A : Type w}
variable (m : Rule H X A)

open Classical in
noncomputable def put (f : X → A) (z : X) (a : A) (x : X) :=
  if x = z then a else f x

def obs (c : Config H X A) : H × A := (c.head, c.tape (m.site c.head))

noncomputable def step (c : Config H X A) : Config H X A :=
  ⟨m.next (obs m c), put c.tape (m.site c.head) (m.write (obs m c))⟩

noncomputable def run (c : Config H X A) : Nat → Config H X A
  | 0 => c
  | n+1 => step m (run c n)

def Same (c d : Config H X A) : Prop := ∀ i, obs m (run m c i) = obs m (run m d i)
def Unused (c : Config H X A) (z : X) : Prop := ∀ i, m.site (run m c i).head ≠ z
def Last (c : Config H X A) : Prop := Unused m (step m c) (m.site c.head)

/-- The candidate event is the last observation before the prescribed future.
The tape on sites never seen by that future is deliberately unconstrained. -/
def Possible (future : Config H X A) (e : H × A) : Prop :=
  ∃ c, obs m c = e ∧ Same m future (step m c)

variable {m} {c d : Config H X A} {e f : H × A}

theorem run_add (m : Rule H X A) (c : Config H X A) (k i : Nat) :
    run m c (k+i) = run m (run m c k) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (step m) ih

private theorem tail (m : Rule H X A) (c : Config H X A) (i : Nat) :
    run m c (i+1) = run m (step m c) i := by
  rw [Nat.add_comm,run_add]; rfl

/-- A first future read reveals the current symbol. -/
theorem Same.initial (h : Same m c d) (i : Nat) :
    c.tape (m.site (run m c i).head) = d.tape (m.site (run m c i).head) := by
  induction i generalizing c d with
  | zero =>
    have now : obs m c = obs m d := h 0
    have head : c.head = d.head := congrArg Prod.fst now
    simpa only [run,obs,head] using congrArg Prod.snd now
  | succ i ih =>
    have next : Same m (step m c) (step m d) := fun j => by
      rw [← tail,← tail]; exact h _
    have later := ih next
    have now : obs m c = obs m d := h 0
    have start : c.head = d.head := congrArg Prod.fst now
    rw [tail]
    by_cases hit : m.site (run m (step m c) i).head = m.site c.head
    · rw [hit]; simpa only [obs,start] using congrArg Prod.snd now
    · have away := hit
      rw [start] at away
      exact (show c.tape _ = (step m c).tape (m.site (run m (step m c) i).head) from
        (ite_eq_right hit).symm).trans (later.trans (ite_eq_right away))

theorem same_iff : Same m c d ↔ c.head = d.head ∧
    ∀ i, c.tape (m.site (run m c i).head) = d.tape (m.site (run m c i).head) := by
  refine ⟨fun h => ⟨congrArg Prod.fst (h 0),h.initial⟩,?_⟩
  rintro ⟨head,tape⟩
  have agree (i : Nat) : (run m c i).head = (run m d i).head ∧
      ∀ j, (run m c i).tape (m.site (run m c j).head) =
        (run m d i).tape (m.site (run m c j).head) := by
    induction i with
    | zero => exact ⟨head,tape⟩
    | succ i ih =>
      have now : obs m (run m c i) = obs m (run m d i) := by
        rw [obs,obs,ih.2 i,ih.1]
      rw [run,run]
      refine ⟨congrArg m.next now, fun j => ?_⟩
      simp only [step,put,now,ih.1,ih.2 j]
  intro i
  rw [obs,obs,(agree i).2 i,(agree i).1]

private theorem install (head : m.next e = c.head)
    (ok : Unused m c (m.site e.1) ∨ m.write e = c.tape (m.site e.1)) :
    let d : Config H X A := ⟨e.1,put c.tape (m.site e.1) e.2⟩
    obs m d = e ∧ Same m c (step m d) := by
  intro d
  have event : obs m d = e := by simp [obs,d,put]
  refine ⟨event,same_iff.mpr ⟨?_,?_⟩⟩
  · simp only [step,event,head]
  · intro i
    by_cases hit : m.site (run m c i).head = m.site e.1
    · have eq := ok.resolve_left (fun miss => miss i hit)
      simp only [step,event,hit,eq,show d.head = e.1 from rfl,ite_true,put]
    · simp only [step,event,show d.head = e.1 from rfl,put,ite_eq_right hit]
      exact (ite_eq_right hit).symm

/-- Exactly the local constraints, even for an irreversible rule. -/
theorem possible_iff : Possible m c e ↔ m.next e = c.head ∧
    (Unused m c (m.site e.1) ∨ m.write e = c.tape (m.site e.1)) := by
  constructor
  · rintro ⟨d,rfl,h⟩
    refine ⟨(same_iff.mp h).1.symm,?_⟩
    by_cases seen : Unused m c (m.site d.head)
    · exact Or.inl seen
    right
    have visit : ∃ i, m.site (run m c i).head = m.site d.head := by
      exact Classical.byContradiction fun no => seen (fun i hit => no ⟨i,hit⟩)
    obtain ⟨i,hit⟩ := visit
    have eq := (h.initial i).symm
    rw [hit] at eq
    simpa only [step,put,ite_true,obs] using eq
  · rintro ⟨head,ok⟩
    exact ⟨_,install head ok⟩

private theorem restore (m : Rule H X A) (tape : X → A) (e : H × A)
    (wrote : tape (m.site e.1) = m.write e) :
    step m ⟨e.1,put tape (m.site e.1) e.2⟩ = ⟨m.next e,tape⟩ := by
  have get : obs m ⟨e.1,put tape (m.site e.1) e.2⟩ = e := by simp [obs,put]
  simp only [step,get]
  congr 1
  funext x
  by_cases hit : x = m.site e.1
  · simp [put,hit,wrote]
  · simp [put,hit]

/-- Global injectivity forces a unique previous address at a given next head.
Two different addresses could accommodate both writes on the same output tape. -/
theorem recover (inj : Function.Injective (step m)) (head : m.next e = m.next f) :
    m.site e.1 = m.site f.1 ∧ (m.write e = m.write f → e = f) := by
  have unique (b : X → A) (he : b (m.site e.1) = m.write e)
      (hf : b (m.site f.1) = m.write f) : e = f := by
    have middle : (⟨m.next e,b⟩ : Config H X A) = ⟨m.next f,b⟩ := by rw [head]
    have eq := (restore m b e he).trans (middle.trans (restore m b f hf).symm)
    simpa [obs,put,Prod.ext_iff] using congrArg (obs m) (inj eq)
  constructor
  · apply Classical.byContradiction
    intro ne
    have eq := unique (put (fun _ => m.write e) (m.site f.1) (m.write f))
      (by simp [put,ne]) (by simp [put])
    exact ne (by rw [eq])
  · exact fun h => unique (fun _ => m.write e) rfl h

/-- With an injective step, a return forces the entire preceding event. -/
theorem possible_of_injective (inj : Function.Injective (step m)) :
    Possible m (step m c) e ↔ m.next e = m.next (obs m c) ∧ (Last m c ∨ e = obs m c) := by
  rw [possible_iff]
  change (m.next e = m.next (obs m c) ∧ _) ↔ _
  apply and_congr_right
  intro head
  obtain ⟨site,unique⟩ := recover inj head
  change m.site e.1 = m.site c.head at site
  have write : (step m c).tape (m.site c.head) = m.write (obs m c) := by simp [step,put]
  rw [site,write]
  exact or_congr Iff.rfl ⟨unique,congrArg m.write⟩

/-- Unequal preceding events with equal futures must leave different symbols
at one common address. This also applies to nonperiodic walks. -/
theorem last_of_merge (inj : Function.Injective (step m))
    (same : Same m (step m c) (step m d)) (ne : obs m c ≠ obs m d) :
    m.site c.head = m.site d.head ∧ m.write (obs m c) ≠ m.write (obs m d) ∧ Last m c := by
  have h := (possible_of_injective inj (c := c) (e := obs m d)).mp ⟨d,rfl,same⟩
  have u := recover inj h.1.symm
  exact ⟨u.1,fun eq => ne (u.2 eq),h.2.resolve_right (Ne.symm ne)⟩

/-- Surjectivity supplies every post-write symbol. Injectivity makes the
corresponding predecessor observation unique. -/
theorem predecessor_alphabet (inj : Function.Injective (step m))
    (onto : Function.Surjective (step m)) (c : Config H X A) (a : A) :
    ∃ e, m.next e = (step m c).head ∧ m.write e = a ∧
      (∀ f, m.next f = (step m c).head → m.write f = a → f = e) ∧
      (Possible m (step m c) e ↔ Last m c ∨ a = m.write (obs m c)) := by
  let y : Config H X A :=
    ⟨(step m c).head, put (step m c).tape (m.site c.head) a⟩
  obtain ⟨d,hd⟩ := onto y
  have head : m.next (obs m d) = m.next (obs m c) := congrArg Config.head hd
  obtain ⟨site,unique⟩ := recover inj head
  change m.site d.head = m.site c.head at site
  have write : m.write (obs m d) = a := by
    calc
      _ = (step m d).tape (m.site d.head) := by simp [step,put]
      _ = a := by rw [hd,site]; simp [y,put]
  refine ⟨obs m d,head,write,fun f hf hw =>
    (recover inj (hf.trans head.symm)).2 (hw.trans write.symm),?_⟩
  rw [possible_of_injective inj,and_iff_right head,← write]
  exact or_congr Iff.rfl ⟨congrArg m.write,unique⟩

/-- For example, all tapes, or all finite changes to a fixed background. -/
def Stable (P : (X → A) → Prop) : Prop :=
  ∀ b, P b → ∀ z a, P (put b z a)

variable {P : (X → A) → Prop}

theorem stable_finite (bg : X → A) :
    Stable (fun b => ∃ xs : List X, ∀ x, x ∉ xs → b x = bg x) := by
  rintro b ⟨xs,h⟩ z a
  refine ⟨z::xs,fun x hx => ?_⟩
  simp only [List.mem_cons,not_or] at hx
  simp [put,hx.1,h x hx.2]

theorem rewind (onto : Function.Surjective (step m)) (closed : Stable P)
    (ok : P c.tape) (k : Nat) : ∃ r, P r.tape ∧ run m r k = c := by
  induction k with
  | zero => exact ⟨c,ok,rfl⟩
  | succ k ih =>
    obtain ⟨r,hr,back⟩ := ih
    obtain ⟨b,rfl⟩ := onto r
    have eq : put (step m b).tape (m.site b.head) ((obs m b).2) = b.tape := by
      funext z
      by_cases hz : z = m.site b.head <;> simp [step,put,obs,hz]
    exact ⟨b,eq ▸ closed _ hr _ _,(tail m b k).trans back⟩

/-- Fix the continuation, the clock k of the preceding event, and even the
symbol it must leave. Stability allows finite paint without a mark budget. -/
theorem at_clock (onto : Function.Surjective (step m)) (closed : Stable P)
    (ok : P c.tape) (k : Nat) :
    (∃ r, P r.tape ∧ obs m (run m r k) = e ∧ Same m c (run m r (k+1))) ↔
      Possible m c e := by
  constructor
  · rintro ⟨r,_,h,same⟩
    exact ⟨_,h,same⟩
  · intro possible
    obtain ⟨head,ok'⟩ := possible_iff.mp possible
    let d : Config H X A := ⟨e.1,put c.tape (m.site e.1) e.2⟩
    obtain ⟨r,hr,eq⟩ := rewind onto closed (c := d) (closed _ ok _ _) k
    refine ⟨r,hr,?_⟩
    rw [run,eq]
    exact install head ok'

/-- Sharp last-departure theorem, with no periodicity hypothesis. -/
theorem alternative_iff (inj : Function.Injective (step m))
    (onto : Function.Surjective (step m)) (closed : Stable P) (ok : P c.tape) (k : Nat) :
    (∃ r, P r.tape ∧ obs m (run m r k) ≠ obs m c ∧ Same m (step m c) (run m r (k+1))) ↔
    Last m c ∧ ∃ a, a ≠ m.write (obs m c) := by
  constructor
  · rintro ⟨r,_,ne,same⟩
    have h := last_of_merge inj (d := run m r k) same (Ne.symm ne)
    exact ⟨h.2.2,_,Ne.symm h.2.1⟩
  · rintro ⟨last,a,diff⟩
    obtain ⟨e,_,write,_,iff⟩ := predecessor_alphabet inj onto c a
    have ok' : P (step m c).tape := closed _ ok _ _
    obtain ⟨r,hr,eq,same⟩ := (at_clock onto closed ok' k).mpr (iff.mpr (.inl last))
    exact ⟨r,hr,fun he => diff (write.symm.trans (congrArg m.write (eq.symm.trans he))),same⟩

/-- A specified symmetry of the observed event, such as a spatial shift.
Only injectivity of this map is needed on a realised reference tail. -/
def Repeats (m : Rule H X A) (c : Config H X A) (F : H × A → H × A) (p N : Nat) :=
  ∀ i, N ≤ i → obs m (run m c (i+p)) = F (obs m (run m c i))

/-- Put the boundary immediately after k. Require success at every subsequent
clock and an actual mismatch at k. -/
def Entry (m : Rule H X A) (r : Config H X A) (F : H × A → H × A) (p k : Nat) :=
  Repeats m r F p (k+1) ∧ obs m (run m r (k+p)) ≠ F (obs m (run m r k))

theorem entry_iff {F : H × A → H × A} {p k : Nat} {r : Config H X A}
    (hf : Function.Injective F) (hp : 0 < p) (rep : Repeats m c F p 0)
    (same : Same m (step m c) (run m r (k+1))) :
    Entry m r F p k ↔ obs m (run m r k) ≠ obs m c := by
  have arg (i : Nat) (hi : 0 < i) : obs m (run m r (k+i)) = obs m (run m c i) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [← Nat.add_assoc,run_add m r,run_add m c]
    exact (same j).symm
  have tail_rep : Repeats m r F p (k+1) := by
    intro i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
    rw [Nat.add_assoc,arg _ (by omega),arg j (by omega)]
    exact rep _ (by omega)
  have atP : obs m (run m c p) = F (obs m c) := by
    simpa only [Nat.zero_add,run] using rep 0 (by omega)
  rw [Entry,and_iff_right tail_rep,arg p hp,atP]
  exact ⟨fun h e => h (congrArg F e.symm),fun h e => h (hf e).symm⟩

/-- For each proposed write there is a unique event giving the required next
head. At a last departure, precisely the writes other than the original
give exact entry at k+1. Uniqueness concerns events, not whole seeds. -/
theorem entry_by_write (inj : Function.Injective (step m))
    (onto : Function.Surjective (step m)) (closed : Stable P) (ok : P c.tape)
    {F : H × A → H × A} {p : Nat} (hf : Function.Injective F) (hp : 0 < p)
    (rep : Repeats m c F p 0) (k : Nat) (a : A) :
    ∃ e, m.next e = (step m c).head ∧ m.write e = a ∧
      ∀ f, m.write f = a →
        ((∃ r, P r.tape ∧ obs m (run m r k) = f ∧
          Same m (step m c) (run m r (k+1)) ∧ Entry m r F p k) ↔
          Last m c ∧ a ≠ m.write (obs m c) ∧ f = e) := by
  obtain ⟨e,head,write,unique,possible⟩ := predecessor_alphabet inj onto c a
  refine ⟨e,head,write,fun f hw => ⟨?_,?_⟩⟩
  · rintro ⟨r,_,rfl,same,entry⟩
    have ne := (entry_iff hf hp rep same).mp entry
    obtain ⟨_,diff,last⟩ := last_of_merge inj same (Ne.symm ne)
    have next : m.next (obs m (run m r k)) = (step m c).head :=
      (congrArg Prod.fst (same 0)).symm
    exact ⟨last,fun h => diff (hw.trans h).symm,unique _ next hw⟩
  · rintro ⟨last,diff,rfl⟩
    have ok' : P (step m c).tape := closed _ ok _ _
    obtain ⟨r,hr,eq,same⟩ := (at_clock onto closed ok' k).mpr (possible.mpr (.inl last))
    refine ⟨r,hr,eq,same,(entry_iff hf hp rep same).mpr ?_⟩
    exact fun h => diff (hw.symm.trans (congrArg m.write (eq.symm.trans h)))

theorem realizable_iff (inj : Function.Injective (step m))
    (onto : Function.Surjective (step m)) (closed : Stable P) (ok : P c.tape)
    {F : H × A → H × A} {p : Nat} (hf : Function.Injective F) (hp : 0 < p)
    (rep : Repeats m c F p 0) (k : Nat) :
    (∃ r, P r.tape ∧ Same m (step m c) (run m r (k+1)) ∧ Entry m r F p k) ↔
    Last m c ∧ ∃ a, a ≠ m.write (obs m c) := by
  rw [← alternative_iff inj onto closed ok k]
  exact ⟨fun ⟨r,h,s,e⟩ => ⟨r,h,(entry_iff hf hp rep s).mp e,s⟩,
    fun ⟨r,h,e,s⟩ => ⟨r,h,s,(entry_iff hf hp rep s).mpr e⟩⟩

/-- A local way to discharge global injectivity without constructing an inverse. -/
theorem injective_iff : Function.Injective (step m) ↔
    ∀ e f, m.next e = m.next f →
      m.site e.1 = m.site f.1 ∧ (m.write e = m.write f → e = f) := by
  refine ⟨fun inj _ _ => recover inj,?_⟩
  intro localRule c d eq
  obtain ⟨site,unique⟩ := localRule (obs m c) (obs m d) (congrArg Config.head eq)
  change m.site c.head = m.site d.head at site
  have ev : obs m c = obs m d := by
    apply unique
    have atSite := congrArg (fun b => b.tape (m.site c.head)) eq
    simpa only [step,put,site,ite_true] using atSite
  have head : c.head = d.head := congrArg Prod.fst ev
  have tape : c.tape = d.tape := by
    funext x
    by_cases hit : x = m.site c.head
    · simpa only [hit,obs,head] using congrArg Prod.snd ev
    · have miss : x ≠ m.site d.head := by rwa [← head]
      simpa only [step,put,ite_eq_right hit,ite_eq_right miss] using
        congrArg (fun b => b.tape x) eq
  cases c; cases d; simp_all

end TurmiteInterop.SingleSite
