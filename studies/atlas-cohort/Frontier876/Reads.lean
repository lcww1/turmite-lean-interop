import Frontier876.Observe

/-!
# Counting different reads without unfolding translated walks

Each turn hit contributes one number, in order. We count departures
with unequal read phases, including repeated visits. The checker uses
the initial phases and the source visit table. For this counting pass
we require distinct coordinates, even though a replay alone allows
duplicate rows.
-/
namespace AtlasFrontier.Short.Through876.Reads
open TurmiteInterop TurmiteInterop.IntervalReplay TurmiteInterop.SparseReplay
open TurmiteInterop.Itinerary
set_option autoImplicit false

variable {w : Word} {g : Replay.Frame} {a b : Snapshot} {n : Nat}
  {p : Part w} {parts : List (Part w)} {ds : List Nat}
  {x y u : State} {xs : List TurnReplay.Entry} {v : Cell}

def consume (w : Word) (u : State) (ds : List Nat) : Part w → Option (List Nat)
  | @Part.turnHit _ x _ _ xs v _ =>
    match ds with
    | [] => none
    | d :: rest =>
      if (xs.map Prod.fst).Nodup ∧
        (xs.map (fun e => if x.symbols e.1 = u.symbols (shift v e.1) then 0 else e.2)).sum = d
      then some rest else none
  | _ => some ds

def run (g : Replay.Frame) (w : Word) (a : Snapshot) (ds : List Nat) :
    List (Part w) → Option Snapshot
  | [] => if ds.isEmpty then some a else none
  | p :: ps => do
    let mid ← IntervalReplay.apply g w a p
    let rest ← consume w (SparseReplay.decode g a) ds p
    run g w mid rest ps

def check (g : Replay.Frame) (w : Word) (a : Snapshot) (n : Nat) (b : Snapshot)
    (parts : List (Part w)) (ds : List Nat) : Bool :=
  decide (duration parts = n) && decide (run g w a ds parts = some b)

theorem checked (ok : check g w a n b parts ds = true) :
    IntervalReplay.check g w a n b parts = true := by
  simp only [check,IntervalReplay.check,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  refine ⟨ok.1,?_⟩
  have h := ok.2
  clear ok
  induction parts generalizing a ds with
  | nil =>
    cases ds <;> simp [run, IntervalReplay.run] at h ⊢
    exact h
  | cons p ps ih =>
    rw [run] at h
    rw [IntervalReplay.run]
    cases step : IntervalReplay.apply g w a p with
    | none => simp [step] at h
    | some c =>
      cases left : consume w (SparseReplay.decode g a) ds p with
      | none => simp [step,left] at h
      | some tail => exact ih (a := c) (ds := tail) (by simpa [step,left] using h)

theorem certify (ok : check g w a n b parts ds = true) : Segment g w a b n :=
  IntervalReplay.certify (checked ok)

/-- Actual unequal departures on two infinite walks up to time n. -/
def unequal (w : Word) (x u : State) : Nat → Nat
  | 0 => 0
  | k+1 => unequal w x u k + if old w x k = old w u k then 0 else 1

def contribution (w : Word) (u : State) : Part w → List Nat
  | @Part.turnHit _ x _ n _ _ _ => [unequal w x u n]
  | _ => []

def differences (w : Word) (u : State) : List (Part w) → List Nat
  | [] => []
  | p :: ps => contribution w u p ++ differences w (walk w u p.duration) ps

private theorem cancel {a b l : Nat} (ha : a < l) (hb : b < l) (k : Nat) :
    (a+k) % l = (b+k) % l ↔ a = b := by
  have undo : ∀ c, c < l → ((c+k)%l + (l-k%l)) % l = c := by
    intro c hc
    have h : k%l < l := Nat.mod_lt _ (by omega)
    rw [← Nat.add_mod_mod c k l, Nat.mod_add_mod, Nat.add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt h), Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  constructor
  · intro h
    exact (undo a ha).symm.trans (by rw [h, undo b hb])
  · rintro rfl; rfl

theorem read_iff (proof : TurnReplay.Certificate w x y n xs)
    (m : TurnReplay.Match w x u xs v) {i : Nat} (lt : i < n) :
    old w x i = old w u i ↔ x.symbols (pos w x i) = u.symbols (shift v (pos w x i)) := by
  obtain ⟨e,mem,at_i⟩ := List.mem_map.mp (proof.base.covered i lt)
  obtain ⟨ha,hb,_⟩ := TurnReplay.agrees_iff.mp (m.turns e mem)
  have prev := proof.prefix m (Nat.le_of_lt lt)
  change ink w x i (pos w x i) = ink w u i (pos w u i) ↔ _
  rw [prev.cell,← at_i,(prev.phases e mem).1,(prev.phases e mem).2,cancel ha hb]

private def total (X : Nat → Cell) (P : Cell → Bool) (sites : List Cell) (k : Nat) :=
  (sites.map (fun z => if P z then 0 else rank X z k)).sum

private theorem total_step (X : Nat → Cell) (P : Cell → Bool) (sites : List Cell) (k : Nat)
    (distinct : sites.Nodup) :
    total X P sites (k+1) = total X P sites k +
      if X k ∈ sites then (if P (X k) then 0 else 1) else 0 := by
  induction sites with
  | nil => simp [total]
  | cons z zs ih =>
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp distinct
    specialize ih uniq
    simp only [total,List.map_cons,List.sum_cons,rank,List.mem_cons] at ih ⊢
    by_cases eq : z = X k
    · subst z
      cases P (X k) <;> simp [fresh] at ih ⊢ <;> omega
    · simp [eq,Ne.symm eq,ih,Nat.add_assoc]

theorem tally (proof : TurnReplay.Certificate w x y n xs)
    (m : TurnReplay.Match w x u xs v) (distinct : (xs.map Prod.fst).Nodup) :
    unequal w x u n =
      (xs.map (fun e => if x.symbols e.1 = u.symbols (shift v e.1) then 0 else e.2)).sum := by
  let P := fun z => decide (x.symbols z = u.symbols (shift v z))
  have aux : ∀ k, k ≤ n →
      unequal w x u k = total (pos w x) P (xs.map Prod.fst) k := by
    intro k le
    induction k with
    | zero =>
      simp [unequal,total,rank]
      clear proof m distinct
      induction xs with
      | nil => rfl
      | cons p ps ih => simp [ih.symm]
    | succ k ih =>
      rw [unequal,ih (by omega),total_step _ _ _ _ distinct,ite_eq_left (proof.base.covered k le)]
      simp only [P,decide_eq_true_eq,read_iff proof m le]
  rw [aux n (Nat.le_refl _)]
  simp only [total,List.map_map,Function.comp_def,P,decide_eq_true_eq]
  congr 1
  exact List.map_congr_left fun e mem => by rw [proof.tally e mem]

theorem consume_sound {tail : List Nat}
    (step : IntervalReplay.apply g w a p = some b)
    (h : consume w (SparseReplay.decode g a) ds p = some tail) :
    ds = contribution w (SparseReplay.decode g a) p ++ tail := by
  cases p with
  | turnHit v proof =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [consume] at h
      split at h
      next ok =>
        cases Option.some.inj h
        have m := TurnReplay.match_of_check (turnHit_iff.mp step).2
        simp only [contribution,tally proof m ok.1,ok.2,List.cons_append,List.nil_append]
      next => contradiction
  | _ => exact Option.some.inj h

theorem sound (ok : check g w a n b parts ds = true) :
    IntervalReplay.check g w a n b parts = true ∧
    differences w (SparseReplay.decode g a) parts = ds := by
  refine ⟨checked ok,?_⟩
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  clear ok
  induction parts generalizing a ds with
  | nil => cases ds <;> simp [run,differences] at h ⊢
  | cons p ps ih =>
    rw [run] at h
    cases step : IntervalReplay.apply g w a p with
    | none => simp [step] at h
    | some c =>
      cases left : consume w (SparseReplay.decode g a) ds p with
      | none => simp [step,left] at h
      | some tail =>
        have done := ih (a := c) (ds := tail) (by simpa [step,left] using h)
        rw [differences,(apply_sound step).destination,done,← consume_sound step left]

/-- The compact source can be replaced by its seed on any checked walk. -/
theorem seed_unequal {s : State} {i : Nat} {proof : TurnReplay.Certificate w x y n xs}
    (seed : Event w s i (.turnSeed proof)) (u : State) :
    unequal w x u n = unequal w (walk w s i) u n := by
  suffices ∀ k, k ≤ n → unequal w x u k = unequal w (walk w s i) u k from
    this n (Nat.le_refl n)
  intro k le
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [unequal,unequal,ih (by omega),(proof.base.observation seed.turnSeed_match le).2.2]

def turnHits : List (Part w) → Nat
  | [] => 0
  | .turnHit _ _ :: ps => turnHits ps + 1
  | _ :: ps => turnHits ps

private theorem advance_by (w : Word) (s : State) (i j : Nat) :
    walk w s (i+j) = walk w (walk w s i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (step w) ih

theorem difference_at (u : State) (left right : List (Part w))
    (proof : TurnReplay.Certificate w x y n xs) (v : Cell) :
    (differences w u (left ++ .turnHit v proof :: right))[turnHits left]? =
      some (unequal w x (walk w u (duration left)) n) := by
  induction left generalizing u with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append,differences,show duration (p :: ps) = p.duration + duration ps from rfl,
      advance_by, ← ih]
    cases p <;> rfl

/-- A checked number refers to two actual subwalks whenever a seed for
the same certificate occurs at time i. Indices count only turn hits. -/
theorem paired {s : State} {m i k d : Nat} {left right : List (Part w)}
    {proof : TurnReplay.Certificate w x y k xs}
    (start : walk w s m = SparseReplay.decode g a)
    (ok : check g w a n b parts ds = true)
    (atPart : parts = left ++ .turnHit v proof :: right)
    (earlier : Event w s i (.turnSeed proof))
    (picked : ds[turnHits left]? = some d) :
    unequal w (walk w s i) (walk w s (m + duration left)) k = d := by
  rw [← (sound ok).2,atPart,difference_at,seed_unequal earlier] at picked
  rw [advance_by,start]
  exact Option.some.inj picked

end AtlasFrontier.Short.Through876.Reads
