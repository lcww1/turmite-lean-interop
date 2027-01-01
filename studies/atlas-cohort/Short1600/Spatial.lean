import TurmiteInterop.GroupedVisits
import Short1300.Transfer
import LastFailure.Inventory

/-! Finite tests for spatial periods of the constraints imposed by a blank walk.
The same argument works for any feature of the number of departures. -/
namespace AtlasFrontier.Short1600.Spatial
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short700.Packets
set_option autoImplicit false

variable {α : Type} {w : Word} {g v : Cell} {n m d : Nat}
    {p : Plan w blank} {f : Nat → α} {t : Table}

def Stable (p : Plan w blank) (g : Cell) (f : Nat → α) (n : Nat) : Prop :=
  ∀ z, f (amount p z) = f (amount p (move g n z))

theorem move_add (g : Cell) (a b : Nat) (z : Cell) :
    move g b (move g a z) = move g (a+b) z := by
  simp only [move,scale,shift,Int.natCast_add,Int.add_mul,Prod.mk.injEq]
  omega

theorem Stable.multiple (period : Stable p g f m) (k : Nat) : Stable p g f (m*k) := by
  intro z
  induction k with
  | zero => simp [move,shift,scale]
  | succ k ih =>
    rw [Nat.mul_succ,← move_add]
    exact ih.trans (period _)

theorem Stable.reduce (period : Stable p g f m) (other : Stable p g f n) :
    Stable p g f (n%m) := by
  intro z
  have e := period.multiple (n/m) (move g (n%m) z)
  rw [move_add,Nat.mod_add_div] at e
  exact (other _).trans e.symm

/-- Every nonzero residue generates a subgroup containing a tested shift. -/
def covers (m : Nat) (tests : List Nat) : Bool :=
  (List.range m).all fun i => i==0 ||
    (List.range m).any fun k => tests.contains ((i*k)%m)

/-- To exclude every proper divisor it suffices to exhibit a clash at each
tested shift. The definition of covers also allows any other sufficient set. -/
theorem characterize {tests : List Nat} (positive : 0 < m) (period : Stable p g f m)
    (cover : covers m tests = true) (clash : ∀ k ∈ tests, ¬ Stable p g f k) (n : Nat) :
    Stable p g f n ↔ m ∣ n := by
  constructor
  · intro h
    have test := List.all_eq_true.mp cover (n%m) (List.mem_range.mpr (Nat.mod_lt _ positive))
    rcases Bool.or_eq_true_iff.mp test with zero | some
    · exact Nat.dvd_of_mod_eq_zero (eq_of_beq zero)
    obtain ⟨k,_,hk⟩ := List.any_eq_true.mp some
    exact (clash _ (List.contains_iff_mem.mp hk)
      (period.reduce ((period.reduce h).multiple k))).elim
  rintro ⟨k,rfl⟩
  exact period.multiple k

theorem clash {ks : List Cell} (z : Cell) (h : p.keys = ks) (disp : p.v = v)
    (different : f (ks.count (driftKey v z)) ≠ f (ks.count (driftKey v (move g n z)))) :
    ¬ Stable p g f n := by
  intro same
  apply different
  simpa only [amount,h,disp] using same z

private theorem key_move (hv : v ≠ (0,0)) (g : Cell) (n : Nat) (z : Cell) :
    driftKey v (move g n (driftKey v z)) = driftKey v (move g n z) := by
  by_cases h : 0 ≤ copyIndex v z
  · rw [← driftKey_shift hv (move g n (driftKey v z)) (copyIndex v z).toNat]
    congr 1
    simp only [move,shift,driftKey,scale,Int.toNat_of_nonneg h,Prod.mk.injEq]
    omega
  rw [← driftKey_shift hv (move g n z) (-copyIndex v z).toNat]
  congr 1
  simp only [move,shift,driftKey,scale,Int.toNat_of_nonneg (show 0 ≤ -copyIndex v z by omega),
    Int.neg_mul,Prod.mk.injEq]
  omega

/-- Check forward motion of every nondefault class. A visited and an
unvisited class can have the same value, e.g. neither is forced. -/
def tableTest [DecidableEq α] (v g : Cell) (n : Nat) (f : Nat → α) (t : Table) :=
  t.all fun r => decide (f r.2 = f 0) || t.any fun s =>
    decide (s.1 = driftKey v (move g n r.1) ∧ f r.2 = f s.2)

/-- A forward check suffices. A default class cannot enter the nondefault
set, because cycling from that image would return to the original class. -/
theorem from_table [DecidableEq α] (c : Census p t) (disp : p.v = v)
    (positive : 0 < d) (full : scale g d = v)
    (test : tableTest v g n f t = true) : Stable p g f n := by
  subst v
  have step (z : Cell) (active : f (amount p z) ≠ f 0) :
      f (amount p z) = f (amount p (move g n z)) := by
    have seen : driftKey p.v z ∈ p.keys := by
      apply Classical.byContradiction
      intro absent
      exact active (by rw [amount,List.count_eq_zero_of_not_mem absent])
    obtain ⟨r,hr,eq⟩ := c.row seen
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp test r hr) with idle | live
    · apply (active _).elim
      rw [amount,← eq,c.count hr]
      exact of_decide_eq_true idle
    obtain ⟨s,hs,ok⟩ := List.any_eq_true.mp live
    obtain ⟨next,same⟩ := of_decide_eq_true ok
    rw [eq,key_move p.moves] at next
    rw [amount,amount,← next,← eq,c.count hr,c.count hs]
    exact same
  intro z
  by_cases idle : f (amount p z) = f 0
  · rw [idle]
    apply Eq.symm
    apply Classical.byContradiction
    intro now
    have cycle (i : Nat) : f (amount p (move g ((i+1)*n) z)) ≠ f 0 := by
      induction i with
      | zero => simpa using now
      | succ i ih =>
        have more := step _ ih
        rw [move_add] at more
        rw [Nat.succ_mul,← more]
        exact ih
    have back := cycle (d-1)
    have eq : scale g (d*n) = scale p.v n := by
      rw [← full]
      simp only [scale,Prod.mk.injEq,Int.natCast_mul]
      rw [Int.mul_comm (d:Int) (n:Int),Int.mul_assoc,Int.mul_assoc]
      exact ⟨rfl,rfl⟩
    rw [Nat.sub_add_cancel positive,move,eq,amount,driftKey_shift p.moves] at back
    exact back idle
  exact step _ idle

theorem perm {ks : List Cell} (test : Grouped.sort 15 ks = expand t) :
    (expand t).Perm ks := test ▸ Grouped.sort_perm 15 ks

def palette (w : Word) (m : Nat) := Short19.phases w m 0
def fixed (w : Word) (m : Nat) := (palette w m).all fun a => a == 0
def allows (w : Word) (a m : Nat) := (palette w m).contains a

theorem fixed_iff (h : Down p.v g) (n : Nat) :
    Period w g n ↔ Stable p g (fixed w) n := by
  rw [period_iff p h]
  unfold Stable
  apply forall_congr'
  intro z
  rw [Bool.eq_iff_iff]
  simp only [fixed,palette,forced,choices,List.all_eq_true,beq_iff_eq]

theorem allowed (h : Down p.v g) (period : PalettePeriod w g n) (a : Nat) :
    Stable p g (allows w a) n := by
  intro z
  apply Bool.eq_iff_iff.mpr
  simpa only [allows,palette,choices,List.contains_iff_mem] using (palette_iff p h n).mp period z a

theorem phase (h : Down p.v g) (period : Stable p g (palette w) n) :
    PalettePeriod w g n := by
  apply (palette_iff p h n).mpr
  intro z a
  change a ∈ palette w (amount p z) ↔ a ∈ palette w (amount p (move g n z))
  rw [period z]

structure Periods (w : Word) (g : Cell) (visits phases forced : Nat) : Prop where
  counts : ∀ n, VisitPeriod w g n ↔ visits ∣ n
  colours : ∀ n, PalettePeriod w g n ↔ phases ∣ n
  sites : ∀ n, Period w g n ↔ forced ∣ n

theorem equal_levels (h : Down p.v g)
    (upper : ∀ n, d ∣ n → VisitPeriod w g n)
    (lower : ∀ n, Period w g n → d ∣ n) : Periods w g d d d :=
  ⟨fun n => ⟨fun e => lower n (visits_palette p h n e).forced,upper n⟩,
   fun n => ⟨fun e => lower n e.forced,fun a => visits_palette p h n (upper n a)⟩,
   fun n => ⟨lower n,fun a => (visits_palette p h n (upper n a)).forced⟩⟩

theorem Stable.map {β : Type} {u : Nat → β} (h : Stable p g f n)
    (cast : ∀ a b, f a = f b → u a = u b) : Stable p g u n :=
  fun z => cast _ _ (h z)

def colours (w : Word) (m : Nat) := fun a => allows w a m

theorem colours_iff (h : Down p.v g) (n : Nat) :
    PalettePeriod w g n ↔ Stable p g (colours w) n := by
  constructor
  · intro H z
    funext a
    exact allowed h H a z
  intro H
  apply (palette_iff p h n).mpr
  intro z a
  have eq := congrFun (H z) a
  simpa only [colours,allows,palette,choices,List.contains_iff_mem] using Bool.eq_iff_iff.mp eq

theorem phases_of_list (h : Stable p g (palette w) n) : Stable p g (colours w) n :=
  h.map fun a b e => by
    funext i
    change (palette w a).contains i = (palette w b).contains i
    rw [e]

theorem fixed_of_phases (h : Down p.v g) (H : Stable p g (colours w) n) :
    Stable p g (fixed w) n :=
  (fixed_iff h n).mp ((colours_iff h n).mpr H).forced

theorem full (h : Down p.v g) (disp : scale g d = p.v) :
    Stable p g id d :=
  (visits_iff p h d).mp (whole p h disp (Nat.dvd_refl d))

theorem least_of_counts {i j k : Nat} (h : Down p.v g)
    (counts : ∀ n, Stable p g id n ↔ i ∣ n)
    (phases : ∀ n, Stable p g (colours w) n ↔ j ∣ n)
    (sites : ∀ n, Stable p g (fixed w) n ↔ k ∣ n) : Periods w g i j k :=
  ⟨fun n => (visits_iff p h n).trans (counts n),
   fun n => (colours_iff h n).trans (phases n),
   fun n => (fixed_iff h n).trans (sites n)⟩

theorem full_from_sites (h : Down p.v g) (disp : scale g d = p.v)
    (least : ∀ n, Stable p g (fixed w) n ↔ d ∣ n) : Periods w g d d d :=
  equal_levels h (fun _ => whole p h disp)
    (fun n ok => (least n).mp ((fixed_iff h n).mp ok))

theorem all_from_one (h : Down p.v g) (one : Stable p g id 1) : Periods w g 1 1 1 :=
  equal_levels h (fun n _ => (visits_iff p h n).mpr (by have v := one.multiple n; rw [Nat.one_mul] at v; exact v))
    (fun n _ => Nat.one_dvd n)

theorem key_block {z a : TurmiteLean.Highways.Frontier.Packed}
    {b : TurmiteLean.Highways.Frontier.Zone} {N P : Nat}
    (hit : b.Entry a (TurmiteLean.Highways.orbit b.word N)) (ok : b.replay P a = some z) :
    departures b P a = (List.range P).map fun i => pos (ant b) blank (N+i) := by
  have eq := TurmiteLean.Highways.Frontier.run_orbit b.word 0 N
  rw [Nat.zero_add] at eq
  rw [← eq] at hit
  exact actual_block hit ok

theorem positions {w : TurmiteLean.Highways.Word} {T p : Nat} {xs : List Cell}
    (h : LastFailure.Path w T p xs) :
    xs = (List.range p).map fun i => pos (PowerTransfer.word w) blank (T+i) := by
  have link (i : Nat) :
      TurmiteLean.Highways.Frontier.runFrom w TurmiteLean.Highways.blank i =
      TurmiteLean.Highways.orbit w i := by
    have e := TurmiteLean.Highways.Frontier.run_orbit w 0 i
    rw [Nat.zero_add] at e
    exact e
  apply List.ext_getElem
  · simp only [h.1,List.length_map,List.length_range]
  intro i hi _
  rw [List.getElem_map,List.getElem_range,h.2]
  exact (congrArg TurmiteLean.Highways.State.cell (link _)).symm.trans
    (physical w TurmiteLean.Highways.blank _).symm

end AtlasFrontier.Short1600.Spatial
