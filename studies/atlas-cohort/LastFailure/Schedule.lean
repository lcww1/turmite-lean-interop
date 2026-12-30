import LastFailure.Rays

/-! On a translating observation tail, one threshold per residue
decides every start. Adjacent residues can share one calculation. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
variable {w : Word} {T p r : Nat} {d : Cell} {U W B : Panel} {D : List Cell}

/-- A single large panel B can enclose all the first-period hulls.
Only conflicts on its forward translates need to be listed. -/
def Inventory (w : Word) (T p : Nat) (d : Cell) (B : Panel) (D : List Cell) : Prop :=
  ∀ z, Sweep B d z → (z ∈ D ↔ (orbit w (T+p)).symbols (shift d 1 z) ≠ (orbit w T).symbols z)

def Good (w : Word) (S p : Nat) (d : Cell) := ∃ W, Rectangle w S p d W

private theorem back_closed (W : Panel) (d : Cell) (k : Nat) :
    BoxClosed (fun z => W.Inside (back d k z)) := by
  intro a b c e z ha hb hc he hz
  simp only [Between,Panel.Inside,back] at *
  omega

/-- For each residue, the bad cycles are exactly a finite initial segment. -/
theorem cycle (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    (inv : Inventory w T p d B D) (h : Hull w (T+r) p W)
    (sub : ∀ x, W.Inside x → B.Inside x) (k : Nat) :
    Good w (T+r+p*k) p d ↔ height D W d ≤ k := by
  have step (i : Nat) : (orbit w (T+r+p*k+i)).cell =
      shift d k (orbit w (T+r+i)).cell := by
    rw [Nat.add_right_comm]
    exact congrArg Reading.cell (repeat_observe tr _ (by omega) k)
  constructor
  · rintro ⟨V,v⟩
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨z,mem,j,le,hit⟩ := (height_spec hd D k).mp lt
    have bad := (inv z ⟨_,j,sub _ hit,(shift_back _ _ _).symm⟩).mp mem
    have closed : BoxClosed (fun x => V.Inside (shift d k x)) := by
      intro a b c e x ha hb hc he hx
      simp only [Between,Panel.Inside,shift] at *
      omega
    have part := h.minimal _ closed (fun i hi => by rw [← step];exact v.inside i hi) _ hit
    apply v.excludes_conflict tr bad (by omega) _ (j-k) _ part
    rw [add_shift,Nat.sub_add_cancel le,shift_back]
  · intro enough
    obtain ⟨V,v⟩ := hull_exists w (T+r+p*k) hp
    let R := fun z => ∃ j, k ≤ j ∧ W.Inside (back d j z)
    have forward (z) (hz : R z) (n : Nat) : R (shift d n z) := by
      obtain ⟨j,le,hit⟩ := hz
      refine ⟨n+j,by omega,?_⟩
      rw [show shift d n z = shift d (n+j) (back d j z) by rw [← add_shift,shift_back],back_shift]
      exact hit
    have pose := tr (T+r+p*k) (by omega)
    refine ⟨V,of_region hp hd forward
      ⟨congrArg Reading.cell pose,congrArg Reading.heading pose,?_⟩ ?_ v.cover⟩
    · rintro z ⟨j,le,hit⟩
      apply agreement tr _ _ (by omega)
      apply Classical.byContradiction
      intro bad
      have mem := (inv z ⟨_,j,sub _ hit,(shift_back _ _ _).symm⟩).mpr bad
      exact Nat.not_lt_of_le enough ((height_spec hd D k).mpr ⟨z,mem,j,le,hit⟩)
    · intro z hz
      refine ⟨k,Nat.le_refl _,v.minimal _ (back_closed W d k) ?_ z hz⟩
      intro i hi
      rw [step,back_shift]
      exact h.cover i hi

structure Row where
  lo : Nat
  stop : Nat
  cycles : Nat
  deriving Repr, DecidableEq

def Row.bound (a : Row) (p : Nat) : Nat :=
  if a.cycles = 0 then 0 else a.stop+p*(a.cycles-1)

def cutoff (p : Nat) (rows : List Row) := peak (fun a => a.bound p) rows

/-- Absolute last failure on the specified tail. No sentinel clock. -/
def lastFailed (T p : Nat) (rows : List Row) : Option Nat :=
  match cutoff p rows with
  | 0 => none
  | i+1 => some (T+i)

def accepts (p : Nat) (rows : List Row) (n : Nat) : Bool :=
  rows.any fun a => decide (a.lo ≤ n%p ∧ n%p < a.stop ∧ a.cycles ≤ n/p)

structure Correct (w : Word) (T p : Nat) (d : Cell) (rows : List Row) : Prop where
  positive : 0 < p
  cover : ∀ i, i < p → ∃ a ∈ rows, a.lo ≤ i ∧ i < a.stop
  valid : ∀ a ∈ rows, a.lo < a.stop ∧ a.stop ≤ p ∧
    ∀ i, a.lo ≤ i → i < a.stop → ∀ k, Good w (T+i+p*k) p d ↔ a.cycles ≤ k

namespace Correct
variable {rows : List Row} (h : Correct w T p d rows)
include h

theorem query (n : Nat) : Good w (T+n) p d ↔ accepts p rows n = true := by
  have e : T+n%p+p*(n/p) = T+n := by rw [Nat.add_assoc,Nat.mod_add_div]
  simp only [accepts,List.any_eq_true,decide_eq_true_eq]
  constructor
  · intro good
    obtain ⟨a,m,lo,hi⟩ := h.cover _ (Nat.mod_lt n h.positive)
    exact ⟨a,m,lo,hi,((h.valid a m).2.2 _ lo hi _).mp (e.symm ▸ good)⟩
  · rintro ⟨a,m,lo,hi,ok⟩
    rw [← e]
    exact ((h.valid a m).2.2 _ lo hi _).mpr ok

theorem permanent (n : Nat) :
    (∀ s, n ≤ s → Good w (T+s) p d) ↔ cutoff p rows ≤ n := by
  constructor
  · intro all
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨a,m,b⟩ := (peak_spec _ rows n).mp lt
    obtain ⟨pos,_,ok⟩ := h.valid a m
    change n < a.bound p at b
    unfold Row.bound at b
    split at b
    · omega
    have e := (ok (a.stop-1) (by omega) (by omega) (a.cycles-1)).mp
    have le := e (by rw [Nat.add_assoc]; apply all; omega)
    omega
  intro le s ns
  obtain ⟨a,m,lo,hi⟩ := h.cover _ (Nat.mod_lt s h.positive)
  have eq : T+s%p+p*(s/p) = T+s := by rw [Nat.add_assoc,Nat.mod_add_div]
  rw [← eq,(h.valid a m).2.2 _ lo hi]
  apply Classical.byContradiction
  intro bad
  have mul := Nat.mul_le_mul_left p (show s/p ≤ a.cycles-1 by omega)
  have id := Nat.mod_add_div s p
  apply Nat.not_lt_of_le le
  apply (peak_spec _ rows n).mpr
  refine ⟨a,m,?_⟩
  change n < a.bound p
  rw [Row.bound,ite_eq_right (show a.cycles ≠ 0 from fun h => bad (h ▸ Nat.zero_le _))]
  omega

theorem last (n : Nat) :
    lastFailed T p rows = some (T+n) ↔
    ¬ Good w (T+n) p d ∧ ∀ s, n < s → Good w (T+s) p d := by
  have a := h.permanent n
  have b := h.permanent (n+1)
  have c : (∀ s, n ≤ s → Good w (T+s) p d) ↔
      Good w (T+n) p d ∧ ∀ s, n < s → Good w (T+s) p d := by
    constructor
    · exact fun h => ⟨h _ (by omega),fun _ lt => h _ (by omega)⟩
    rintro ⟨yes,after⟩ s hs
    rcases Nat.eq_or_lt_of_le hs with rfl|lt
    · exact yes
    · exact after _ lt
  rw [c] at a
  change (∀ s, n < s → Good w (T+s) p d) ↔ _ at b
  rw [b] at a ⊢
  have equiv : ¬ Good w (T+n) p d ∧ cutoff p rows ≤ n+1 ↔ cutoff p rows = n+1 := by
    constructor
    · rintro ⟨no,le⟩
      have : ¬ cutoff p rows ≤ n := fun l => no (a.mpr l).1
      omega
    intro e
    exact ⟨fun yes => Nat.not_succ_le_self n (by have := a.mp ⟨yes,by omega⟩; omega),by omega⟩
  rw [equiv]
  unfold lastFailed
  split <;> simp <;> omega

end Correct
end AtlasFrontier.LastFailure
