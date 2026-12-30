import LastFailure.Schedule

/-! Compare rectangles of the same lag at *different* starts, using only
the areas in which their one-block departure hulls differ. No diagonal
or extremal-site hypothesis is needed. -/
namespace AtlasFrontier.LastFailure.GapReturn
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false

variable {w : Word} {T S A C p : Nat} {d z : Cell} {U V W : Panel}

def Agrees (w : Word) (T p : Nat) (d z : Cell) : Prop :=
  ∀ j : Nat, (orbit w (T+p)).symbols (shift d (j+1) z) =
    (orbit w T).symbols (shift d j z)

/-- One fixed entrance field serves *every* start on the translating tail. -/
theorem rays (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    (lo : T ≤ S) (h : Hull w S p V) :
    Good w S p d ↔ ∀ z, V.Inside z → Agrees w T p d z := by
  constructor
  · rintro ⟨B,r⟩ z hz j
    rw [← next_shift]
    exact Classical.byContradiction fun bad =>
      r.excludes_conflict tr bad lo z j rfl (h.minimal _ (panel_closed B) r.inside z hz)
  intro ok
  have fwd (z : Cell) (hz : Sweep V d z) (n : Nat) : Sweep V d (shift d n z) := by
    obtain ⟨x,j,hx,rfl⟩ := hz
    exact ⟨_,n+j,hx,add_shift _ _ _ _⟩
  refine ⟨V,of_region hp hd fwd
    ⟨congrArg Reading.cell (tr S lo),congrArg Reading.heading (tr S lo),?_⟩
    (fun x hx => ⟨x,0,hx,by simp⟩) h.cover⟩
  rintro _ ⟨x,j,hx,rfl⟩
  apply agreement tr _ _ lo
  rw [next_shift]
  exact ok x hx j

/-- No departure in the first block reads any copy of this site.
There is no condition on its colour. -/
def Unread (w : Word) (T p : Nat) (d z : Cell) : Prop :=
  ∀ i, i < p → ∀ j, (orbit w (T+i)).cell ≠ shift d j z

def Clear (w : Word) (T : Nat) (d z : Cell) : Prop :=
  ∀ j, (orbit w T).symbols (shift d j z) = 0

theorem clear_iff (hd : d ≠ (0,0)) (unread : Unread w T p d z) :
    Agrees w T p d z ↔ Clear w T d z := by
  have fixed (j i : Nat) (hi : i ≤ p) :
      (orbit w (T+i)).symbols (shift d j z) = (orbit w T).symbols (shift d j z) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have ne := Ne.symm (unread i hi j)
      rw [Nat.add_succ,orbit,step]
      simpa only [ne,ite_false] using ih (by omega)
  unfold Agrees
  simp only [fixed _ p (Nat.le_refl _)]
  constructor
  · intro same
    have all (k : Nat) :
        (orbit w T).symbols (shift d k z) = (orbit w T).symbols z := by
      induction k with
      | zero => simp
      | succ i ih => exact (same i).trans ih
    obtain ⟨M,h⟩ := eventually_zero w T hd z
    exact fun j => (all j).trans ((all M).symm.trans (h M (Nat.le_refl _)))
  · exact fun clear j => (clear (j+1)).trans (clear j).symm

/-- Two successful windows cover the target box except for D.
Every uncovered ray is tested for blankness, without any global inventory.
Neither window needs to be earlier than the target. -/
theorem uncovered (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    (a : T ≤ A) (s : T ≤ S) (c : T ≤ C)
    (hu : Hull w A p U) (hv : Hull w S p V) (hw : Hull w C p W)
    (left : Good w A p d) (right : Good w C p d)
    (D : Cell → Prop) (part : ∀ z, D z → V.Inside z ∧ Unread w T p d z)
    (cover : ∀ z, V.Inside z → U.Inside z ∨ W.Inside z ∨ D z) :
    Good w S p d ↔ ∀ z, D z → Clear w T d z := by
  rw [rays tr hp hd s hv]
  constructor
  · exact fun pass z hz => (clear_iff hd (part z hz).2).mp (pass z (part z hz).1)
  intro absent z hz
  rcases cover z hz with l|r|miss
  · exact (rays tr hp hd a hu).mp left z l
  · exact (rays tr hp hd c hw).mp right z r
  · exact (clear_iff hd (part z miss).2).mpr (absent z miss)

/-- One success exactly one lag later excludes every positive copy.
Only the initial value remains to be checked. -/
theorem direct (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    (lo : T ≤ S) (h : Hull w S p V) (inside : V.Inside z)
    (unread : Unread w T p d z) (later : Good w (S+p) p d) :
    Clear w T d z ↔ (orbit w T).symbols z = 0 := by
  refine ⟨fun c => by simpa using c 0,?_⟩
  obtain ⟨B,r⟩ := later
  have mem : B.Inside (shift d 1 z) := by
    apply h.minimal (fun x => B.Inside (shift d 1 x)) _ _ z inside
    · intro a b c e x ha hb hc he hx
      simp only [Between,Panel.Inside,shift] at *
      omega
    intro i hi
    have eq := congrArg Reading.cell (tr (S+i) (by omega))
    change (orbit w (S+i+p)).cell = shift d 1 (orbit w (S+i)).cell at eq
    rw [← eq,Nat.add_right_comm]
    exact r.inside i hi
  have matchRay : Agrees w T p d (shift d 1 z) := by
    intro j
    rw [← next_shift]
    exact Classical.byContradiction fun bad =>
      r.excludes_conflict tr bad (by omega) _ j rfl mem
  have clear : Clear w T d (shift d 1 z) := by
    apply (clear_iff hd _).mp matchRay
    intro i hi j
    rw [add_shift]
    exact unread i hi _
  intro zero j
  cases j with
  | zero => simpa
  | succ i => simpa only [add_shift] using clear i

end AtlasFrontier.LastFailure.GapReturn
