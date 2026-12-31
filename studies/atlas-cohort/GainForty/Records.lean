import TurmiteInterop.GuardedReplay

/-! A finite summary of every northwest quadrant visited by any prefix
of a path. Keep the first point and then a new record only when no
earlier point is at least as far north and west. The cutoff allows us to
restrict attention to the region where a guard matters. -/
namespace AtlasFrontier.GainForty.Records
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
set_option autoImplicit false

/-- A landing at the end of the prefix is not yet a departure. -/
def Hits (p : Nat → Cell) (n : Nat) (a : Cell) :=
  ∃ i, i < n ∧ (p i).1 ≤ a.1 ∧ a.2 ≤ (p i).2

abbrev Log := List (Nat × Cell)

def Reported (xs : Log) (n : Nat) (a : Cell) :=
  ∃ e ∈ xs, e.1 < n ∧ e.2.1 ≤ a.1 ∧ a.2 ≤ e.2.2

def Exact (p : Nat → Cell) (limit : Nat) (cut : Int) (xs : Log) :=
  ∀ n, n ≤ limit → ∀ a : Cell, a.1 ≤ cut → (Hits p n a ↔ Reported xs n a)

structure Cover (p : Nat → Cell) (limit : Nat) (cut : Int) (xs : Log) : Prop where
  occurs : ∀ e ∈ xs, p e.1 = e.2
  covers : ∀ i, i < limit → (p i).1 ≤ cut → Reported xs (i+1) (p i)

/-- Every listed record matters if no strictly earlier entry dominates it. -/
def Irredundant (limit : Nat) (cut : Int) (xs : Log) : Prop :=
  ∀ e ∈ xs, e.1 < limit ∧ e.2.1 ≤ cut ∧ ¬ Reported xs e.1 e.2

variable {p : Nat → Cell} {limit : Nat} {cut : Int} {xs : Log}

theorem Cover.exact_log (h : Cover p limit cut xs) : Exact p limit cut xs := by
  intro n hn a ha
  constructor
  · rintro ⟨i,hi,x,y⟩
    obtain ⟨e,mem,le,left,up⟩ := h.covers i (by omega) (by omega)
    exact ⟨e,mem,by omega,by omega,by omega⟩
  rintro ⟨e,mem,lt,x,y⟩
  exact ⟨e.1,lt,by rw [h.occurs _ mem];exact x,by rw [h.occurs _ mem];exact y⟩

/-- Even a proposed list of artificial points, if exact for all prefixes
and quadrants in range, must contain each genuine first record. -/
theorem Cover.necessary (h : Cover p limit cut xs) (first : Irredundant limit cut xs)
    {ys : Log} (alt : Exact p limit cut ys) : xs ⊆ ys := by
  intro e mem
  obtain ⟨lt,west,fresh⟩ := first e mem
  have prev : ¬ Hits p e.1 e.2 := fun t => fresh ((h.exact_log e.1 (by omega) e.2 west).mp t)
  have hit : Hits p (e.1+1) e.2 := by
    refine ⟨e.1,by omega,?_⟩
    rw [h.occurs e mem]
    exact ⟨Int.le_refl _,Int.le_refl _⟩
  obtain ⟨f,hf,time,x,y⟩ := (alt _ (by omega) _ west).mp hit
  have check : Hits p (f.1+1) f.2 :=
    (alt (f.1+1) (by omega) f.2 (by omega)).mpr
      ⟨f,hf,by omega,Int.le_refl _,Int.le_refl _⟩
  obtain ⟨j,le,u,v⟩ := check
  have same : j = e.1 := by
    apply Classical.byContradiction
    intro diff
    exact prev ⟨j,by omega,by omega,by omega⟩
  rw [same,h.occurs e mem] at u v
  have eq : f = e := Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  exact eq ▸ hf

/-- Move a departure certificate from blank to any other verified
representation at the same time, including a larger frame. -/
theorem transfer {w : Word} {f g : Replay.Frame} {a b : Snapshot} {n : Nat}
    {allow : Cell → Bool} (h : Guarded allow f w initial a n)
    (other : Segment g w initial b n) : Guarded allow g w initial b n := by
  refine ⟨other,?_⟩
  rw [SparseReplay.start]
  exact h.from_blank.2

end AtlasFrontier.GainForty.Records
