import LastFailure.Profiles

/-! Reference algorithm. No hulls, last-hit candidates, or bounds on the
number of periods are inputs. The compressed profile verifier is a faster
alternative when many consecutive starts share a panel. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Replay
set_option autoImplicit false
variable {w : Word} {T p : Nat} {d : Cell} {xs : List Cell}

def box (xs : List Cell) : Panel :=
  let X := xs.map Prod.fst
  let Y := xs.map Prod.snd
  if hx : X ≠ [] then
    if hy : Y ≠ [] then
      ⟨X.min hx,Y.min hy,(X.max hx+1-X.min hx).toNat,(Y.max hy+1-Y.min hy).toNat⟩
    else ⟨0,0,0,0⟩
  else ⟨0,0,0,0⟩

theorem box_sound (hp : 0 < p) (walk : Path w T p xs) : Hull w T p (box xs) := by
  have ne : xs ≠ [] := by intro e; have := walk.1; simp [e] at this; omega
  have hx : xs.map Prod.fst ≠ [] := by simpa
  have hy : xs.map Prod.snd ≠ [] := by simpa
  simp only [box,dite_eq_left hx,dite_eq_left hy]
  constructor
  · intro i hi
    have lt : i < xs.length := by rw [walk.1]; exact hi
    have x := List.mem_map_of_mem (f := @Prod.fst Int Int) (List.getElem_mem lt)
    have y := List.mem_map_of_mem (f := @Prod.snd Int Int) (List.getElem_mem lt)
    have := List.min_le_of_mem x
    have := List.le_max_of_mem x
    have := List.min_le_of_mem y
    have := List.le_max_of_mem y
    rw [← walk.2 i lt]
    simp only [Panel.Inside]
    omega
  intro R closed active z hz
  have inside (x : Cell) (h : x ∈ xs) : R x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    rw [walk.2]
    exact active _ (by rw [← walk.1];exact hi)
  obtain ⟨a,ha,eq1⟩ := List.mem_map.mp (List.min_mem hx)
  obtain ⟨b,hb,eq2⟩ := List.mem_map.mp (List.max_mem hx)
  obtain ⟨c,hc,eq3⟩ := List.mem_map.mp (List.min_mem hy)
  obtain ⟨e,he,eq4⟩ := List.mem_map.mp (List.max_mem hy)
  apply closed _ _ _ _ z (inside _ ha) (inside _ hb) (inside _ hc) (inside _ he)
  unfold Between
  simp only [Panel.Inside] at hz
  omega

def table (p : Nat) (d : Cell) (D xs : List Cell) : List Row :=
  let twice := xs ++ xs.map (shift d 1)
  (List.range p).map fun i => ⟨i,i+1,height D (box (slice twice i (i+p))) d⟩

theorem table_sound {D : List Cell} (tr : Translation.Events w d p T)
    (hp : 0 < p) (hd : d ≠ (0,0)) (walk : Path w T p xs)
    (inv : ∀ B, Inventory w T p d B D) : Correct w T p d (table p d D xs) := by
  have path := walk.twice tr
  constructor
  · exact hp
  · intro i hi
    exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,Nat.le_refl _,Nat.lt_succ_self _⟩
  intro a m
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp m
  have hi := List.mem_range.mp mem
  refine ⟨Nat.lt_succ_self _,hi,?_⟩
  intro j lo up k
  change i ≤ j at lo
  change j < i+1 at up
  rw [show j = i by omega]
  have span : Path w (T+i) p (slice (xs ++ xs.map (shift d 1)) i (i+p)) := by
    refine ⟨?_,?_⟩
    · simp only [slice,List.length_take,List.length_drop,path.1]; omega
    intro r hr
    simp only [slice,List.getElem_take,List.getElem_drop,path.2,Nat.add_assoc]
  exact cycle tr hp hd (inv _) (box_sound hp span) (fun _ h => h) k

def differences (A C : List Cell) (a c : Cell → Nat) (d : Cell) : List Cell :=
  (A ++ C.map (back d 1)).filter fun z => decide (c (shift d 1 z) ≠ a z)

private theorem complete {A C : List Cell} (a : Cell → Nat) (c : Cell → Nat)
    (ha : ∀ z, z ∉ A → a z = 0) (hc : ∀ z, z ∉ C → c z = 0) (d z : Cell) :
    z ∈ differences A C a c d ↔ c (shift d 1 z) ≠ a z := by
  simp only [differences,List.mem_filter,decide_eq_true_eq,List.mem_append]
  refine ⟨And.right,fun bad => ⟨?_,bad⟩⟩
  by_cases mem : z ∈ A
  · exact Or.inl mem
  by_cases later : shift d 1 z ∈ C
  · exact Or.inr (List.mem_map.mpr ⟨_,later,back_shift _ _ _⟩)
  exact False.elim (bad ((hc _ later).trans (ha _ mem).symm))

def cells (w : Word) (T p : Nat) := (List.range p).map fun i => (orbit w (T+i)).cell

private theorem history (w : Word) (t : Nat) (z : Cell) (off : z ∉ cells w 0 t) :
    (orbit w t).symbols z = 0 := by
  induction t with
  | zero => rfl
  | succ i ih =>
    have ne : z ≠ (orbit w i).cell := by
      intro eq; exact off (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),by simpa using eq.symm⟩)
    have prior : z ∉ cells w 0 i := by
      simp [cells,List.range_succ] at off
      simpa [cells] using off.1
    rw [orbit,step]
    simp only [ne,ite_false,ih prior]

/-- Total from-blank implementation. Its meaning requires the given
observation law. For long prehistories prefer the snapshot version below. -/
def solve (w : Word) (T p : Nat) (d : Cell) :=
  table p d (differences (cells w 0 T) (cells w 0 (T+p))
    (orbit w T).symbols (orbit w (T+p)).symbols d) (cells w T p)

theorem solve_correct (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0)) :
    Correct w T p d (solve w T p d) := by
  apply table_sound tr hp hd
  · exact ⟨by simp [cells],fun i h => by simp [cells]⟩
  intro B z _
  exact complete _ _ (history w T) (history w (T+p)) d z

def fromCheckpoints (r : Window) (bits : Nat) (a c : Snapshot) (p : Nat)
    (d : Cell) (xs : List Cell) :=
  let f := r.frame bits
  table p d (differences r.box.cells r.box.cells (f.read a.board) (f.read c.board) d) xs

theorem checkpoints_correct {b : Zone} {r : Window} {bits : Nat} {a c : Snapshot}
    (tr : Translation.Events b.word d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    (start : (r.frame bits).Segment (ant b) initial a T)
    (stop : (r.frame bits).Segment (ant b) initial c (T+p))
    (walk : Path b.word T p xs) : Correct b.word T p d (fromCheckpoints r bits a c p d xs) := by
  apply table_sound tr hp hd walk
  intro B z _
  rw [(Comparison.state_at start).2.2,(Comparison.state_at stop).2.2]
  have zero (v : Nat) (x : Cell) (h : x ∉ r.box.cells) : (r.frame bits).read v x = 0 :=
    ite_eq_right (fun mem => h (r.box.covers mem))
  exact complete _ _ (zero _) (zero _) _ _

theorem Correct.none_iff {rows : List Row} (h : Correct w T p d rows) :
    lastFailed T p rows = none ↔ ∀ n, Good w (T+n) p d := by
  have iff := h.permanent 0
  simp only [Nat.zero_le,forall_const] at iff
  rw [iff]
  unfold lastFailed
  split <;> simp_all

end AtlasFrontier.LastFailure
