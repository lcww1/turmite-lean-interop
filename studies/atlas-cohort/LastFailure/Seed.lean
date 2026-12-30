import LastFailure.Examples

/-! One off-path mark can change the rectangle test, even if the ant
reads exactly the same phases forever. Start from the actual initial pose,
at time zero. No pre-existing highway is assumed for the seeded walk. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false

/-- The same full rectangle conditions on an arbitrary state stream. -/
structure Test (f : Nat → State) (T p : Nat) (v : Cell) (W : Panel) : Prop where
  positive : 0 < p
  moves : v ≠ (0,0)
  inside : ∀ j, j < p → W.Inside (f (T+j)).cell
  cell : (f (T+p)).cell = shift v 1 (f T).cell
  heading : (f (T+p)).heading = (f T).heading
  overlap : ∀ z, W.Inside z → W.Inside (shift v 1 z) →
    (f (T+p)).symbols (shift v 1 z) = (f T).symbols z
  leading : ∀ z, W.Inside z → ¬ W.Inside (shift v 1 z) → (f T).symbols z = 0
  ahead : ∀ z, W.Inside z → ∀ k, ¬ W.Inside (shift v k z) →
    (f T).symbols (shift v k z) = 0

theorem test_blank {w : Word} {T p : Nat} {d : Cell} {W : Panel} :
    Test (orbit w) T p d W ↔ Rectangle w T p d W :=
  ⟨fun x => ⟨x.positive,x.moves,x.inside,x.cell,x.heading,x.overlap,x.leading,x.ahead⟩,
   fun x => ⟨x.positive,x.moves,x.inside,x.cell,x.heading,x.overlap,x.leading,x.ahead⟩⟩

def paint (z : Cell) (s : State) : State :=
  {s with symbols := fun x => if x = z then 1 else s.symbols x}

theorem paint_step {z : Cell} {s : State} (w : Word) (miss : s.cell ≠ z) :
    step w (paint z s) = paint z (step w s) := by
  have read : (paint z s).read = s.read := by simp [State.read,paint,miss]
  unfold step
  rw [read]
  simp only [paint]
  congr 1
  funext x
  by_cases h : x = s.cell
  · simp [h,miss]
  · simp [h]

/-- In a background walk the marked cell is never visited. On any
rectangle that avoids its entire ray obstruction, transfer is exact. -/
theorem transfer {w : Word} {T p : Nat} {d z : Cell} {W : Panel}
    (r : Rectangle w T p d W) (miss : ¬ Sweep W d z) :
    Test (fun t => paint z (orbit w t)) T p d W := by
  have ne (x) (h : W.Inside x) (k) : shift d k x ≠ z :=
    fun e => miss ⟨x,k,h,e.symm⟩
  have base (x) (h : W.Inside x) : x ≠ z := by simpa using ne x h 0
  refine ⟨r.positive,r.moves,r.inside,r.cell,r.heading,?_,?_,?_⟩
  · intro x h g
    simp only [paint,ne x h 1,base x h,ite_false,r.overlap x h g]
  · intro x h g
    simp only [paint,base x h,ite_false,r.leading x h g]
  · intro x h k g
    simp only [paint,ne x h k,ite_false,r.ahead x h k g]

/-- A nonblank mark with a blank translated partner cannot lie in the
sweep, even if a larger rectangle tries to absorb the mark. -/
theorem Test.avoids {f : Nat → State} {T p : Nat} {d z : Cell} {W : Panel}
    (r : Test f T p d W) (ink : (f T).symbols z ≠ 0)
    (zero : (f (T+p)).symbols (shift d 1 z) = 0) : ¬ Sweep W d z := by
  rintro ⟨x,k,h,rfl⟩
  by_cases now : W.Inside (shift d k x)
  · by_cases later : W.Inside (shift d 1 (shift d k x))
    · exact ink ((r.overlap _ now later).symm.trans zero)
    · exact ink (r.leading _ now later)
  exact ink (r.ahead x h k now)

namespace Seed
open FinalR.LLR
set_option maxRecDepth 8192
set_option maxHeartbeats 6400000

def dot (n : Nat) : Cell := (-1-(n:Int),-1-(n:Int))

def seeded (n : Nat) := runFrom band.word (paint (dot n) blank)

theorem untouched (n : Nat) (pos : 0 < n) (t : Nat) : (track t).cell ≠ dot n := by
  by_cases early : t < 39
  · have ok : ((List.range 39).all fun j =>
      match grid.run (ant band) j TurmiteInterop.Replay.initial with
      | none => false
      | some s => decide (-1 ≤ s.cell.1)) = true := by decide +kernel
    have hit := List.all_eq_true.mp ok t (List.mem_range.mpr early)
    cases h : grid.run (ant band) t TurmiteInterop.Replay.initial with
    | none => simp [h] at hit
    | some s =>
      simp [h] at hit
      rw [(Comparison.state_at (TurmiteInterop.Replay.Frame.run_sound h)).1]
      simp [dot,Prod.ext_iff]; omega
  let i := (t-39)%18
  let k := (t-39)/18
  have hi : i < 18 := Nat.mod_lt _ (by decide)
  have e : t = 39+i+18*k := by
    have := Nat.mod_add_div (t-39) 18
    unfold i k; omega
  have inside : ∀ z ∈ Single.path, z.2 < z.1 := by
    have ok : (Single.path.all fun z => decide (z.2 < z.1)) = true := by decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using ok
  have hi' : i < Single.path.length := by rw [Single.walk.1];exact hi
  have a := inside _ (List.getElem_mem hi')
  rw [Single.walk.2] at a
  have same : (track (39+i+18*k)).cell = shift (-1,-1) k (track (39+i)).cell :=
    congrArg Reading.cell (repeat_observe clock.events (39+i) (by omega) k)
  rw [e,same]
  simp [shift,dot,Prod.ext_iff,track] at *
  omega

theorem clean (n : Nat) (pos : 0 < n) (t : Nat) : (track t).symbols (dot n) = 0 := by
  induction t with
  | zero => rfl
  | succ i ih =>
    have h := Ne.symm (untouched n pos i)
    simp only [track,orbit,step,track] at h ih ⊢
    rw [ite_eq_right h,ih]

theorem state (n : Nat) (pos : 0 < n) (t : Nat) :
    seeded n t = paint (dot n) (track t) := by
  induction t with
  | zero => rfl
  | succ i ih =>
    change step band.word (seeded n i) = paint (dot n) (step band.word (track i))
    rw [ih,paint_step _ (untouched n pos i)]

theorem unchanged (n : Nat) (pos : 0 < n) (t : Nat) :
    (seeded n t).observe = (track t).observe := by
  rw [state n pos]
  simp [State.observe,State.read,paint,untouched n pos t]

end Seed
end AtlasFrontier.LastFailure
