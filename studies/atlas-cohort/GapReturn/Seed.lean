import LastFailure.Seed
import GapTypes.Edges

/-! A single mark beyond the LLR path. First lift the rectangle-to-observation
implication to an arbitrary initial state. Then remove the mark exactly when
its location is outside the rectangle sweep. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false

/-- McNamara's implication for a run with an arbitrary initial board.
The argument follows Rectangle.propagate_all and Rectangle.readings. -/
theorem Test.readings {w : Word} {f : Nat → State} {T p : Nat} {v : Cell} {W : Panel}
    (r : Test f T p v W) (steps : ∀ t, f (t+1) = step w (f t)) (t : Nat) (ht : T ≤ t) :
    (f (t+p)).observe = translate v 1 (f t).observe := by
  have run (j : Nat) : runFrom w (f T) j = f (T+j) := by
    induction j with
    | zero => rfl
    | succ i ih => rw [runFrom,ih,Nat.add_succ,steps]
  let R := Sweep W v
  have inside (j) (hj : j < p) : R (runFrom w (f T) j).cell := by
    rw [run]
    exact ⟨_,0,r.inside j hj,(shift_zero _ _).symm⟩
  have closed (c) (hc : R c) : R (shift v 1 c) := by
    obtain ⟨z,k,hz,rfl⟩ := hc
    exact ⟨z,k+1,hz,next_shift _ _ _⟩
  have fixed (z) (hz : ¬ W.Inside z) (j) (hj : j ≤ p) :
      (f (T+j)).symbols z = (f T).symbols z := by
    induction j with
    | zero => rfl
    | succ i ih =>
      have ne : z ≠ (f (T+i)).cell := fun h => hz (h.symm ▸ r.inside i hj)
      rw [Nat.add_succ,steps,step]
      simpa only [ne,ite_false] using ih (by omega)
  have reset : Matches R v 1 (runFrom w (f T) p) (f T) := by
    rw [run]
    refine ⟨r.cell,r.heading,?_⟩
    rintro _ ⟨z,k,hz,rfl⟩
    by_cases h : W.Inside (shift v 1 (shift v k z))
    · exact r.overlap _ (adjacent k hz h) h
    rw [fixed _ h p (by omega),next_shift]
    rw [next_shift] at h
    rw [r.ahead z hz _ h]
    by_cases prev : W.Inside (shift v k z)
    · exact (r.leading _ prev (by rw [next_shift];exact h)).symm
    · exact (r.ahead _ hz k prev).symm
  have base : Matches R v 0 (f T) (f T) := ⟨by simp,rfl,fun _ _ => by simp⟩
  let j := (t-T)%p
  let k := (t-T)/p
  have hj : j < p := Nat.mod_lt _ r.positive
  have h (i : Nat) : (f (T+(p*i+j))).observe = translate v i (f (T+j)).observe := by
    rw [← run,← run]
    exact matches_observe (propagate base closed inside reset i j (Nat.le_of_lt hj)) (inside j hj)
  have decomp : t = T+(p*k+j) := by
    have := Nat.mod_add_div (t-T) p
    unfold j k
    omega
  rw [decomp,show T+(p*k+j)+p = T+(p*(k+1)+j) by rw [Nat.mul_succ];omega,h,h]
  simp [translate,next_shift]

theorem unpaint {w : Word} {T p : Nat} {d z : Cell} {W : Panel}
    (r : Test (fun t => paint z (orbit w t)) T p d W) (miss : ¬ Sweep W d z) :
    Rectangle w T p d W := by
  have ne (x) (h : W.Inside x) (k) : shift d k x ≠ z :=
    fun e => miss ⟨x,k,h,e.symm⟩
  have base (x) (h : W.Inside x) : x ≠ z := by simpa using ne x h 0
  refine ⟨r.positive,r.moves,r.inside,r.cell,r.heading,?_,?_,?_⟩
  · intro x h g
    simpa only [paint,ne x h 1,base x h,ite_false] using r.overlap x h g
  · intro x h g
    simpa only [paint,base x h,ite_false] using r.leading x h g
  · intro x h k g
    simpa only [paint,ne x h k,ite_false] using r.ahead x h k g

namespace GapReturn
open FinalR.LLR
set_option maxRecDepth 8192
set_option maxHeartbeats 6400000

def ink (n : Nat) : Cell := (-1-(n:Int),-2)
def seeded (n : Nat) := runFrom band.word (paint (ink n) blank)
def axis : Diagonal := ⟨false,false,1,-2,1,0,false,0,0⟩

theorem zone (t : Nat) (ht : 39 ≤ t) :
    axis.Q (track t).cell ∧ ¬ axis.idle (track t).cell := by
  let i := (t-39)%18
  let k := (t-39)/18
  have hi : i < 18 := Nat.mod_lt _ (by decide)
  have e : t = 39+i+18*k := by
    have := Nat.mod_add_div (t-39) 18
    unfold i k; omega
  have inside : ∀ z ∈ Single.path, axis.Q z ∧ ¬ axis.idle z := by
    have ok : (Single.path.all fun z => decide (axis.Q z ∧ ¬ axis.idle z)) = true :=
      by decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using ok
  have hi' : i < Single.path.length := by rw [Single.walk.1]; exact hi
  have a := inside _ (List.getElem_mem hi')
  rw [Single.walk.2] at a
  have same : (track (39+i+18*k)).cell = shift axis.d k (track (39+i)).cell :=
    congrArg Reading.cell (repeat_observe clock.events (39+i) (by omega) k)
  rw [e,same,Diagonal.line]
  exact ⟨axis.forward (by decide) a.1 _,a.2⟩

theorem untouched {z : Cell} (west : z.1 < -1) (off : axis.idle z) (t : Nat) :
    (track t).cell ≠ z := by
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
      simp [Prod.ext_iff]; omega
  exact fun e => (zone t (by omega)).2 (e.symm ▸ off)

theorem clean {z : Cell} (west : z.1 < -1) (off : axis.idle z) (t : Nat) :
    (track t).symbols z = 0 := by
  induction t with
  | zero => rfl
  | succ i ih =>
    have h := Ne.symm (untouched west off i)
    simp only [track,orbit,step] at h ih ⊢
    rw [ite_eq_right h,ih]

variable {n m T q : Nat} {v : Cell} {W : Panel}

theorem idle (hn : 3 ≤ n) : axis.idle (ink n) := by
  simp [axis,ink,Diagonal.idle,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy]
  omega

theorem avoid (hn : 3 ≤ n) (t : Nat) : (track t).cell ≠ ink n :=
  untouched (by simp [ink];omega) (idle hn) t

theorem state (hn : 3 ≤ n) (t : Nat) : seeded n t = paint (ink n) (track t) := by
  induction t with
  | zero => rfl
  | succ i ih =>
    change step band.word (seeded n i) = paint (ink n) (step band.word (track i))
    rw [ih,paint_step _ (avoid hn i)]

theorem unchanged (hn : 3 ≤ n) (t : Nat) :
    (seeded n t).observe = (track t).observe := by
  rw [state hn]
  simp [State.observe,State.read,paint,avoid hn t]

theorem lags (hn : 3 ≤ n) (r : Test (seeded n) T q v W) :
    Allowed 18 (-1,-1) q v := by
  refine ((clock.event_lags (T := T) r.positive).mp ?_).2
  intro t ht
  simpa only [unchanged hn] using r.readings (w := band.word) (fun _ => rfl) t ht

theorem remove (hn : 3 ≤ n) (hm : 0 < m) :
    Test (seeded n) T q (scale axis.d m) W ↔
      Rectangle band.word T q (scale axis.d m) W ∧ ¬ Sweep W (scale axis.d m) (ink n) := by
  rw [show seeded n = (fun t => paint (ink n) (orbit band.word t)) from funext (state hn)]
  refine ⟨fun r => ?_,fun h => transfer h.1 h.2⟩
  have miss : ¬ Sweep W (scale axis.d m) (ink n) := by
    apply r.avoids (by simp [paint])
    rw [Diagonal.scaled,Nat.one_mul]
    have west : (shift axis.d m (ink n)).1 < -1 := by
      simp [shift,ink,axis,Diagonal.d,Diagonal.sx];omega
    have ne : shift axis.d m (ink n) ≠ ink n := by
      simp [shift,ink,axis,Diagonal.d,Diagonal.sx,Diagonal.sy,Prod.ext_iff];omega
    simp only [paint,ne,ite_false]
    exact clean west (by rw [Diagonal.line]; exact idle hn) _
  exact ⟨unpaint r miss,miss⟩

end GapReturn
end AtlasFrontier.LastFailure
