import LastFailure.Schedule
import Twelve.Comparison
/-! Extract a period of departures and all relevant conflicts from two
segmented blank checkpoints. The finite search panel need only cover the
intersection of the forward sweep with the two shifted storage frames. -/

namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Replay
set_option autoImplicit false
variable {b : Zone} {f : Frame} {a c : Snapshot} {T p : Nat} {d : Cell}
    {B P : Panel} {xs : List Cell}

def inventory (f : Frame) (a c : Snapshot) (B P : Panel) (d : Cell) :=
  P.cells.filter fun z => decide (0 < contact B d z) &&
    decide (f.read c.board (shift d 1 z) ≠ f.read a.board z)

theorem inventory_sound
    (start : f.Segment (ant b) initial a T)
    (stop : f.Segment (ant b) initial c (T+p)) (hd : d ≠ (0,0))
    (covers : ∀ z, Sweep B d z →
      f.Inside z ∨ f.Inside (shift d 1 z) → P.Inside z) :
    Inventory b.word T p d B (inventory f a c B P d) := by
  intro z hz
  rw [(Comparison.state_at start).2.2,(Comparison.state_at stop).2.2]
  simp only [inventory,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨fun h => h.2.2,fun bad => ⟨P.covers (covers z hz ?_),?_,bad⟩⟩
  · by_cases here : f.Inside z
    · exact Or.inl here
    right
    apply Classical.byContradiction
    intro off
    exact bad ((ite_eq_right off).trans (ite_eq_right here).symm)
  · obtain ⟨x,k,inside,rfl⟩ := hz
    exact (contact_spec hd 0).mpr ⟨k,Nat.zero_le _,by rw [back_shift]; exact inside⟩

def trace (b : Zone) (f : Frame) : Nat → Snapshot → Option (List Cell)
  | 0, _ => some []
  | i+1, s => do
    let u ← f.advance (ant b) s
    return s.cell :: (← trace b f i u)

def Path (w : Word) (T p : Nat) (xs : List Cell) : Prop :=
  xs.length = p ∧ ∀ i (hi : i < xs.length), xs[i] = (orbit w (T+i)).cell

theorem trace_sound (start : f.Segment (ant b) initial a T)
    (ok : trace b f p a = some xs) : Path b.word T p xs := by
  induction p generalizing a T xs with
  | zero =>
    simp [trace] at ok
    subst xs
    simp [Path]
  | succ p ih =>
    cases one : f.advance (ant b) a with
    | none => simp [trace,one] at ok
    | some u =>
      cases rest : trace b f p u with
      | none => simp [trace,one,rest] at ok
      | some tail =>
        simp [trace,one,rest] at ok
        subst xs
        have leg : f.run (ant b) 1 a = some u := by simp [Frame.run,one]
        obtain ⟨len,body⟩ := ih (start.append (Frame.run_sound leg)) rest
        refine ⟨by simp [len],?_⟩
        intro i hi
        cases i with
        | zero => exact (Comparison.state_at start).1.symm
        | succ i =>
          rw [List.getElem_cons_succ,body,show T+1+i=T+i.succ by omega]

variable {w : Word} {D : List Cell}

theorem Path.twice (walk : Path w T p xs) (tr : Translation.Events w d p T) :
    Path w T (p+p) (xs ++ xs.map (shift d 1)) := by
  obtain ⟨len,body⟩ := walk
  refine ⟨by simp [len],?_⟩
  intro i hi
  simp only [List.length_append,List.length_map] at hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h,body]
  rw [List.getElem_append_right (by omega),List.getElem_map,body]
  rw [show T+i = T+(i-xs.length)+p by omega]
  exact (congrArg Reading.cell (tr _ (by omega))).symm

def single (x : Cell) : Panel := ⟨x.1,x.2,1,1⟩

/-- Also certify the observation translation when one is not already
available. Only the exact departure rays have to avoid conflicts. -/
theorem events (hp : 0 < p) (hd : d ≠ (0,0)) (walk : Path w T p xs)
    (inv : Inventory w T p d B D)
    (pose : (orbit w (T+p)).cell = shift d 1 (orbit w T).cell ∧
            (orbit w (T+p)).heading = (orbit w T).heading)
    (ok : (xs.all fun x => decide (B.Inside x ∧ height D (single x) d = 0)) = true) :
    Translation.Events w d p T := by
  let R := fun z => ∃ x ∈ xs, ∃ k, z = shift d k x
  have start : Matches R d 0 (orbit w T) (orbit w T) := ⟨by simp,rfl,by simp⟩
  have forward (z) (h : R z) : R (shift d 1 z) := by
    obtain ⟨x,hx,k,rfl⟩ := h
    exact ⟨x,hx,k+1,next_shift _ _ _⟩
  have inside (i : Nat) (hi : i < p) : R (runFrom w (orbit w T) i).cell := by
    rw [run_orbit]
    have lt : i < xs.length := by rw [walk.1]; exact hi
    exact ⟨xs[i],List.getElem_mem lt,0,by rw [shift_zero,walk.2]⟩
  have reset : Matches R d 1 (runFrom w (orbit w T) p) (orbit w T) := by
    rw [run_orbit]
    refine ⟨pose.1,pose.2,?_⟩
    rintro z ⟨x,mem,k,rfl⟩
    obtain ⟨sub,no⟩ := of_decide_eq_true (List.all_eq_true.mp ok x mem)
    apply Classical.byContradiction
    intro bad
    have hit := (inv _ ⟨x,k,sub,rfl⟩).mpr bad
    have pos : 0 < height D (single x) d := by
      apply (height_spec hd _ _).mpr
      exact ⟨_,hit,k,Nat.zero_le _,by rw [back_shift]; simp [single,Panel.Inside]; omega⟩
    omega
  intro t ht
  let i := (t-T)%p
  let k := (t-T)/p
  have lt : i < p := Nat.mod_lt _ hp
  have eq : t = T+(p*k+i) := by
    have := Nat.mod_add_div (t-T) p
    unfold k i
    omega
  have law (m : Nat) := matches_observe (propagate start forward inside reset m i (by omega)) (inside i lt)
  simp only [run_orbit] at law
  rw [eq,show T+(p*k+i)+p=T+(p*(k+1)+i) by rw [Nat.mul_succ]; omega,law,law]
  simp [translate,next_shift]

end AtlasFrontier.LastFailure
