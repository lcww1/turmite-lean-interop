import FinalR.Short
import FinalR.Long
import Corner.Onset
import Twelve.Comparison

/-! A word extended at its end can wrap at a different time, even though
its trajectory remains indistinguishable until a later visit. -/
namespace AtlasFrontier.FinalR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier TurmiteInterop.Replay
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

/-- Couple a rule to any extension up to and including the first
departure whose extended phase falls outside the original alphabet. -/
theorem coupling {a b : Word} {suffix : List Rotor} {T : Nat}
    (ext : b.turns = a.turns ++ suffix)
    (safe : ∀ i, i < T → (orbit b i).read < a.turns.length) :
    (orbit a T).cell = (orbit b T).cell ∧
    (orbit a T).heading = (orbit b T).heading ∧
    ∀ z, (orbit a T).symbols z = (orbit b T).symbols z % a.turns.length := by
  induction T with
  | zero => exact ⟨rfl,rfl,fun _ => (Nat.zero_mod _).symm⟩
  | succ t ih =>
    obtain ⟨x,h,s⟩ := ih (fun i hi => safe i (by omega))
    have lt := safe t (by omega)
    have r : (orbit a t).read = (orbit b t).read := by
      unfold State.read
      rw [x,s]
      exact Nat.mod_eq_of_lt lt
    have turn : a.turns[(orbit b t).read]? = b.turns[(orbit b t).read]? := by
      rw [ext,List.getElem?_append_left lt]
    have next : (orbit b t).read+1 ≤ b.turns.length := by rw [ext,List.length_append]; omega
    simp only [orbit,step,r,turn,x,h]
    refine ⟨trivial,trivial,?_⟩
    intro z
    split
    · by_cases last : (orbit b t).read+1 = b.turns.length
      · have eq : (orbit b t).read+1 = a.turns.length := by rw [ext,List.length_append] at last; omega
        rw [last,Nat.mod_self,Nat.zero_mod,← last,eq,Nat.mod_self]
      rw [Nat.mod_eq_of_lt (show (orbit b t).read+1 < b.turns.length by omega)]
    · exact s z

theorem appended : Long.band.word.turns = Short.band.word.turns ++ [.right] := rfl

private def small (b : Zone) (g : Frame) (n len : Nat) : Bool :=
  (List.range len).all fun i =>
    match g.run (ant b) i initial with
    | none => false
    | some a => decide ((g.decode a).read < n)

private theorem small_sound {b : Zone} {g : Frame} {n len : Nat}
    (ok : small b g n len = true) (i : Nat) (lt : i < len) : (orbit b.word i).read < n := by
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  cases run : g.run (ant b) i initial <;> simp [run] at h
  obtain ⟨x,_,s⟩ := Comparison.state_at (b := b) (Frame.run_sound run)
  unfold State.read
  rw [x,s]
  exact h

theorem small_phases (i : Nat) (lt : i < 124) : (Long.track i).read < 15 :=
  small_sound (b := Long.band) (g := Long.grid) (len := 124) (by decide +kernel) i lt

theorem common (i : Nat) (lt : i < 124) :
    (Short.track i).observe = (Long.track i).observe ∧
    relativeTurn Short.band.word i = relativeTurn Long.band.word i := by
  obtain ⟨x,h,s⟩ := coupling (T := i) appended (fun j hj => small_phases j (by omega))
  have low : (Long.track i).read < Short.band.word.turns.length := small_phases i lt
  have r : (Short.track i).read = (Long.track i).read := by
    unfold State.read Short.track Long.track
    rw [x,s]
    exact Nat.mod_eq_of_lt low
  constructor
  · unfold State.observe
    rw [r]
    unfold Short.track Long.track
    rw [x,h]
  · change (Short.band.word.turns[(Short.track i).read]?).getD .left =
      (Long.band.word.turns[(Long.track i).read]?).getD .left
    rw [r,appended,List.getElem?_append_left low]

/-- Neither rule has wrapped before the write at 120. -/
theorem same_tape (i : Nat) (le : i ≤ 120) :
    (Short.track i).symbols = (Long.track i).symbols := by
  have small_before (j : Nat) (lt : j < 120) : (Long.track j).read < 14 :=
    small_sound (b := Long.band) (g := Long.grid) (len := 120) (by decide +kernel) j lt
  have bound (z : Cell) : (Long.track i).symbols z < 15 := by
    induction i with
    | zero => exact show 0 < 15 by decide
    | succ n ih =>
      have old := small_before n (by omega)
      change (if z = (Long.track n).cell then ((Long.track n).read+1)%16
        else (Long.track n).symbols z) < 15
      split
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · exact ih (by omega)
  funext z
  exact ((coupling (T := i) appended (fun j hj => small_phases j (by omega))).2.2 z).trans
    (Nat.mod_eq_of_lt (bound z))

theorem first_write : (Long.track 120).cell = (0,0) ∧ (Long.track 120).read = 14 ∧
    (Short.track 121).symbols (0,0) = 0 ∧ (Long.track 121).symbols (0,0) = 15 := by
  let s : Snapshot := ⟨(0,0),.north,0x111100000000000144210000000000148841000000000128e82100000000014884100000000001244100000000000111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
  have seg : Long.grid.Segment (ant Long.band) initial s 120 :=
    Frame.certify (by unfold s; decide +kernel)
  obtain ⟨x,_,board⟩ := Comparison.state_at seg
  have pos : (Long.track 120).cell = (0,0) := x.trans (by unfold s; decide +kernel)
  have read : (Long.track 120).read = 14 := by
    unfold State.read Long.track
    rw [x,board]
    unfold s
    decide +kernel
  let a : Snapshot := ⟨(1,0),.east,0x111100000000000144210000000000148841000000000128f82100000000014884100000000001244100000000000111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
  have next : Long.grid.Segment (ant Long.band) initial a 121 :=
    seg.append (Frame.certify (n := 1) (by unfold s a; decide +kernel))
  have val : (Long.track 121).symbols (0,0) = 15 := by
    rw [(Comparison.state_at next).2.2]
    unfold a
    decide +kernel
  refine ⟨pos,read,?_,val⟩
  have eq := (coupling (T := 121) appended (fun j hj => small_phases j (by omega))).2.2 (0,0)
  exact eq.trans (congrArg (fun n => n % 15) val)

theorem split :
    (Short.track 124).cell = (0,0) ∧ (Long.track 124).cell = (0,0) ∧
    PowerTransfer.side (Short.track 124).heading = .south ∧
    PowerTransfer.side (Long.track 124).heading = .south ∧
    (Short.track 124).read = 0 ∧ (Long.track 124).read = 15 ∧
    relativeTurn Short.band.word 124 = .left ∧ relativeTurn Long.band.word 124 = .right ∧
    (Short.track 125).cell = (1,0) ∧ (Long.track 125).cell = (-1,0) := by
  obtain ⟨x,h,s⟩ := Comparison.state_at Short.seg124
  obtain ⟨y,k,t⟩ := Comparison.state_at Long.seg124
  unfold relativeTurn State.read Short.track Long.track
  rw [x,y,h,k,s,t,(Comparison.state_at Short.seg125).1,(Comparison.state_at Long.seg125).1]
  decide +kernel

end AtlasFrontier.FinalR
