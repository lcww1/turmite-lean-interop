import Loss1662.Timing

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TwoWait (Waiting Common)
abbrev Hit (T i m : Nat) (z : Cell) := GapBlank.Witness band.word (T+i) 260 axis.d m z
variable {s : Span} {T i m : Nat} {z : Cell} (c : Entry T) (stable : s.stable) (atS : s.Has i)

theorem moves (m : Nat) (z : Cell) : shift axis.d m z = move m z := by
  change (z.1+m*2,z.2+m*(-2)) = _
  simp [move,Int.sub_eq_add_neg,Int.mul_neg]

theorem next_site (m : Nat) (q : axis.Q z) (off : axis.idle z) :
    axis.Q (move m z) ∧ axis.idle (move m z) := by
  simp only [move,quad,idle] at *
  omega

include c stable atS

theorem witness (hm : 0 < m) :
    Hit T i m z ↔ axis.idle z ∧ axis.Q z ∧ (s.L ≤ z.1 ∧ s.floor z.1 m ≤ z.2) ∧
      phase T z ≠ phase T (move m z) := by
  have f := (solver c.toArrivalWithMarks).tail
  rw [Hit,f.witness_edges (Nat.le_add_right _ _) (late stable atS) hm
    (edges stable atS c.toArrivalWithMarks), Diagonal.reaches_floor f.pos hm,
    moves, X, Y, show axis.u = 2 by decide]
  unfold Span.floor
  change (_ ∧ _ ∧ (_ ∧ -z.2 ≤ _) ∧ phase T z ≠ phase T (move m z)) ↔ _
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
    and_congr_right fun _ => by omega

theorem test (hm : 0 < m) (k : known z) (l : known (move m z)) :
    s.test z m ↔ Hit T i m z := by
  rw [witness c stable atS hm]
  simp only [Span.test,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
  constructor
  · rintro ⟨⟨a,b,d,e,f⟩,h⟩
    have q := (quad z).mpr (by omega)
    have off := (idle z).mpr (by omega)
    obtain ⟨u,v⟩ := next_site m q off
    exact ⟨off,q,⟨e,f⟩,by rwa [exact_value c q off k,exact_value c u v l]⟩
  · rintro ⟨off,q,⟨e,f⟩,h⟩
    obtain ⟨u,v⟩ := next_site m q off
    rw [exact_value c q off k,exact_value c u v l] at h
    rw [quad] at q
    rw [idle] at off
    exact ⟨by omega,h⟩

theorem bounds (hm : 0 < m) (h : Hit T i m z) :
    s.L ≤ z.1 ∧ z.1 ≤ 570 ∧ s.floor z.1 m ≤ z.2 ∧ z.2 ≤ roof z.1 m ∧ z.2 ≤ 266 := by
  obtain ⟨off,q,⟨l,b⟩,ne⟩ := (witness c stable atS hm).mp h
  obtain ⟨u,v⟩ := next_site m q off
  have maxY := (quad z).mp q
  unfold roof
  by_cases t : phase T z = 0
  · have a := ink c u v (fun e => ne (t.trans e.symm))
    unfold move at a
    dsimp only at a
    omega
  have := ink c q off t
  omega

/-- On the sites shared by interrupted tests, an arbitrarily large
multiplier already reaches copy zero. Its partner cannot carry ink. -/
theorem tail (hm : 67 ≤ m) (h : -s.H-132 ≤ z.2) (off : axis.idle z) (q : axis.Q z)
    (l : s.L ≤ z.1) : Hit T i m z ↔ phase T z ≠ 0 := by
  obtain ⟨u,v⟩ := next_site m q off
  have x := (quad z).mp q
  have blank : phase T (move m z) = 0 := by
    apply Classical.byContradiction; intro nz
    have a := (ink c u v nz).1
    simp only [move] at a
    omega
  have f := (solver c.toArrivalWithMarks).tail
  rw [Hit,f.witness_edges (Nat.le_add_right _ _) (late stable atS) (by omega)
    (edges stable atS c.toArrivalWithMarks),moves]
  have reach : axis.Reached (s.H+((m-1:Nat):Int)*axis.u) s.L m z := by
    refine ⟨0,?_⟩
    simp only [X,Y,show axis.u = 2 by decide,Int.natCast_zero,Int.zero_mul,Int.add_zero]
    omega
  change (_ ∧ _ ∧ _ ∧ phase T z ≠ phase T (move m z)) ↔ _
  simp only [blank,off,q,reach,true_and]

end AtlasFrontier.LastFailure.Loss1662
