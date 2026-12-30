import Split168.Compare
import LastFailure.Forward

/-! One comparison recurs one period later at a different site.
The first gap has six extra starts at each end. -/
namespace AtlasFrontier.Short19.LRLLRRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

/-- The five-period rectangle first passes at 192732. -/
theorem start_five : Good band.word 192732 840 (10,-10) :=
  (first 5 (by decide)).1

theorem physical (z : Cell) (l : Nat) (s : Site) (mem : s ∈ losses)
    (cell : s.z = z) (value : s.phase = l) :
    Clash.Span band.word 192732 840 (10,-10) z (192632+s.lo) (192632+s.stop) l 0 := by
  have ok : ∀ a ∈ losses, 100 < a.lo ∧ a.lo < a.stop ∧ a.stop ≤ 940 ∧
      ∀ b ∈ losses, a.z = b.z → a.lo = b.lo ∧ a.stop = b.stop ∧ a.phase = b.phase :=
    by decide +kernel
  obtain ⟨lo,hi,cap,uniq⟩ := ok s mem
  refine ⟨by omega,by omega,?_⟩
  intro t late j x y
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 192632 ≤ t by omega)
  refine (discrepancies 5 i j z x y (by decide) (by change 100 ≤ i;omega)).trans ?_
  constructor
  · rintro ⟨_,rfl,rfl,b,bm,ez,rfl,_,_⟩
    obtain ⟨a,c,d⟩ := uniq b bm (cell.trans ez)
    omega
  rintro ⟨_,_,rfl,rfl⟩
  exact ⟨rfl,by omega,rfl,s,mem,cell.symm,value.symm,by omega,by omega⟩

theorem first_mark :
    Clash.Span band.word 192732 840 (10,-10) (45,-27) 192815 192859 4 0 :=
  physical _ _ ⟨(45,-27),4,183,227⟩ (by simp [losses]) rfl rfl

/-- One observation of the new mark suffices once the first interval is known. -/
theorem translated_mark
    (once : Clash band.word 192983 840 (10,-10) 0 (47,-29) 1 0) :
    Clash.Span band.word 192732 840 (10,-10) (47,-29) 192983 193027 1 0 := by
  obtain ⟨a,b,reported⟩ := Clash.span start_five (by decide) once
  have tr : Translation.Positions band.word (2,-2) 168 192732 :=
    fun t ht => congrArg Reading.cell (proved.events t (by change 192632 ≤ t;omega))
  obtain ⟨ea,eb⟩ := Clash.Span.aligned start_five tr 1 first_mark
    (show Clash.Span band.word 192732 840 (10,-10) (shift (2,-2) 1 (45,-27)) a b 1 0
      from reported)
  rw [ea,eb] at reported
  exact reported

theorem second_mark :
    Clash.Span band.word 192732 840 (10,-10) (47,-29) 192983 193027 1 0 :=
  translated_mark ((physical _ _ ⟨(47,-29),1,351,395⟩ (by simp [losses]) rfl rfl).zero
    192983 (by decide) |>.mpr (by decide))

theorem aligned (S : Nat) (late : 192732 ≤ S) (j : Nat) :
    Clash band.word S 840 (10,-10) j (45,-27) 4 0 ↔
    Clash band.word (S+168) 840 (10,-10) j (47,-29) 1 0 := by
  rw [first_mark.occurs S late,second_mark.occurs _ (by omega)]
  omega

/-- No physical left endpoint occurs in both interruptions. -/
theorem distinct {S T j k l r x y : Nat} {z : Cell}
    (h : 192809 ≤ S ∧ S < 192865) (g : 192983 ≤ T ∧ T < 193027)
    (one : Clash band.word S 840 (10,-10) j z l r)
    (two : Clash band.word T 840 (10,-10) k z x y) : False := by
  obtain ⟨a,b,span⟩ := Clash.span start_five (by omega) one
  have sj := (span.occurs S (by omega) j l r).mp one
  have tk := (span.occurs T (by omega) k x y).mp two
  have zero (t u c d : Nat) (ht : 192732 ≤ t)
      (bad : Clash band.word t 840 (10,-10) u z c d) : u = 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 192632 ≤ t by omega)
    exact ((discrepancies 5 i u z c d (by decide) (by change 100 ≤ i;omega)).mp bad).2.1
  rw [zero S j l r (by omega) one] at sj
  rw [zero T k x y (by omega) two] at tk
  have pass : Good band.word 192865 840 (10,-10) :=
    (exact_schedule 5 192865 (by decide)).mpr (by decide)
  exact (Clash.free pass.choose_spec.readings pass.choose_spec.positive
    pass.choose_spec.moves).mp pass 0 z l r ((span.zero 192865 (by decide)).mpr (by omega))

end AtlasFrontier.Short19.LRLLRRL
