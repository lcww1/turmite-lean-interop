import Short2500Wide.Rolling

/-! Reject an entire conflict inventory on one coordinate when the
departure panel is already past its bounding box and moving away.
In every remaining case, use the original contact calculation. -/
namespace AtlasFrontier.Short2500Wide.Prune
open TurmiteLean TurmiteLean.Highways.Frontier LastFailure Short62 Short350.Intervals
set_option autoImplicit false

def past (E W : Panel) (d : Cell) :=
  decide ((d.1 ≥ 0 ∧ E.west+E.width ≤ W.west) ∨
          (d.1 ≤ 0 ∧ W.west+W.width ≤ E.west) ∨
          (d.2 ≥ 0 ∧ E.south+E.height ≤ W.south) ∨
          (d.2 ≤ 0 ∧ W.south+W.height ≤ E.south))

def peakAt (D : List Cell) (E W : Panel) (d : Cell) :=
  if past E W d then 0 else height D W d

def guard (c : Claim) (B : Panel) (D : List Cell) (E : Panel) (a : Profile) :=
  sub a.box B && decide (peakAt D E a.box c.drift = 0)

def test (c : Claim) (D : List Cell) (E : Panel) (a : Profile) :=
  stepAt c.lag c.delay ⟨a.lo,a.stop,peakAt D E a.box c.drift⟩

variable {E B W : Panel} {d : Cell} {D : List Cell} {c : Claim} {rows : List Profile}

theorem exactHeight (hd : d ≠ (0,0)) (ok : D.all (fun z => decide (E.Inside z)) = true) :
    peakAt D E W d = height D W d := by
  unfold peakAt
  split
  · rename_i away
    symm
    apply Nat.eq_zero_of_not_pos
    intro hit
    obtain ⟨z,mem,k,_,inside⟩ := (height_spec hd D 0).mp hit
    have covered := of_decide_eq_true (List.all_eq_true.mp ok z mem)
    simp only [Panel.Inside,back] at inside covered
    have nn : 0 ≤ (k : Int) := by omega
    rcases of_decide_eq_true away with ⟨u,_⟩|⟨u,_⟩|⟨u,_⟩|⟨u,_⟩
    · have := Int.mul_nonneg nn u; omega
    · have := Int.mul_nonneg nn (show 0 ≤ -d.1 by omega)
      rw [Int.mul_neg] at this
      omega
    · have := Int.mul_nonneg nn u; omega
    · have := Int.mul_nonneg nn (show 0 ≤ -d.2 by omega)
      rw [Int.mul_neg] at this
      omega
  rfl

theorem clears (hd : c.drift ≠ (0,0)) (ok : D.all (fun z => decide (E.Inside z)) = true)
    (pass : rows.all (guard c B D E) = true) :
    rows.all (Short350.Pieces.safe c B D) = true := by
  rw [List.all_eq_true] at pass ⊢
  intro g mem
  simpa [guard,Short350.Pieces.safe,exactHeight hd ok] using pass g mem

theorem delays (hd : c.drift ≠ (0,0)) (ok : D.all (fun z => decide (E.Inside z)) = true)
    (pass : rows.all (test c D E) = true) :
    (compile c.drift D rows).all (stepAt c.lag c.delay) = true := by
  rw [compile,List.all_map,List.all_eq_true]
  intro g mem
  simpa [test,exactHeight hd ok] using List.all_eq_true.mp pass g mem

end AtlasFrontier.Short2500Wide.Prune
