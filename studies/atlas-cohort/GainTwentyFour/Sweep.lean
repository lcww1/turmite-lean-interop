import GainTwentyFour.Panel

/-! For a seeded entrance the same 204 recorded moves and ten
conflicts apply. One forward-invariant region suffices for all the
successful rectangles. -/
namespace AtlasFrontier.GainTwentyFour.Columns
open TurmiteInterop TurmiteLean.Highways.Frontier
open LastFailure LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option Elab.async false

/-- Read the same local record used by LastFailure, starting at a
general state which satisfies its entry condition. -/
private theorem walk_at {b : Zone} {a u : Packed} {initial : TurmiteLean.Highways.State}
    {p : Nat} {xs : List Cell}
    (hit : b.Entry a initial) (ok : Local.record b p a = some (xs,u)) :
    (∀ i, i < p → xs[i]? = some (runFrom b.word initial i).cell) ∧
    b.Entry u (runFrom b.word initial p) := by
  induction p generalizing initial a xs with
  | zero =>
    simp [Local.record] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨by simp,hit⟩
  | succ p ih =>
    have safe : b.safe a := by
      by_cases h : b.safe a
      · exact h
      simp [Local.record,h] at ok
    cases next : Local.record b p (b.bump a) with
    | none => simp [Local.record,safe,next] at ok
    | some pair =>
      obtain ⟨ys,y⟩ := pair
      simp [Local.record,safe,next] at ok
      obtain ⟨rfl,rfl⟩ := ok
      have step : b.Entry (b.bump a) (runFrom b.word initial 1) := by
        rw [Zone.Entry,b.bump_ok safe]
        exact step_matches b.word hit (b.use safe.1)
      obtain ⟨body,fin⟩ := ih step next
      rw [run_add] at fin
      refine ⟨?_,by rwa [Nat.add_comm] at fin⟩
      intro i hi
      cases i with
      | zero => simpa [Zone.expand,runFrom] using hit.cell.symm
      | succ i =>
        rw [List.getElem?_cons_succ,body i (by omega),run_add,Nat.add_comm 1]

variable {s : State}
attribute [local irreducible] walk runFrom

theorem Candidate.path_at (c : Candidate s) (i : Nat) (lt : i < 204) :
    path[i]? = some (pos w s (62+i)) := by
  obtain ⟨a,h,e⟩ := c.origin
  rw [pos,e]
  exact (walk_at h LLRRLLR.recorded).1 i lt

def agrees (s : State) (t : Nat) (z : Cell) :=
  ink w s (t+204) (slide band.drift 1 z) = ink w s t z

theorem Candidate.agrees_at (c : Candidate s) (z : Cell) (hz : band.Scope z) :
    agrees s 62 z ↔ (band.expand finish).symbols (slide band.drift 1 z) =
      (band.expand start).symbols z := by
  obtain ⟨a,h,e⟩ := c.origin
  have old := h.field z hz
  have new := (walk_at h LLRRLLR.recorded).2.field _ (band.closed z hz)
  rw [shift_zero] at old new
  have e0 : walk w s 62 = PowerTransfer.state a := by simpa [runFrom] using e 0
  unfold agrees ink
  rw [e,e0]
  change (runFrom band.word a 204).symbols (slide band.drift 1 z) = a.symbols z ↔ _
  rw [old,new]

def regionNW (z : Cell) := z.1 ≤ -170 ∧ 91 ≤ z.2

theorem forward (z : Cell) (hz : regionNW z) (n : Nat) :
    regionNW (slide band.drift n z) := by
  simp only [regionNW,slide,band,TurmiteLean.Highways.Frontier.shift] at hz ⊢
  omega

/-- All sites of this quadrant outside the panel stay blank through
the first observational period. This also covers parts of larger
rectangles outside the sweep used by the entrance certificate. -/
private theorem clear_outside (c : Candidate s) {z : Cell}
    (hz : regionNW z) (off : ¬ broad.Inside z) (j : Nat) (le : j ≤ 254) :
    ink w s (12+j) z = 0 := by
  have missing : LocalReplay.unshift (0,0) z ∉ broad.cells := by
    simp only [LocalReplay.unshift,Int.sub_zero]
    have ok : (broad.cells.all fun u => decide (broad.Inside u)) = true := by decide +kernel
    exact fun h => off (of_decide_eq_true (List.all_eq_true.mp ok _ h))
  have earlier : z ∉ Probe.sites top descent := by
    have ok : ((Probe.sites top descent).all fun u => decide (-169 ≤ u.1)) = true := by decide +kernel
    intro h
    have := of_decide_eq_true (List.all_eq_true.mp ok _ h)
    unfold regionNW at hz
    omega
  have safe : allow z = false := by
    simp only [regionNW,Panel.Inside,broad] at hz off
    have no : ¬ region z := by unfold region; omega
    simp [allow,no]
    omega
  have values := (target_iff c.early c.valid).mp c.hit
  have h := GainSixteen.Ray.reference.prefix ((match_iff c.early c.valid).mpr values) le
  have update := (snapshot c.early ((right_test c.early c.valid).mpr values.2)).2
  unfold ink
  rw [after,h,LocalReplay.splice_outside _ _ missing,update,ite_eq_right earlier]
  exact c.early.clear _ safe

theorem Candidate.safe_region (c : Candidate s) (z : Cell) (hz : regionNW z) :
    agrees s 62 z := by
  by_cases inside : broad.Inside z
  · apply (c.agrees_at z (band.use ((exact_mask _).mpr inside))).mpr
    have test : (broad.cells.all fun u => decide (u.1 ≤ -170 → 91 ≤ u.2 →
        (band.expand finish).symbols (slide band.drift 1 u) =
        (band.expand start).symbols u)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp test z (broad.covers inside)) hz.1 hz.2
  have after : ¬ broad.Inside (slide band.drift 1 z) := by
    simp only [Panel.Inside,slide,band,broad,TurmiteLean.Highways.Frontier.shift,regionNW] at inside hz ⊢
    omega
  exact (clear_outside c (forward z hz 1) after 254 (by decide)).trans
    (clear_outside c hz inside 50 (by decide)).symm

theorem Candidate.marked (c : Candidate s) : ¬ agrees s 62 (-169,95) := by
  have active : band.Scope (-169,95) := band.use (by decide +kernel)
  rw [c.agrees_at _ active]
  decide +kernel

end AtlasFrontier.GainTwentyFour.Columns
