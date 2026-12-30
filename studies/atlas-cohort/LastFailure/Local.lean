import LastFailure.Inventory

/-! Use just the entrance phases on the forward sweep. A packed replay
checks both the path and the final state on this region. -/
namespace AtlasFrontier.LastFailure.Local
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false

def record (b : Zone) : Nat → Packed → Option (List Cell × Packed)
  | 0, a => some ([],a)
  | i+1, a => do
    if b.safe a then
      let (xs,z) ← record b i (b.bump a)
      return (a.cell :: xs,z)
    else none

variable {b : Zone} {a c : Packed} {p T : Nat} {xs : List Cell} {B P : Panel}

theorem walk (hit : b.Entry a (orbit b.word T))
    (ok : record b p a = some (xs,c)) :
    Path b.word T p xs ∧ b.Entry c (orbit b.word (T+p)) := by
  induction p generalizing a T xs with
  | zero =>
    simp [record] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨by simp [Path],hit⟩
  | succ p ih =>
    have safe : b.safe a := by
      by_cases h : b.safe a
      · exact h
      simp [record,h] at ok
    cases next : record b p (b.bump a) with
    | none => simp [record,safe,next] at ok
    | some pair =>
      obtain ⟨ys,y⟩ := pair
      simp [record,safe,next] at ok
      obtain ⟨rfl,rfl⟩ := ok
      have step : b.Entry (b.bump a) (orbit b.word (T+1)) := by
        rw [Zone.Entry,b.bump_ok safe]
        exact step_matches b.word hit (b.use safe.1)
      obtain ⟨⟨len,body⟩,fin⟩ := ih step next
      refine ⟨⟨by simp [len],?_⟩,by rwa [show T+p.succ=T+1+p by omega]⟩
      intro i hi
      cases i with
      | zero => simpa [Zone.expand] using hit.cell.symm
      | succ i =>
        rw [List.getElem_cons_succ,body,show T+1+i=T+i.succ by omega]

def changes (b : Zone) (a c : Packed) (B P : Panel) :=
  P.cells.filter fun z => decide (0 < contact B b.drift z) &&
    decide ((b.expand c).symbols (shift b.drift 1 z) ≠ (b.expand a).symbols z)

theorem conflicts (start : b.Entry a (orbit b.word T))
    (stop : b.Entry c (orbit b.word (T+p))) (hd : b.drift ≠ (0,0))
    (sub : ∀ z, B.Inside z → b.flag z)
    (covers : ∀ z, Sweep B b.drift z →
      b.frame.Inside z ∨ b.frame.Inside (shift b.drift 1 z) → P.Inside z) :
    Inventory b.word T p b.drift B (changes b a c B P) := by
  intro z hz
  have mem : b.Scope z := by
    obtain ⟨x,k,hx,e⟩ := hz
    exact ⟨x,k,sub x hx,e⟩
  have old := start.field z mem
  have new := stop.field _ (b.closed z mem)
  rw [shift_zero] at old new
  rw [old,new]
  simp only [changes,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨fun h => h.2.2,fun bad => ⟨P.covers (covers z hz ?_),?_,bad⟩⟩
  · by_cases here : b.frame.Inside z
    · exact Or.inl here
    right
    apply Classical.byContradiction
    intro off
    simp [Zone.expand,Zone.raw,here,off] at bad
  · obtain ⟨x,k,inside,rfl⟩ := hz
    exact (contact_spec hd 0).mpr ⟨k,Nat.zero_le _,by rw [back_shift]; exact inside⟩

end AtlasFrontier.LastFailure.Local
