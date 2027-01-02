module

public import TurmiteInterop.DepartureRays

/-! Forward-ray reset on a literal tape. Compare both supports and all sites
that could have been written, without scanning an infinite board. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Onset
open Itinerary

variable {w : Word} {s : State} {p : Nat} {v : Cell}

/-- Agreement on a forward-closed region suffices. -/
theorem region_reset (hp : 0 < p) (cell : pos w s p = shift v s.cell)
    (face : dir w s p = s.heading) (R : Cell → Prop)
    (first : ∀ i, i < p → R (pos w s i)) (closed : ∀ z, R z → R (shift v z))
    (reset : ∀ z, R z → ink w s p (shift v z) = s.symbols z) : Repeats w s 0 p v := by
  let paired := fun i => pos w s (i+p) = shift v (pos w s i) ∧
    dir w s (i+p) = dir w s i ∧ ∀ z, R z → ink w s (i+p) (shift v z) = ink w s i z
  have all (i : Nat) : paired i ∧ R (pos w s i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have eq : paired i := by
        cases i with
        | zero =>
          simp only [paired,Nat.zero_add]
          exact ⟨cell,face,reset⟩
        | succ i =>
          obtain ⟨⟨x,h,tape⟩,inside⟩ := ih i (by omega)
          have read : old w s (i+p) = old w s i := by
            change ink w s (i+p) (pos w s (i+p)) = _
            rw [x,tape _ inside]; rfl
          unfold paired
          rw [show i+1+p=i+p+1 by omega]
          have turn : dir w s (i+p+1) = dir w s (i+1) := by
            rw [next_dir,next_dir w s i,read,h]
          refine ⟨by rw [next_pos,next_pos w s i,x,turn,shift_neighbour],turn,?_⟩
          intro z hz
          rw [next_ink,next_ink w s i,x,read,tape z hz]
          by_cases e : z = pos w s i
          · simp [e]
          · rw [ite_eq_right e,ite_eq_right (fun a => e (shift_injective v a))]
      refine ⟨eq,?_⟩
      by_cases lt : i < p
      · exact first i lt
      · obtain ⟨⟨prev,_,_⟩,inside⟩ := ih (i-p) (by omega)
        rw [Nat.sub_add_cancel (by omega : p ≤ i)] at prev
        rw [prev]
        exact closed _ inside
  intro i _
  obtain ⟨⟨x,h,tape⟩,inside⟩ := all i
  refine ⟨x,h,?_⟩
  change ink w s (i+p) (pos w s (i+p)) = _
  rw [x,tape _ inside]; rfl

def ray (v x y : Cell) : Bool :=
  decide (shift (scale v (copyIndex v x y)) x = y)

def unshift (v z : Cell) : Cell := (z.1-v.1,z.2-v.2)

def checkReset (w : Word) (s : State) (p : Nat) (v : Cell) (paint xs : List Cell) : Bool :=
  (paint ++ (paint ++ xs).map (unshift v)).all fun z =>
    decide (ink w s p (shift v z) = s.symbols z) || !(xs.any fun x => ray v x z)

theorem checkReset_sound (hp : 0 < p) (hv : v ≠ (0,0))
    (cell : pos w s p = shift v s.cell) (face : dir w s p = s.heading)
    {paint xs : List Cell} (cover : ∀ z, z ∉ paint → s.symbols z = 0)
    (sites : block w s 0 p = xs) (test : checkReset w s p v paint xs = true) :
    Repeats w s 0 p v := by
  have mem (i : Nat) (hi : i < p) : pos w s i ∈ xs := by
    rw [← sites]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,by simp⟩
  apply region_reset hp cell face (fun z => ∃ x ∈ xs, ∃ n, shift (scale v n) x = z)
  · exact fun i hi => ⟨_,mem i hi,0,by simp [scale,shift]⟩
  · rintro _ ⟨x,hx,n,rfl⟩
    refine ⟨x,hx,n+1,?_⟩
    apply Prod.ext <;> simp [shift,scale,Int.add_mul] <;> omega
  · rintro z ⟨x,hx,n,e⟩
    by_cases inside : z ∈ paint ++ (paint ++ xs).map (unshift v)
    · have check := List.all_eq_true.mp test z inside
      have hit : (xs.any fun y => ray v y z) = true := by
        refine List.any_eq_true.mpr ⟨x,hx,?_⟩
        simp [ray,← e,copyIndex_shift hv]
      simpa only [hit,Bool.not_true,Bool.or_false,decide_eq_true_eq] using check
    · have off : shift v z ∉ paint ++ xs := by
        intro h
        exact inside (List.mem_append.mpr (.inr (List.mem_map.mpr
          ⟨_,h,by simp [unshift,shift]⟩)))
      simp only [List.mem_append,not_or] at off
      have untouched (i : Nat) (hi : i ≤ p) : ink w s i (shift v z) = 0 := by
        induction i with
        | zero => exact cover _ off.1
        | succ i ih =>
          have miss : shift v z ≠ pos w s i := fun a => off.2 (a ▸ mem i (by omega))
          rw [next_ink,ite_eq_right miss]
          exact ih (by omega)
      exact (untouched p (by omega)).trans (cover z
        (fun h => inside (List.mem_append.mpr (.inl h)))).symm

end TurmiteInterop.Onset
