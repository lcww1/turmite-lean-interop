import Loss1662.Main

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TwoWait (Waiting Common)
open GapBlank.Covers

private def block : Strip :=
  ⟨6880,6988,[20] ++ List.range' 22 4,[15,16,17,18,19,21],List.range' 26 42⟩

private theorem present : block ∈ strips := by
  have a : strips[10]? = some block := by rfl
  exact List.mem_of_getElem? a

/-- At these 108 starts every n ≥ 26 forms an irredundant pair with 15.
A different singleton already suffices. -/
theorem alternatives {T i : Nat} (c : Entry T) (l : 6880 ≤ i) (r : i < 6988) :
    Loss T i ∧ Least T i 20 ∧
    ∀ n, 26 ≤ n → Waiting (T+i) n ∧ ¬Removes T i n ∧ ¬Removes T i 15 ∧
      ¬∃ z, Common T i z ∧ Hit T i 15 z ∧ Hit T i n z := by
  have h : block.Has i := ⟨l,r⟩
  have e (j : Nat) : Removes T i j ↔ j = 20 ∨ 22 ≤ j ∧ j < 26 := by
    rw [single c present h]
    simp only [block,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_range'_1]
    omega
  refine ⟨(exactly c).mpr ⟨_,present,h⟩,?_,?_⟩
  · exact ⟨(e _).mpr (.inl rfl),fun j g => by have := (e j).mp g;omega⟩
  intro n big
  have actual (m) (g : m = 15 ∨ m = n) : Waiting (T+i) m :=
    (waits c present h).mpr (by omega)
  refine ⟨actual n (.inr rfl),fun u => ?_,fun u => ?_,?_⟩
  · have := (e n).mp u;omega
  · have := (e 15).mp u;omega
  rintro ⟨z,a,b,d⟩
  apply (on_loss c (chosen:=fun m => m = 15 ∨ m = n) actual present h).mpr
    (.inr ⟨⟨15,.inl rfl,by decide⟩,⟨n,.inr rfl,List.mem_range'_1.mpr (by dsimp;omega)⟩⟩)
  refine ⟨z,a,?_⟩
  rintro m (rfl|rfl) <;> assumption

end AtlasFrontier.LastFailure.Loss1662
