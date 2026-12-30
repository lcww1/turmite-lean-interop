import GapBlank.LLRL

/-! Exact set of multipliers with a bounded interruption from blank. -/
namespace AtlasFrontier.LastFailure.LLRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

def Interrupted (m : Nat) :=
  ∃ S, Gap (fun t => Good band.word t (384*m) (scale (4,4) m)) 256241 S

private theorem witness (m a b : Nat) (hm : 0 < m) (lt : a+1 < b)
    (before : Diagonal.accepts bands m a) (fail : ¬ Diagonal.accepts bands m (a+1))
    (after : Diagonal.accepts bands m b) : Interrupted m := by
  exact ⟨256241+(a+1),⟨a,rfl,(multiples _ _ hm).mpr before⟩,
    fun h => fail ((multiples _ _ hm).mp h),
    256241+b,by omega,(multiples _ _ hm).mpr after⟩

/-- Five consecutive gapless multipliers separate two sets of interrupted
schedules. This quantifies over the actual blank trajectory. -/
theorem interrupted_iff (m : Nat) (hm : 0 < m) :
    Interrupted m ↔ m = 1 ∨ m = 2 ∨ 8 ≤ m ∧ m ≤ 10 := by
  constructor
  · rintro ⟨S,⟨a,rfl,good⟩,bad,_⟩
    by_cases test : m = 1 ∨ m = 2 ∨ 8 ≤ m ∧ m ≤ 10
    · exact test
    have single (i : Nat) : Diagonal.accepts bands m i ↔
        (3 ≤ m ∧ m ≤ 7 ∧ 1161 ≤ i) ∨ (11 ≤ m ∧ 1963 ≤ i) := by
      simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free]
      omega
    apply False.elim
    apply bad
    rw [Nat.add_assoc,multiples _ _ hm,single]
    rw [multiples _ _ hm,single] at good
    omega
  intro hit
  have cases' : m = 1 ∨ m = 2 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl
  · apply witness 1 76 229 hm (by decide) <;>
      simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free] <;>
      first | (intros; omega) | exact ⟨77,229,by omega⟩
  · apply witness 2 798 1161 hm (by decide) <;>
      simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free] <;>
      first | (intros; omega) | exact ⟨799,1161,by omega⟩
  · apply witness 8 1612 1765 hm (by decide) <;>
      simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free] <;>
      first | (intros; omega) | exact ⟨1613,1765,by omega⟩
  · apply witness 9 1182 1799 hm (by decide) <;>
      simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free] <;>
      first | (intros; omega) | exact ⟨1183,1799,by omega⟩
  · apply witness 10 1832 1929 hm (by decide) <;>
      simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free] <;>
      first | (intros; omega) | exact ⟨1833,1929,by omega⟩

end AtlasFrontier.LastFailure.LLRL
