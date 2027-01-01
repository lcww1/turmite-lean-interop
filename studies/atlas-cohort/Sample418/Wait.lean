import Short16.Entry
import GapBlank.Terminal

/-! Interpret a shared witness across all positive multiples directly
on any certified blank trajectory. -/
namespace AtlasFrontier.Sample418
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
open GapBlank
set_option autoImplicit false

def Universal (r : Short16.Entry) (S : Nat) :=
  ∃ z, ∀ m, 0 < m → Witness r.c.word S r.c.lag r.c.drift m z

/-- A single physical cell witnesses every multiple exactly when
no rectangular certificate exists at any positive lag. -/
theorem universal (r : Short16.Entry) {S : Nat} (lo : r.c.obs ≤ S) :
    Universal r S ↔ ¬ ∃ q v, Good r.c.word S q v := by
  have tr : Translation.Events r.c.word r.c.drift r.c.lag S :=
    fun t ht => r.events t (Nat.le_trans lo ht)
  rw [Universal,universal_iff tr r.positive r.moves]
  refine not_congr ⟨fun good => ⟨_,_,good⟩,?_⟩
  rintro ⟨q,v,B,cert⟩
  obtain ⟨m,hm,rfl,rfl⟩ := r.classified.allowed cert.positive
    (T:=S) (v:=v) (fun t ht => congrArg Reading.cell (cert.readings t ht))
  obtain ⟨A,a⟩ := Rectangle.hull_exists r.c.word S r.positive
  exact ⟨_,cert.reduce_lag tr r.positive r.moves hm a⟩

/-- The same conclusion covers all starts during the initial wait. -/
theorem waiting (r : Short16.Entry) {S : Nat} (lo : r.c.obs ≤ S) (lt : S < r.c.atBox) :
    Universal r S :=
  (universal r lo).mpr (fun pass => (Nat.not_le.mpr lt) (r.lower S pass))

end AtlasFrontier.Sample418
