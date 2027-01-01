import Peak25.Maximum
import GapBlank.Shared
import GapTypes.Single

/-! At a maximum the 25 interruptions and all the still waiting lags
have exactly the same intersection as the single test at multiplier 62. -/
namespace AtlasFrontier.LastFailure.Peak25
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open GapBlank TurmiteInterop.Interruptions
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
attribute [local irreducible] orbit

def Test (T i n : Nat) := Good band.word (T+i) (184*n) (drift n)
def Hit (T i m : Nat) (z : Cell) := Witness band.word (T+i) 184 axis.d m z
def Shared (T i : Nat) (z : Cell) := ∀ m ∈ live i, Hit T i m z
def AllFailed (T i : Nat) (z : Cell) := Explains band.word (T+i) 184 axis.d z

variable {T i : Nat} (c : ArrivalWithMarks T)

theorem first_bound {n : Nat} (hn : 0 < n) : initialWait n ≤ 7544 := by
  have ok := interval_bounds hn
  simp only [TurmiteInterop.Interruptions.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1

theorem upper {n : Nat} (hn : 0 < n) (hi : 7544 ≤ i) :
    initialWait n ≤ i ∧ contains (pauses n) i = false := by
  refine ⟨Nat.le_trans (first_bound hn) hi,?_⟩
  cases e : contains (pauses n) i with
  | false => rfl
  | true => have := bounds (interval_bounds hn) e;omega

include c

theorem following (i n : Nat) (le : 62 ≤ n) :
    Good band.word (T+i+184*n) (184*n) (drift n) := by
  rw [Nat.add_assoc]
  exact (multiples c _ n (by omega)).mpr (upper (by omega) (by omega))

/-- Every smaller multiple passes at a maximum. The larger ones split
into 25 interruptions and an infinite tail still waiting to pass. -/
theorem failure_range (h : Peak i) {n : Nat} (pos : 0 < n) :
    ¬ Test T i n ↔ 62 ≤ n := by
  rw [Test,multiples c i n pos]
  have current {m : Nat} : m ∈ live i ↔ 62 ≤ m ∧ m ≤ 86 := by
    rw [full h,group,rest,List.mem_cons,List.mem_range']
    constructor
    · rintro (rfl|⟨k,hk,eq⟩) <;> omega
    intro bounds
    by_cases same : m = 62
    · exact Or.inl same
    exact Or.inr ⟨m-63,by omega,by omega⟩
  have eq := (listed i n).symm.trans (current (m:=n))
  have lo : 5402 ≤ i ∧ i < 6022 := by unfold Peak at h;omega
  unfold initialWait firstPass key
  cases e : contains (pauses n) i <;> simp [e] at eq ⊢ <;> (repeat first | omega | split)

theorem collapse (h : Peak i) (z : Cell) :
    (Shared T i z ↔ Hit T i 62 z) ∧ (AllFailed T i z ↔ Hit T i 62 z) := by
  have tr : Translation.Events band.word axis.d 184 (T+i) :=
    fun t ht => (solver c).tail.tr t (by omega)
  have main : Hit T i 62 z → AllFailed T i z := by
    intro hit
    apply (GapBlank.reduce tr (by decide) (by decide) (by decide : 0<62)
      ((failure_range c h (by decide : 0<62)).mpr (by decide)) (following c i)).mpr
    intro n pos le bad
    have ge := (failure_range c h pos).mp bad
    rwa [show n=62 by omega]
  have left : Shared T i z → Hit T i 62 z := fun s => s _ (by rw [full h];decide)
  have middle : AllFailed T i z → Shared T i z := by
    intro all m hm
    have both := (listed i m).mp hm
    apply all m both.1
    rw [show TurmiteInterop.Itinerary.scale axis.d m = drift m by rfl,multiples c i m both.1,both.2]
    simp
  exact ⟨⟨left,fun hit => middle (main hit)⟩,⟨fun all => left (middle all),main⟩⟩

end AtlasFrontier.LastFailure.Peak25
