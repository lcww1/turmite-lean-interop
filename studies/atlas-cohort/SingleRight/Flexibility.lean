import SingleRight.Visits

/-! Phase one and only phase one can impersonate a fresh cell for
k−1 visits among the nonzero initial phases. -/
namespace AtlasFrontier.SingleRight
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

theorem size (k : Nat) : (ant (band k)).turns.length = k+1 := by
  simp [ant,band,PowerTransfer.word]

private theorem get (k i : Nat) :
    letter (ant (band k)) i = PowerTransfer.rotor ((rule k).turns[i]?.getD .left) := by
  change letter (PowerTransfer.word (rule k)) i = _
  simp only [letter,PowerTransfer.word,List.getElem?_map]
  cases (rule k).turns[i]? <;> rfl

theorem agrees_iff (k a m : Nat) (ha : 0 < a) (hk : a ≤ k) :
    Agrees (ant (band k)) m a ↔ a+m ≤ k := by
  unfold Agrees
  rw [size]
  constructor
  · intro h
    by_cases lo : a+m ≤ k
    · exact lo
    have e := h (k-a) (by omega)
    rw [Nat.add_sub_of_le hk,Nat.mod_eq_of_lt (by omega : k < k+1),
      Nat.mod_eq_of_lt (by omega : k-a < k+1),get,get,right,left (by omega : k-a < k)] at e
    contradiction
  · intro h j hj
    rw [Nat.mod_eq_of_lt (by omega : a+j < k+1),Nat.mod_eq_of_lt (by omega : j < k+1),
      get,get,left (by omega : a+j < k),left (by omega : j < k)]

theorem alternative (u a : Nat) (ha : 0 < a) (hk : a ≤ u+3) :
    Agrees (ant (band (u+3))) (u+2) a ↔ a = 1 := by
  rw [agrees_iff _ _ _ ha hk]
  omega

theorem positive_test (u : Nat) : rotationTest (ant (band (u+3))) (u+2) = true := by
  apply (rotationTest_iff _ _).mpr
  exact ⟨1,by decide,by rw [size]; omega,(alternative u 1 (by decide) (by omega)).mpr rfl⟩

/-- The entire untrimmed blank path, including the transient. The clock
can be any start at or after positional onset. -/
theorem classify (u T : Nat) (ht : pathStart (u+3) ≤ T) :
    Classified (band (u+3)) blank T (period (u+3)) (u+2) true := by
  let h := plan u T ht
  refine ⟨h.tr,⟨⟨h.positive,delta,h.moves,T,h.tr⟩,h.minimal⟩,
    ⟨h,rfl,rfl,rfl,fun _ c => h.minimum_of_check c (minimum u T ht)⟩,?_⟩
  obtain ⟨K,clear⟩ := h.clear_exists
  have rot := h.rotation_iff (fun _ _ _ => rfl) (h.minimum_of_check clear (minimum u T ht))
  have f := rot.mpr (positive_test u)
  have len := PowerTransfer.alphabet (band (u+3)).word
  exact ⟨h.all_multiples len clear f,h.aperiodic len clear f⟩

theorem least_observation (u : Nat) :
    LeastLag (ObsPeriod (machine (ant (band (u+3))) (alphabet (band (u+3))))
      (encode blank (alphabet (band (u+3))))) (period (u+3)) :=
  (least_period_iff (PowerTransfer.alphabet (band (u+3)).word)
    (valid_blank (ant (band (u+3)))) ⟨[],fun _ _ => rfl⟩ _).mp
    (classify u _ (Nat.le_refl _)).least

end AtlasFrontier.SingleRight
