import Short25.Single

/-! A sorted list of interior paired slides that uses all the missing
runs determines every paired slide and forces an unchanged wrap. -/
namespace AtlasFrontier.Short4000
open TurmiteLean.Highways.Frontier Short62 Short38 LastFailure LastFailure.Edges
set_option autoImplicit false

private theorem increases (d : Nat → Nat) (mono : ∀ {i j}, i ≤ j → d i ≤ d j)
    (xs : List Nat) (sorted : xs.Pairwise (· < ·)) {a b : Nat} (ab : a ≤ b)
    (check : ∀ i ∈ xs, a ≤ i ∧ i < b ∧ d i + 1 = d (i+1)) :
    d a + xs.length ≤ d b ∧
    (d a + xs.length = d b → ∀ j, a ≤ j → j < b → d j + 1 = d (j+1) → j ∈ xs) := by
  induction xs generalizing a with
  | nil =>
    refine ⟨mono ab,fun eq j lo hi step => ?_⟩
    have := mono lo
    have := mono (show j+1 ≤ b from hi)
    simp only [List.length_nil] at eq
    omega
  | cons i tail ih =>
    obtain ⟨first,ord⟩ := List.pairwise_cons.mp sorted
    obtain ⟨lo,hi,rise⟩ := check i (by simp)
    obtain ⟨bound,full⟩ := ih (a := i+1) ord hi (fun j mem =>
      ⟨first j mem,(check j (List.mem_cons_of_mem _ mem)).2⟩)
    have := mono lo
    simp only [List.length_cons]
    refine ⟨by omega,fun eq j left right step => ?_⟩
    by_cases lt : j < i
    · have := mono left
      have := mono (show j+1 ≤ i from lt)
      omega
    by_cases same : j = i
    · exact List.mem_cons.mpr (Or.inl same)
    exact List.mem_cons_of_mem _ (full (by omega) j (by omega) right step)

/-- The witnesses can be supplied independently, for example by
`Short38.locate`. Only their order, range and number enter the count. -/
theorem filled {r : Record} {f : Nat → Panel} (xs : List Nat) (sorted : xs.Pairwise (· < ·))
    (deficit : r.c.boxes + xs.length = r.c.cap)
    (pairs : ∀ i ∈ xs, i < r.c.lag-1 ∧ Paired r i) (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = 0 ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = xs.length ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = xs.length ∧
    ∀ j, j < r.c.lag →
      (joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1 ↔ j ∈ xs) := by
  let d := doubles r.c.word r.c.obs r.c.lag f
  have step : ∀ i ∈ xs, 0 ≤ i ∧ i < r.c.lag-1 ∧ d i + 1 = d (i+1) := by
    intro i mem
    obtain ⟨lt,pair⟩ := pairs i mem
    exact ⟨Nat.zero_le _,lt,by unfold d; rw [doubles,pair f h]⟩
  have mono : ∀ {i j}, i ≤ j → d i ≤ d j := fun h => Short25.grows (r:=r) h
  have zero : d 0 = 0 := rfl
  have bound := (increases d mono xs sorted (Nat.zero_le _) step).1
  have total := h.balance
  have last := mono (Nat.sub_le r.c.lag 1)
  have all := (increases d mono xs sorted (Nat.zero_le r.c.lag)
    (fun i mem => ⟨Nat.zero_le _, Nat.lt_of_lt_of_le (step i mem).2.1
      (Nat.sub_le _ _), (step i mem).2.2⟩)).2
  unfold d at *
  refine ⟨by omega,by omega,by omega,fun j lt => ⟨fun both => ?_,fun m => (pairs j m).2 f h⟩⟩
  exact all (by omega) j (Nat.zero_le _) lt (by rw [doubles,both])

end AtlasFrontier.Short4000
