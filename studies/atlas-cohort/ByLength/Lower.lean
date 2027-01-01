import ByLength.Queries

/-! A lower bound in the same query model. A required comparison
must involve an actual departure. Both classes are charged. -/
namespace AtlasFrontier.ByLength
open TurmiteInterop TurmiteInterop.Itinerary
open Short1300.Mask Short2000.Triple
set_option autoImplicit false

private theorem one {q : Query} {qs : List Query} (mem : q ∈ qs) :
    q.cells.length ≤ (qs.flatMap Query.cells).length := by
  induction qs with
  | nil => simp at mem
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem two {a b : Query} {qs : List Query} (ha : a ∈ qs) (hb : b ∈ qs)
    (ne : a ≠ b) :
    a.cells.length + b.cells.length ≤ (qs.flatMap Query.cells).length := by
  induction qs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | h <;>
      rcases List.mem_cons.mp hb with eq | g
    · exact False.elim (ne eq.symm)
    · have := one g; omega
    · subst x; have := one h; omega
    · have := ih h g; omega

def site (r : Short16.Entry) (i : Nat) :=
  (TurmiteLean.Highways.orbit r.c.word (r.c.obs+i)).cell

private theorem occupied {r : Short16.Entry} {a : Cell}
    (posCount : 0 < amount (plan r) a) :
    ∃ i < r.c.lag, driftKey r.c.drift (site r i) = driftKey r.c.drift a := by
  have mem : driftKey r.c.drift a ∈
      (block (pos (ant r.c.band) blank) r.c.obs r.c.lag).map (driftKey r.c.drift) :=
    List.count_pos_iff.mp posCount
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
  have link := TurmiteLean.Highways.Frontier.run_orbit r.c.word 0 (r.c.obs+i)
  rw [Nat.zero_add] at link
  have physical_eq : site r i = pos (ant r.c.band) blank (r.c.obs+i) :=
    (congrArg TurmiteLean.Highways.State.cell link).symm.trans
      (physical r.c.word TurmiteLean.Highways.blank _).symm
  exact ⟨i, List.mem_range.mp hi, by rw [physical_eq, eq]⟩

theorem Checked.cost_three {r : Short16.Entry} {t : Trial} {qs : List Query} {n : Nat}
    (ok : Checked r t qs n) {a b c : Query} (ha : a ∈ qs) (hb : b ∈ qs) (hc : c ∈ qs)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    a.cells.length + b.cells.length + c.cells.length ≤ n := by
  rw [← ok.budget.2.2.1]
  clear ok
  induction qs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | left
    · have right := (List.mem_cons.mp hb).resolve_left (Ne.symm ab)
      have last := (List.mem_cons.mp hc).resolve_left (Ne.symm ac)
      have := two right last bc
      omega
    rcases List.mem_cons.mp hb with rfl | right
    · have last := (List.mem_cons.mp hc).resolve_left (Ne.symm bc)
      have := two left last ac
      omega
    rcases List.mem_cons.mp hc with rfl | last
    · have := two left right ab; omega
    have := ih left right last
    omega

/-- A surviving divisor requires an unequal pair. The parameter p is
the actual lag for the length filter, or zero for the unfiltered test. -/
theorem Checked.required {r : Short16.Entry} {t : Trial} {qs : List Query} {n h p : Nat}
    (ok : Checked r t qs n) (enough : Sample418.enough p t = true)
    (small : h < t.span) (div : h ∣ t.span) (mass : t.span ∣ h * p) :
    ∃ (a b : Query) (k i : Nat), a.Measured r ∧ b.Measured r ∧ h ∣ k ∧
      b.label = move t.step k a.label ∧ i < r.c.lag ∧
      (driftKey r.c.drift (site r i) = driftKey r.c.drift a.label ∨
       driftKey r.c.drift (site r i) = driftKey r.c.drift b.label) ∧
      a.cells.length + b.cells.length ≤ n ∧ a ∈ qs ∧ b ∈ qs ∧
      driftKey r.c.drift a.label ≠ driftKey r.c.drift b.label := by
  have test := List.all_eq_true.mp enough h (List.mem_range.mpr small)
  rw [decide_eq_true (And.intro div mass), Bool.not_true, Bool.false_or] at test
  obtain ⟨q,hq,yes⟩ := List.any_eq_true.mp test
  obtain ⟨dvd,ne⟩ := of_decide_eq_true yes
  obtain ⟨left,right⟩ := ok.seen q hq
  have pick (z : Cell) (m : Nat) (hz : (z,m) ∈ requests t) :
      ∃ a ∈ qs, a.label = z := by
    obtain ⟨a,ha,e⟩ := List.mem_map.mp (ok.budget.2.2.2.1 _ hz)
    exact ⟨a, ha, congrArg Prod.fst e⟩
  obtain ⟨a,ha,ea⟩ := pick q.site q.before (List.mem_flatMap.mpr ⟨q,hq,by simp⟩)
  obtain ⟨b,hb,eb⟩ :=
    pick (move t.step q.offset q.site) q.after (List.mem_flatMap.mpr ⟨q,hq,by simp⟩)
  rw [← ea] at left
  rw [← eb] at right
  have keys : driftKey r.c.drift a.label ≠ driftKey r.c.drift b.label := by
    intro equal
    have same : amount (plan r) a.label = amount (plan r) b.label := by
      exact congrArg (fun z => (plan r).keys.count z) equal
    exact ne (left.symm.trans ((congrArg (· % (ant r.c.band).turns.length) same).trans right))
  have different : a ≠ b := by
    rintro rfl
    exact ne (left.symm.trans right)
  have cost := two ha hb different
  rw [ok.budget.2.2.1] at cost
  have step : b.label = move t.step q.offset a.label := by rw [eb,ea]
  by_cases x : 0 < amount (plan r) a.label
  · obtain ⟨i,hi,e⟩ := occupied x
    exact ⟨a,b,q.offset,i,ok.measured _ ha,ok.measured _ hb,dvd,step,hi,.inl e,cost,ha,hb,keys⟩
  have y : 0 < amount (plan r) b.label := by
    apply Classical.byContradiction
    intro never
    rw [Nat.eq_zero_of_not_pos x,Nat.zero_mod] at left
    rw [Nat.eq_zero_of_not_pos never,Nat.zero_mod] at right
    exact ne (left.symm.trans right)
  obtain ⟨i,hi,e⟩ := occupied y
  exact ⟨a,b,q.offset,i,ok.measured _ ha,ok.measured _ hb,dvd,step,hi,.inr e,cost,ha,hb,keys⟩

end AtlasFrontier.ByLength
