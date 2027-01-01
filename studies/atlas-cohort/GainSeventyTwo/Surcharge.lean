import GainSeventyTwo.Demand

/-! Two cells on the bottom row must wrap, and their possible
minimum counts cannot both occur while the neighbours are at their
minima. An additional cycle is necessary somewhere in this group. -/
namespace AtlasFrontier.GainSeventyTwo
open TurmiteInterop Itinerary GainTwentyFour GainTwentyFour.Columns
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384
attribute [local irreducible] walk

def special : List Cell := [(-172,90),(-171,90),(-170,90),(-169,90),(-169,91)]
def others := sample.filter fun z => decide (z ∉ special)

private theorem split_sample : sample.Perm (special ++ others) := by decide +kernel

/-- Counts a through d are consecutive along row 90. Count e is
directly above d. The four edge counts are for west and north at b
and d. Geometric equality across each shared edge couples the cells. -/
theorem five_cells {a b c d e wb nb wd nd : Nat}
    (bounds : 9 ≤ a ∧ 6 ≤ b ∧ 8 ≤ c ∧ 6 ≤ d ∧ 9 ≤ e)
    (phases : a%7=2 ∧ b%7=6 ∧ c%7=1 ∧ d%7=6 ∧ e%7=2)
    (links : wb ≤ a ∧ wb+c = b+wd ∧ wd ≤ d ∧ nd ≤ e)
    (edges : wb%7=6 ∧ nb%7=6 ∧ wd%7=1 ∧ nd%7=5)
    (atB : wb+nb+Flux.rights w 6 b ≤ 2*b ∧ (wb+nb)%2 = Flux.rights w 6 b % 2)
    (atD : nd ≤ wd + Flux.rights w 0 d ∧ (wd+nd)%2 = Flux.rights w 0 d % 2 ∧
      Flux.rights w 0 d ≤ wd+nd) :
    59 ≤ a+b+c+d+e ∧
      (a+b+c+d+e=59 → a=9 ∧ b=13 ∧ c=15 ∧ d=13 ∧ e=9) := by
  have first : 13 ≤ b := by
    by_cases small : b=6
    · rw [small,show Flux.rights w 6 6 = 3 by decide] at atB
      omega
    omega
  have second : 13 ≤ d := by
    by_cases small : d=6
    · rw [small,show Flux.rights w 0 6 = 2 by decide] at atD
      omega
    omega
  constructor
  · by_cases extra : 59 ≤ a+b+c+d+e
    · exact extra
    have forced : a = 9 ∧ b = 13 ∧ c = 8 ∧ d = 13 ∧ e = 9 := by omega
    rw [forced.2.2.2.1,show Flux.rights w 0 13 = 5 by decide] at atD
    omega
  intro tight
  have pair : b = 13 ∨ b = 20 := by omega
  have other : d = 13 ∨ d = 20 := by omega
  have rb : Flux.rights w 6 b = if b = 13 then 6 else 9 := by
    rcases pair with rfl|rfl <;> decide
  have rd : Flux.rights w 0 d = if d = 13 then 5 else 8 := by
    rcases other with rfl|rfl <;> decide
  rw [rb] at atB
  rw [rd] at atD
  split at atB <;> split at atD <;> omega

variable {s : State} {n : Nat}

theorem coupled (valid : Valid w s) (heading : s.heading = .south)
    (start : s.cell = (2,-18)) (stop : (walk w s n).cell = (-169,100))
    (guard : Permitted s n) (digits : ∀ z ∈ sample, total s n z % 7 = required z)
    (before : s.symbols (-171,90) = 6 ∧ s.symbols (-169,90) = 0) :
    59 ≤ (special.map (total s n)).sum ∧
      ((special.map (total s n)).sum = 59 →
        total s n (-172,90) = 9 ∧ total s n (-171,90) = 13 ∧
        total s n (-170,90) = 15 ∧ total s n (-169,90) = 13 ∧ total s n (-169,91) = 9) := by
  have init : GainSixtyFour.Axis.horizontal s.heading =
      decide ((s.cell.1+s.cell.2)%2=1) := by rw [heading,start];decide
  have b := Flux.turns valid init (z := (-171,90)) (by decide) n
  have d := Flux.turns valid init (z := (-169,90)) (by decide) n
  dsimp only at b d
  rw [before.1] at b
  rw [before.2] at d
  have shared (z : Cell) (side : Side) (hz : 89 ≤ z.2 ∧ z.2 ≤ 92) :
      usage s n z side = usage s n (neighbour z side) (Flux.opposite side) := by
    apply Flux.same <;> first | rw [start] | rw [stop]
    all_goals cases side <;> simp [ne_eq,Prod.ext_iff,neighbour] <;> omega
  have bound (z : Cell) (mem : z ∈ sample) : minimum z ≤ total s n z :=
    basic start stop guard digits mem
  have flow (r : Bool) (z : Cell) (mem : z ∈ sample) :=
    (edge_counts start stop guard digits r mem).1
  simp only [special,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    ← Nat.add_assoc]
  apply five_cells (wb := usage s n (-171,90) .west) (nb := usage s n (-171,90) .north)
    (wd := usage s n (-169,90) .west) (nd := usage s n (-169,90) .north)
  · rw [show 9 = minimum (-172,90) by decide +kernel,
        show 6 = minimum (-171,90) by decide +kernel,
        show 8 = minimum (-170,90) by decide +kernel]
    refine ⟨bound (-172,90) (by decide),bound (-171,90) (by decide),bound (-170,90) (by decide),?_,?_⟩
    · rw [show minimum (-171,90) = minimum (-169,90) by decide +kernel]
      exact bound (-169,90) (by decide)
    rw [show minimum (-172,90) = minimum (-169,91) by decide +kernel]
    exact bound (-169,91) (by decide)
  · exact ⟨digits (-172,90) (by decide),digits (-171,90) (by decide),digits (-170,90) (by decide),
      digits (-169,90) (by decide),digits (-169,91) (by decide)⟩
  · have ax := (Flux.axes w s (-172,90) n).1
    have bx := (Flux.axes w s (-171,90) n).1
    have cx := (Flux.axes w s (-170,90) n).1
    have dx := (Flux.axes w s (-169,90) n).1
    have ey := (Flux.axes w s (-169,91) n).2
    have ba : usage s n (-171,90) .west = usage s n (-172,90) .east := shared (-171,90) .west (by decide)
    have bc : usage s n (-171,90) .east = usage s n (-170,90) .west := shared (-171,90) .east (by decide)
    have dc : usage s n (-169,90) .west = usage s n (-170,90) .east := shared (-169,90) .west (by decide)
    have de : usage s n (-169,90) .north = usage s n (-169,91) .south := shared (-169,90) .north (by decide)
    unfold usage at ba bc dc de ⊢
    unfold total
    omega
  · exact ⟨flow true (-171,90) (by decide),flow false (-171,90) (by decide),
      flow true (-169,90) (by decide),flow false (-169,90) (by decide)⟩
  · exact ⟨b.2.1,b.2.2.1⟩
  exact ⟨d.1,d.2.2⟩

theorem sum_lower {u v : Cell → Nat} {zs : List Cell} (le : ∀ z ∈ zs, u z ≤ v z) :
    (zs.map u).sum ≤ (zs.map v).sum := by
  induction zs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le _ (List.mem_cons_self ..))
      (ih (fun a mem => le _ (List.mem_cons_of_mem _ mem)))

private theorem same_sum {xs ys : List Nat} (perm : xs.Perm ys) : xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ first second => exact first.trans second

theorem sample_moves (valid : Valid w s) (heading : s.heading = .south)
    (start : s.cell = (2,-18)) (stop : (walk w s n).cell = (-169,100))
    (guard : Permitted s n) (digits : ∀ z ∈ sample, total s n z % 7 = required z)
    (before : s.symbols (-171,90) = 6 ∧ s.symbols (-169,90) = 0) :
    176 ≤ (sample.map (total s n)).sum := by
  have a := (coupled valid heading start stop guard digits before).1
  have b : 117 ≤ (others.map (total s n)).sum := by
    rw [show 117 = (others.map minimum).sum by decide +kernel]
    apply sum_lower
    intro z hz
    exact basic start stop guard digits (List.mem_filter.mp hz).1
  rw [same_sum (split_sample.map (total s n)),List.map_append,List.sum_append]
  omega


/-- The unique fixed-probe count vector at the bound. -/
def prediction (z : Cell) :=
  minimum z + if z = (-171,90) ∨ z = (-170,90) ∨ z = (-169,90) then 7 else 0

private theorem residues {u v : Cell → Nat} {zs : List Cell}
    (agree : ∀ z ∈ zs, u z % 7 = v z) : (zs.map u).sum % 7 = (zs.map v).sum % 7 := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have a := agree z (List.mem_cons_self ..)
    have b := ih (fun p mem => agree p (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem tight_sum {u v : Cell → Nat} {zs : List Cell} (le : ∀ z ∈ zs, u z ≤ v z)
    (same : (zs.map u).sum = (zs.map v).sum) : ∀ z ∈ zs, u z = v z := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have a := le z (List.mem_cons_self ..)
    have bound : ∀ p ∈ zs, u p ≤ v p := fun p mem => le p (List.mem_cons_of_mem _ mem)
    have b := sum_lower bound
    simp only [List.map_cons,List.sum_cons] at same
    intro p mem
    rcases List.mem_cons.mp mem with rfl|rest
    · omega
    exact ih bound (by omega) p rest

/-- The next possible sum after 176 is 183. With a budget below 183,
all five coupled counts and all 26 remaining counts are determined. -/
theorem rigid (valid : Valid w s) (heading : s.heading = .south)
    (start : s.cell = (2,-18)) (stop : (walk w s n).cell = (-169,100))
    (guard : Permitted s n) (digits : ∀ z ∈ sample, total s n z % 7 = required z)
    (before : s.symbols (-171,90) = 6 ∧ s.symbols (-169,90) = 0)
    (cap : (sample.map (total s n)).sum < 183) :
    (sample.map (total s n)).sum = 176 ∧ ∀ z ∈ sample, total s n z = prediction z := by
  have mod := residues digits
  rw [tables.2.1] at mod
  have low := sample_moves valid heading start stop guard digits before
  have fixed : (sample.map (total s n)).sum = 176 := by omega
  refine ⟨fixed,?_⟩
  rw [same_sum (split_sample.map (total s n)),List.map_append,List.sum_append] at fixed
  have le : ∀ z ∈ others, minimum z ≤ total s n z :=
    fun _ h => basic start stop guard digits (List.mem_filter.mp h).1
  have rest := sum_lower le
  have cost : (others.map minimum).sum = 117 := by decide +kernel
  obtain ⟨five,det⟩ := coupled valid heading start stop guard digits before
  obtain ⟨a,b,c,d,e⟩ := det (by omega)
  intro z mem
  by_cases inFive : z ∈ special
  · simp only [special,List.mem_cons,List.not_mem_nil,or_false] at inFive
    rcases inFive with rfl | rfl | rfl | rfl | rfl
    · rw [a]; decide +kernel
    · rw [b]; decide +kernel
    · rw [c]; decide +kernel
    · rw [d]; decide +kernel
    rw [e]; decide +kernel
  have other : z ∈ others := List.mem_filter.mpr ⟨mem,decide_eq_true inFive⟩
  have check : others.all (fun x => decide (minimum x = prediction x)) = true :=
    by decide +kernel
  rw [← tight_sum le (by omega) z other]
  exact of_decide_eq_true (List.all_eq_true.mp check _ other)

end AtlasFrontier.GainSeventyTwo
