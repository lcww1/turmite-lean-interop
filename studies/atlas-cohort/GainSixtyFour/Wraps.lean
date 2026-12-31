import GainSixtyFour.Axis
import GainFiftySix.Continuation

/-! Six disjoint sets of neighbours require at least one extra
seven-departure cycle apiece. The argument uses only the sample,
the forbidden point immediately above it and the two endpoint cells. -/
namespace AtlasFrontier.GainSixtyFour
open TurmiteInterop Itinerary GainTwentyFour GainTwentyFour.Columns
open GainFiftySix (required)
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384
attribute [local irreducible] walk

/-- Each centre needs more visits than the two indicated neighbours
can supply at their least nonnegative residues. -/
def centres : List (Bool × Cell) :=
  [(true,(-174,90)),(true,(-174,91)),(true,(-171,91)),(true,(-173,92)),
   (false,(-171,93)),(false,(-169,93))]

def charged : List Cell :=
  [(-175,90),(-173,90),(-175,91),(-173,91),(-172,91),(-170,91),
   (-174,92),(-172,92),(-171,92),(-171,94),(-169,92)]

def others := sample.filter (fun z => decide (z ∉ charged))

private theorem split_sample : sample.Perm (charged ++ others) := by decide +kernel

theorem wrap {l h c a b d : Nat} (left : l % 7 = a) (right : h % 7 = b)
    (centre : c % 7 = d) (geometry : c ≤ l+h) (small : a+b < d) :
    a+b+7 ≤ l+h := by omega

private theorem sum_lower {u v : Cell → Nat} {zs : List Cell} (le : ∀ z ∈ zs, u z ≤ v z) :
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

/-- A necessary count for the 31 fixed phases, before the six stripe sites. -/
theorem six_wraps (f : Cell → Nat)
    (digits : ∀ z ∈ sample, f z % 7 = required z)
    (outside : f (-169,94) = 0)
    (adj : ∀ a z, (a,z) ∈ centres → f z ≤ f (Axis.lo a z) + f (Axis.hi a z)) :
    121 ≤ (sample.map f).sum := by
  have a : 8 ≤ f (-175,90) + f (-173,90) :=
    wrap (digits (-175,90) (by decide)) (digits (-173,90) (by decide))
      (digits (-174,90) (by decide)) (adj true (-174,90) (by decide)) (by decide)
  have b : 8 ≤ f (-175,91) + f (-173,91) :=
    wrap (digits (-175,91) (by decide)) (digits (-173,91) (by decide))
      (digits (-174,91) (by decide)) (adj true (-174,91) (by decide)) (by decide)
  have c : 11 ≤ f (-172,91) + f (-170,91) :=
    wrap (digits (-172,91) (by decide)) (digits (-170,91) (by decide))
      (digits (-171,91) (by decide)) (adj true (-171,91) (by decide)) (by decide)
  have d : 9 ≤ f (-174,92) + f (-172,92) :=
    wrap (digits (-174,92) (by decide)) (digits (-172,92) (by decide))
      (digits (-173,92) (by decide)) (adj true (-173,92) (by decide)) (by decide)
  have e : 10 ≤ f (-171,92) + f (-171,94) :=
    wrap (digits (-171,92) (by decide)) (digits (-171,94) (by decide))
      (digits (-171,93) (by decide)) (adj false (-171,93) (by decide)) (by decide)
  have last : f (-169,94) % 7 = 0 := by rw [outside]
  have g : 8 ≤ f (-169,92) + f (-169,94) :=
    wrap (digits (-169,92) (by decide)) last
      (digits (-169,93) (by decide)) (adj false (-169,93) (by decide)) (by decide)
  have h : 67 ≤ (others.map f).sum := by
    rw [show 67 = (others.map required).sum by decide +kernel]
    apply sum_lower
    intro z hz
    rw [← digits z (List.mem_filter.mp hz).1]
    exact Nat.mod_le _ _
  rw [same_sum (split_sample.map f),List.map_append,List.sum_append]
  simp only [charged,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem zero_rank {p : Nat → Cell} {z : Cell} {n : Nat} (off : ∀ i, i < n → p i ≠ z) :
    rank p z n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rank,ite_eq_right (Ne.symm (off n (by omega))),ih (fun i h => off i (by omega))]

/-- The guard excludes the northern neighbour of the last centre.
All six centre inequalities apply since the endpoints lie off the triples. -/
theorem sample_moves {s : State} {n : Nat} (start : s.cell = (34,-50))
    (stop : (walk w s n).cell = (-169,100)) (guard : Permitted s n)
    (digits : ∀ z ∈ sample, rank (pos w s) z n % 7 = required z) :
    121 ≤ (sample.map (fun z => rank (pos w s) z n)).sum := by
  refine six_wraps _ digits (zero_rank ?_) ?_
  · intro i hi eq
    have h := guard i hi
    rw [eq,show allow (-169,94) = false by decide] at h
    contradiction
  intro a z hz
  have bound : centres.all (fun k =>
      decide (90 ≤ k.2.2 ∧ k.2.2 ≤ 93)) = true := by decide
  have range : 90 ≤ z.2 ∧ z.2 ≤ 93 := of_decide_eq_true (List.all_eq_true.mp bound _ hz)
  apply Axis.neighbours
  · apply Axis.off <;> rw [start] <;> cases a <;>
      simp only [Axis.lo,Axis.hi,ite_true,Bool.false_eq_true,ite_false,ne_eq,Prod.ext_iff] <;> omega
  · apply Axis.off <;> rw [stop] <;> cases a <;>
      simp only [Axis.lo,Axis.hi,ite_true,Bool.false_eq_true,ite_false,ne_eq,Prod.ext_iff] <;> omega

end AtlasFrontier.GainSixtyFour
