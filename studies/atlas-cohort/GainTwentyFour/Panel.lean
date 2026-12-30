import GainTwentyFour.Onsets
import Corner.Region

/-! Tim McNamara's translated rectangle, allowing a specified initial
tape. The regional argument adapts Corner.Region to finite seeds. -/
namespace AtlasFrontier.GainTwentyFour
open TurmiteInterop
open TurmiteLean.Highways.Frontier (Panel)
set_option autoImplicit false
set_option maxRecDepth 65536

abbrev slide := TurmiteLean.Highways.Frontier.shift

structure SeedRectangle (v : Word) (s : State) (t p : Nat) (d : Cell) (W : Panel) : Prop where
  positive : 0 < p
  moves : d ≠ (0,0)
  inside : ∀ j, j < p → W.Inside (pos v s (t+j))
  cell : pos v s (t+p) = slide d 1 (pos v s t)
  heading : dir v s (t+p) = dir v s t
  overlap : ∀ z, W.Inside z → W.Inside (slide d 1 z) →
    ink v s (t+p) (slide d 1 z) = ink v s t z
  leading : ∀ z, W.Inside z → ¬ W.Inside (slide d 1 z) → ink v s t z = 0
  ahead : ∀ z, W.Inside z → ∀ k, ¬ W.Inside (slide d k z) → ink v s t (slide d k z) = 0

namespace SeedRectangle
open TurmiteLean.Highways.Frontier (next_shift)
variable {v : Word} {s : State} {t p : Nat} {d : Cell} {W : Panel}

private theorem fixed (inside : ∀ j, j < p → W.Inside (pos v s (t+j)))
    (z : Cell) (off : ¬ W.Inside z) (j : Nat) (hj : j ≤ p) :
    ink v s (t+j) z = ink v s t z := by
  induction j with
  | zero => rfl
  | succ i ih =>
    have ne : z ≠ pos v s (t+i) := fun h => off (h.symm ▸ inside i hj)
    rw [Nat.add_succ,next_ink,ite_eq_right ne,ih (by omega)]

theorem agrees (r : SeedRectangle v s t p d W) (z : Cell) (hz : W.Inside z) :
    ink v s (t+p) (slide d 1 z) = ink v s t z := by
  by_cases next : W.Inside (slide d 1 z)
  · exact r.overlap _ hz next
  rw [fixed r.inside _ next p (by omega),r.ahead z hz 1 next,r.leading _ hz next]

theorem slide_one (d z : Cell) : slide d 1 z = shift d z := by
  simp [slide,TurmiteLean.Highways.Frontier.shift,shift]

private theorem join (v : Word) (s : State) (t i : Nat) :
    walk v (walk v s t) i = walk v s (t+i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (step v) ih

/-- The entire translated sweep agrees across the first boundary. -/
private theorem initial_sweep (r : SeedRectangle v s t p d W)
    (x : Cell) (hx : W.Inside x) (k : Nat) :
    ink v s (t+p) (slide d 1 (slide d k x)) = ink v s t (slide d k x) := by
  by_cases inside : W.Inside (slide d k x)
  · exact r.agrees _ inside
  have next : slide d 1 (slide d k x) = slide d (k+1) x := next_shift _ _ _
  have off : ¬ W.Inside (slide d (k+1) x) := by
    rw [← next]
    exact fun e => inside (Rectangle.adjacent _ hx e)
  rw [next,fixed r.inside _ off p (by omega),r.ahead _ hx _ off,r.ahead _ hx _ inside]

/-- A seeded rectangle implies translation of all future readings. -/
theorem repeats (r : SeedRectangle v s t p d W) : Repeats v s t p d := by
  let R (z : Cell) := ∃ x k, W.Inside x ∧ slide d k x = z
  have resume (j : Nat) (le : t ≤ j) :
      R (pos v s j) ∧ pos v s (j+p) = shift d (pos v s j) ∧
      dir v s (j+p) = dir v s j ∧
      ∀ z, R z → ink v s (j+p) (shift d z) = ink v s j z := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      have within : R (pos v s j) := by
        by_cases start : j < t+p
        · refine ⟨_,0,r.inside (j-t) (by omega),?_⟩
          simp [slide,Nat.add_sub_of_le le]
        obtain ⟨⟨x,k,mem,eq⟩,atHead,_⟩ := ih (j-p) (by have := r.positive; omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : p ≤ j)] at atHead
        refine ⟨x,k+1,mem,?_⟩
        rw [atHead,← eq,← slide_one]
        exact (next_shift _ _ _).symm
      refine ⟨within,?_⟩
      rcases Nat.eq_or_lt_of_le le with rfl | later
      · refine ⟨r.cell.trans (slide_one _ _),r.heading,?_⟩
        rintro z ⟨x,k,mem,rfl⟩
        rw [← slide_one]
        exact initial_sweep r _ mem k
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      obtain ⟨mem,whereAt,facing,phases⟩ := ih j (by omega) (by omega)
      have oldEq : old v s (j+p) = old v s j := by
        change ink v s (j+p) (pos v s (j+p)) = ink v s j (pos v s j)
        rw [whereAt,phases _ mem]
      have turned : dir v s (j+p+1) = dir v s (j+1) := by
        rw [next_dir,next_dir v s j,oldEq,facing]
      rw [Nat.add_right_comm j 1 p]
      refine ⟨?_,turned,?_⟩
      · rw [next_pos,next_pos v s j,whereAt,turned,shift_neighbour]
      intro z hz
      rw [next_ink,next_ink v s j,whereAt,oldEq,phases _ hz]
      by_cases eq : z = pos v s j
      · simp [eq]
      rw [ite_eq_right eq,ite_eq_right (mt (shift_injective d) eq)]
  intro j le
  obtain ⟨mem,loc,face,phase⟩ := resume j le
  refine ⟨loc,face,?_⟩
  change ink v s (j+p) (pos v s (j+p)) = ink v s j (pos v s j)
  rw [loc,phase _ mem]

private theorem eventually_blank (finite : Painted s) (moves : d ≠ (0,0)) (t : Nat) (z : Cell) :
    ∃ m : Nat, ∀ k, m ≤ k → ink v s t (slide d k z) = 0 := by
  have inj (i j : Nat) (eq : slide d i z = slide d j z) : i = j := by
    simp [slide,TurmiteLean.Highways.Frontier.shift,Int.mul_comm] at eq
    apply Int.ofNat_inj.mp
    by_cases x : d.1 = 0
    · exact Int.eq_of_mul_eq_mul_left (fun y => moves (Prod.ext x y)) (by simpa [Int.mul_comm] using eq.2)
    exact Int.eq_of_mul_eq_mul_left x (by simpa [Int.mul_comm] using eq.1)
  have away (xs : List Cell) : ∃ m : Nat, ∀ k, m ≤ k → slide d k z ∉ xs := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨m,h⟩ := ih
      by_cases hit : ∃ j, slide d j z = x
      · obtain ⟨j,rfl⟩ := hit
        refine ⟨max m (j+1),?_⟩
        intro k hk
        rw [List.mem_cons,not_or]
        exact ⟨fun e => Nat.ne_of_gt (by omega : k > j) (inj k j e),h k (by omega)⟩
      exact ⟨m,fun k hk => by simp [h k hk,show slide d k z ≠ x from fun e => hit ⟨k,e⟩]⟩
  obtain ⟨xs,off⟩ := painted_walk v finite t
  obtain ⟨m,h⟩ := away xs
  exact ⟨m,fun k hk => off _ (h k hk)⟩

theorem of_region {R : Cell → Prop} (finite : Painted s) (hp : 0 < p) (moves : d ≠ (0,0))
    (head : pos v s (t+p) = shift d (pos v s t) ∧ dir v s (t+p) = dir v s t)
    (forward : ∀ z, R z → ∀ n, R (slide d n z))
    (agrees : ∀ z, R z → ink v s (t+p) (slide d 1 z) = ink v s t z)
    (sub : ∀ z, W.Inside z → R z)
    (inside : ∀ j, j < p → W.Inside (pos v s (t+j))) :
    SeedRectangle v s t p d W := by
  have ahead (z : Cell) (hz : W.Inside z) (k : Nat) (off : ¬ W.Inside (slide d k z)) :
      ink v s t (slide d k z) = 0 := by
    obtain ⟨M,bound⟩ := eventually_blank (v := v) finite moves t z
    suffices aux : ∀ a j : Nat, M ≤ j+a → ¬ W.Inside (slide d j z) →
        ink v s t (slide d j z) = 0 from aux M k (by omega) off
    intro a
    induction a with
    | zero => exact fun j hj _ => bound _ hj
    | succ a ih =>
      intro j hj out
      have next : slide d 1 (slide d j z) = slide d (j+1) z := next_shift _ _ _
      have out' : ¬ W.Inside (slide d (j+1) z) := by
        rw [← next]
        exact fun e => out (Rectangle.adjacent _ hz e)
      have eq := agrees _ (forward z (sub z hz) j)
      rw [next,fixed inside _ out' p (by omega)] at eq
      exact eq.symm.trans (ih (j+1) (by omega) out')
  refine ⟨hp,moves,inside,head.1.trans (slide_one _ _).symm,head.2,
    fun z hz _ => agrees z (sub z hz),?_,ahead⟩
  intro z hz off
  have eq := agrees z (sub z hz)
  rw [fixed inside _ off p (by omega)] at eq
  exact eq.symm.trans (ahead z hz 1 off)

theorem resume (v : Word) (s : State) (n t p : Nat) (d : Cell) (W : Panel) :
    SeedRectangle v s (n+t) p d W ↔ SeedRectangle v (walk v s n) t p d W := by
  constructor <;> rintro ⟨a,b,c,e,f,g,h,i⟩ <;>
    refine ⟨a,b,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | simpa only [pos,join,Nat.add_assoc] using c
    | simpa only [pos,join,Nat.add_assoc] using e
    | simpa only [dir,join,Nat.add_assoc] using f
    | simpa only [ink,join,Nat.add_assoc] using g
    | simpa only [ink,join,Nat.add_assoc] using h
    | simpa only [ink,join,Nat.add_assoc] using i

open LastFailure.LLRRLLR

/-- On the blank LLRRLLR run this is precisely the study's original
rectangle predicate. -/
theorem blank_iff (t p : Nat) (d : Cell) (W : Panel) :
    SeedRectangle (ant band) blank t p d W ↔ Rectangle band.word t p d W := by
  have xy (n : Nat) : pos (ant band) blank n = (TurmiteLean.Highways.orbit band.word n).cell :=
    congrArg State.cell (GainSixteen.Ray.state_orbit n)
  have field (n : Nat) (z : Cell) :
      ink (ant band) blank n z = (TurmiteLean.Highways.orbit band.word n).symbols z :=
    congrArg (fun s => s.symbols z) (GainSixteen.Ray.state_orbit n)
  have turn (m n : Nat) : dir (ant band) blank m = dir (ant band) blank n ↔
      (TurmiteLean.Highways.orbit band.word m).heading = (TurmiteLean.Highways.orbit band.word n).heading := by
    change (GainSixteen.Ray.state m).heading = (GainSixteen.Ray.state n).heading ↔ _
    rw [GainSixteen.Ray.state_orbit,GainSixteen.Ray.state_orbit]
    simp only [PowerTransfer.state]
    cases (TurmiteLean.Highways.orbit band.word m).heading <;>
      cases (TurmiteLean.Highways.orbit band.word n).heading <;> decide
  constructor <;> rintro ⟨a,b,c,e,f,g,h,i⟩ <;>
    refine ⟨a,b,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | simpa only [xy] using c
    | simpa only [xy] using e
    | simpa only [turn] using f
    | simpa only [field] using g
    | simpa only [field] using h
    | simpa only [field] using i

end SeedRectangle
end AtlasFrontier.GainTwentyFour
