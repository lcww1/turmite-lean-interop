import Mega100.Comparisons
import LastFailure.Local
import LastFailure.Profiles

/-! The six northeast corners of the departure hull before the first
rectangle success. The supporting departures for the two coordinates
can be different. Keep the copy number when counting obstructions. -/
namespace AtlasFrontier.Mega100.Times
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band a0 a208)
open TurmiteInterop.Itinerary (scale)
open LastFailure Rectangle
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 32000000
set_option Elab.async false
attribute [local irreducible] orbit

def east (i : Nat) : Int := if i < 36 then -299 else if i < 122 then -300 else -301
def north (i : Nat) : Int :=
  if i < 3 then -182 else if i < 205 then -183 else if i < 211 then -184 else -185

structure Span where
  lo : Nat
  stop : Nat
  x : Int
  y : Int

def spans : List Span := [
  ⟨0,3,-299,-182⟩, ⟨3,36,-299,-183⟩, ⟨36,122,-300,-183⟩,
  ⟨122,205,-301,-183⟩, ⟨205,211,-301,-184⟩, ⟨211,244,-301,-185⟩]

def path := ((Local.record band 208 a0).getD ([],a0)).1
def twice := path ++ path.map (shift (-2,-2) 1)
def four := twice ++ twice.map (shift (-4,-4) 1)

theorem recorded : Local.record band 208 a0 = some (path,a208) := by decide +kernel

def Span.valid (g : Span) : Bool :=
  let every := slice four g.lo (g.stop-1+208)
  let common := slice four (g.stop-1) (g.lo+208)
  (every.all fun z => decide (z.1 ≤ g.x ∧ z.2 ≤ g.y)) &&
  (common.any fun z => decide (z.1 = g.x)) &&
  (common.any fun z => decide (z.2 = g.y))

theorem extrema : spans.all Span.valid = true := by decide +kernel

theorem cover : ((List.range 244).all fun i =>
    spans.any fun g => decide (g.lo ≤ i ∧ i < g.stop ∧ g.x = east i ∧ g.y = north i)) = true :=
  by decide +kernel

variable (pre : Prior)
include pre

theorem path_ok : Path band.word 102375435 832 four := by
  have one := (Local.walk (entered pre) recorded).1
  have two := one.twice (translated pre)
  have tr : Translation.Events band.word (-4,-4) 416 102375435 :=
    ((clocks pre).event_lags (by decide)).mpr ⟨by decide,2,by decide,rfl,rfl⟩
  exact two.twice tr

/-- Every multiplier has the same two upper edges. The first period
attains them, and later periods move strictly southwest. -/
theorem faces {i m : Nat} {B : Panel} (hi : i < 244) (hm : 0 < m)
    (h : Hull band.word (102375435+i) (208*m) B) :
    B.west+B.width = east i + 1 ∧ B.south+B.height = north i + 1 := by
  obtain ⟨g,hg,yes⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp cover _ (List.mem_range.mpr hi))
  obtain ⟨lo,stop,ex,ny⟩ := of_decide_eq_true yes
  have ok := List.all_eq_true.mp extrema _ hg
  simp only [Span.valid,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨all,a,ha,xa⟩,b,hb,yb⟩ := ok
  have walk := path_ok pre
  have witness (z) (mem : z ∈ slice four (g.stop-1) (g.lo+208)) : B.Inside z := by
    obtain ⟨j,hj,l,u,rfl⟩ := slice_mem.mp mem
    rw [walk.2,show 102375435+j = 102375435+i+(j-i) by omega]
    exact h.cover _ (by omega)
  have left := witness a ha
  have right := witness b hb
  have bound (t : Nat) (_ht : t < 208*m) :
      (orbit band.word (102375435+i+t)).cell.1 ≤ g.x ∧
      (orbit band.word (102375435+i+t)).cell.2 ≤ g.y := by
    have mod := Nat.mod_lt t (by decide : 0 < 208)
    have inRange : i+t%208 < four.length := by rw [walk.1]; omega
    have le := all _ (slice_mem.mpr ⟨i+t%208,inRange,by omega,by omega,rfl⟩)
    rw [walk.2,← Nat.add_assoc] at le
    have eq : (orbit band.word (102375435+i+t)).cell =
        shift (-2,-2) (t/208) (orbit band.word (102375435+i+t%208)).cell := by
      have u := congrArg Reading.cell (repeat_observe (translated pre)
        (102375435+i+t%208) (by omega) (t/208))
      rw [Nat.add_assoc (102375435+i),Nat.mod_add_div] at u
      exact u
    rw [eq]
    simp only [shift]
    omega
  have closed : BoxClosed (fun z => z.1 ≤ g.x ∧ z.2 ≤ g.y) := by
    intro a b c e z ha hb hc he hz
    exact ⟨Int.le_trans hz.2.1 hb.1,Int.le_trans hz.2.2.2 he.2⟩
  have u := h.minimal _ closed bound (B.west+B.width-1,B.south+B.height-1)
    (by simp only [Panel.Inside] at left ⊢; omega)
  simp only [Panel.Inside] at left right u
  omega

/-- In copy zero the complete set is a clipped part of the 3 × 4 patch.
No site in this patch lies to the west or south of the box. -/
theorem base_clashes (i m : Nat) (hm : 0 < m) (z : Cell) (l r : Nat) :
    Clash band.word (102375435+i) (208*m) (scale (-2,-2) m) 0 z l r ↔
      i < 244 ∧ -301 ≤ z.1 ∧ z.1 ≤ east i ∧ -185 ≤ z.2 ∧ z.2 ≤ north i ∧
      l = left z ∧ r = right m z := by
  have lo : 102375435 ≤ 102375435+i := by omega
  by_cases hi : i < 244
  · have ex : east i ≤ -299 := by unfold east; split <;> first | omega | split <;> omega
    have ny : north i ≤ -182 := by unfold north; split <;> first | omega | split <;> first | omega | split <;> omega
    constructor
    · rintro ⟨⟨B,h,x,hx,rfl⟩,bad⟩
      rw [shift_zero] at bad ⊢
      obtain ⟨e,n⟩ := faces pre hi hm h
      have upper : x.1 ≤ east i ∧ x.2 ≤ north i := by unfold Panel.Inside at hx; omega
      obtain ⟨mem,pair⟩ := (comparisons pre lo hm (z := x) (by unfold domain; omega) l r).mp bad
      exact ⟨hi,mem.1,upper.1,mem.2.2.1,upper.2,pair⟩
    · rintro ⟨_,a,b,c,d,pair⟩
      obtain ⟨B,h⟩ := hull_exists band.word (102375435+i) (show 0 < 208*m by omega)
      obtain ⟨e,n⟩ := faces pre hi hm h
      have lower := required pre lo (by omega) (show 208 ≤ 208*m by omega) h.cover
      have mem : B.Inside z := by simp only [Panel.Inside] at lower ⊢; omega
      refine ⟨⟨B,h,z,mem,shift_zero _ _⟩,?_⟩
      exact (comparisons pre lo hm (z := z) (by unfold domain; omega) l r).mpr
        ⟨by simp only [Panel.Inside,patch]; omega,pair⟩
  have good := (rectangle_lags pre (102375435+i) (208*m) _).mpr
    ⟨by omega,m,hm,rfl,rfl⟩
  obtain ⟨B,h⟩ := good
  exact iff_of_false ((Clash.free h.readings h.positive h.moves).mp ⟨B,h⟩ 0 z l r)
    (fun bad => hi bad.1)

/-- Copy j has the *same physical sites* and ordered phase pairs as copy
zero at the advanced start. Different copy indices can give the same pair. -/
theorem clashes (i m j : Nat) (hm : 0 < m) (z : Cell) (l r : Nat) :
    Clash band.word (102375435+i) (208*m) (scale (-2,-2) m) j z l r ↔
      let t := i + 208*m*j
      t < 244 ∧ -301 ≤ z.1 ∧ z.1 ≤ east t ∧ -185 ≤ z.2 ∧ z.2 ≤ north t ∧
      l = left z ∧ r = right m z := by
  have tr : Translation.Events band.word (scale (-2,-2) m) (208*m) (102375435+i) :=
    ((clocks pre).event_lags (by omega)).mpr ⟨by omega,m,hm,rfl,rfl⟩
  have h := Clash.transfer tr (by omega) j 0 z l r
  rw [Nat.add_zero,Nat.add_assoc] at h
  exact h.trans (base_clashes pre _ _ hm _ _ _)

theorem overlaps (i m j : Nat) (hm : 0 < m) (z : Cell) :
    (∃ l r, Clash band.word (102375435+i) (208*m) (scale (-2,-2) m) (j+1) z l r) ↔
      m = 1 ∧ j = 0 ∧ ((i < 36 ∧ z = (-301,-185)) ∨ (i < 3 ∧ z = (-301,-184))) := by
  constructor
  · rintro ⟨l,r,c⟩
    obtain ⟨lt,a,b,d,e,_⟩ := (clashes pre _ _ _ hm _ _ _).mp c
    rw [Nat.mul_assoc] at lt
    have ge := Nat.mul_le_mul_left m (show 1 ≤ j+1 by omega)
    have em : m = 1 := by omega
    subst m
    simp only [Nat.one_mul] at lt
    have ej : j = 0 := by omega
    subst j
    refine ⟨rfl,rfl,?_⟩
    simp only [east,north,Prod.ext_iff] at b e ⊢
    simp only [ite_eq_right (show ¬i + 208*1*(0+1) < 36 by omega),
      ite_eq_right (show ¬i + 208*1*(0+1) < 122 by omega),
      ite_eq_right (show ¬i + 208*1*(0+1) < 3 by omega),
      ite_eq_right (show ¬i + 208*1*(0+1) < 205 by omega)] at b e
    split at e <;> omega
  · rintro ⟨rfl,rfl,mem⟩
    refine ⟨left z,right 1 z,(clashes pre _ _ _ hm _ _ _).mpr ?_⟩
    rcases mem with ⟨lt,rfl⟩ | ⟨lt,rfl⟩ <;>
      simp only [east,north,and_true] <;> repeat' first | omega | split

/-- Enumerate each possible physical site once, before assigning a copy. -/
def sites (i : Nat) : List Cell :=
  patch.cells.filter fun z => decide (i < 244 ∧
    -301 ≤ z.1 ∧ z.1 ≤ east i ∧ -185 ≤ z.2 ∧ z.2 ≤ north i)

omit pre in
theorem distinct_sites (i : Nat) : (sites i).Nodup :=
  (by decide +kernel : patch.cells.Nodup).sublist List.filter_sublist

omit pre in
theorem visible {i : Nat} {z : Cell} : z ∈ sites i ↔
    i < 244 ∧ -301 ≤ z.1 ∧ z.1 ≤ east i ∧ -185 ≤ z.2 ∧ z.2 ≤ north i := by
  rw [sites,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨patch.covers ?_,h⟩⟩
  simp only [Panel.Inside,patch]
  unfold east north at h
  repeat' first | omega | split at h

/-- Independent of multiplier, every physical clash can be seen in copy zero. -/
theorem physical (i m : Nat) (hm : 0 < m) (z : Cell) :
    (∃ j l r, Clash band.word (102375435+i) (208*m) (scale (-2,-2) m) j z l r) ↔
      z ∈ sites i := by
  rw [visible]
  constructor
  · rintro ⟨j,l,r,h⟩
    obtain ⟨lt,a,b,c,d,_⟩ := (clashes pre _ _ _ hm _ _ _).mp h
    refine ⟨by omega,a,?_,c,?_⟩
    · unfold east at b ⊢
      repeat' first | omega | split at b | split
    · unfold north at d ⊢
      repeat' first | omega | split at d | split
  · rintro ⟨lt,a,b,c,d⟩
    exact ⟨0,left z,right m z,(base_clashes pre _ _ hm _ _ _).mpr ⟨lt,a,b,c,d,rfl,rfl⟩⟩

omit pre in
/-- At multiplier one, offset i contributes the sites at i and again
those at i+208. The overlap theorem excludes every larger copy number. -/
theorem totals :
    ((List.range 244).map fun i => (sites i).length).sum = 1143 ∧
    ((List.range 244).map fun i => (sites (i+208)).length).sum = 39 ∧
    ((List.range 244).map fun i => (sites i).length + (sites (i+208)).length).sum = 1182 :=
  by decide +kernel

end AtlasFrontier.Mega100.Times
