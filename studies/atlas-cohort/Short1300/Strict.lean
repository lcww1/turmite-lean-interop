import Short1300.Transfer
import Short62.LRRRLLRLRLLLRRRR
import Short18.LRLRRLRR
import Short62.LLLLLRLRLRL

/-! Strictness at the two lower levels. All three examples reuse
existing blank-start certificates. -/
namespace AtlasFrontier.Short1300
open TurmiteInterop TurmiteInterop.Itinerary LastFailure Mask
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

private theorem positions {w : TurmiteLean.Highways.Word} {T p : Nat} {xs : List Cell}
    (h : LastFailure.Path w T p xs) :
    xs = (List.range p).map fun i => pos (PowerTransfer.word w) blank (T+i) := by
  have link (i : Nat) :
      TurmiteLean.Highways.Frontier.runFrom w TurmiteLean.Highways.blank i =
      TurmiteLean.Highways.orbit w i := by
    have e := TurmiteLean.Highways.Frontier.run_orbit w 0 i
    rw [Nat.zero_add] at e
    exact e
  apply List.ext_getElem
  · simp only [h.1,List.length_map,List.length_range]
  intro i hi _
  rw [List.getElem_map,List.getElem_range,h.2]
  exact (congrArg TurmiteLean.Highways.State.cell (link _)).symm.trans
    (physical w TurmiteLean.Highways.blank _).symm

namespace OneMask
open Short62.LRRRLLRLRLLLRRRR

abbrev w := ant band

def cycle : Plan w blank :=
  ⟨1655,112,(-2,2),valid_blank _,by decide,by decide,
    proved.classified.translates,proved.classified.least.2⟩

def keys := path.reverse.map (driftKey (-2,2))

theorem down : Down cycle.v (-1,1) := by unfold Down; decide

theorem exact_keys : cycle.keys = keys := by
  have traced : LastFailure.Path band.word 1655 112 path := trace_sound seg1655 (by decide +kernel)
  rw [keys,positions traced]
  rfl

def options (x q : Int) := Short19.phases w (keys.count (x,q-x)) 0

theorem address (x y : Int) : choices cycle (x,y) = options (x%2) (x+y) := by
  have eq : driftKey (-2,2) (x,y) = (x%2,x+y-x%2) := by
    simp only [driftKey,copyIndex,show ¬ ((-2:Int)=0) by decide,ite_false,
      Int.ediv_neg,Prod.mk.injEq]
    constructor <;> omega
  rw [choices,amount,exact_keys]
  change Short19.phases w (keys.count (driftKey (-2,2) (x,y))) 0 = _
  rw [eq]
  rfl

theorem test : ∀ r : Fin 2, ∀ d : Fin 9,
    ((options r.val (d.val-4:Int)).all fun a => a == 0) = true ↔
      -2 ≤ (d.val-4:Int) ∧ (d.val-4:Int) ≤ 1 := by decide +kernel

theorem mask (x y : Int) : forced cycle (x,y) ↔ -2 ≤ x+y ∧ x+y ≤ 1 := by
  rw [forced,address]
  by_cases inside : -4 ≤ x+y ∧ x+y ≤ 4
  · let r : Fin 2 := ⟨(x%2).toNat,by omega⟩
    let d : Fin 9 := ⟨(x+y+4).toNat,by omega⟩
    have e : (r.val:Int) = x%2 := by dsimp [r];omega
    have f : (d.val:Int)-4 = x+y := by dsimp [d];omega
    have h := test r d
    rw [e,f] at h
    simpa only [List.all_eq_true,beq_iff_eq] using h
  have empty : keys.count (x%2,x+y-x%2) = 0 := by
    have ok : (keys.all fun k => decide (-4 ≤ k.1+k.2 ∧ k.1+k.2 ≤ 4)) = true :=
      by decide +kernel
    apply List.count_eq_zero_of_not_mem
    intro hr
    have b := of_decide_eq_true (List.all_eq_true.mp ok _ hr)
    dsimp at b
    omega
  rw [options,empty]
  have one : 1 ∈ Short19.phases w 0 0 := by decide +kernel
  exact ⟨fun h => (by decide : (1:Nat) ≠ 0) (h 1 one) |>.elim,fun h => by omega⟩

theorem every (n : Nat) : Period w (-1,1) n := by
  rw [period_iff cycle down]
  rintro ⟨x,y⟩
  simp only [move,shift,scale,mask]
  omega

/-- At x+y = -4, an even x is unvisited and its neighbour has one
departure. Neither cell is forced, yet phase one separates them. -/
theorem phases (n : Nat) : PalettePeriod w (-1,1) n ↔ 2 ∣ n := by
  constructor
  · intro h
    have witness := (palette_iff cycle down n).mp h (0,-4) 1
    have yes : 1 ∈ choices cycle (0,-4) := by rw [address];decide +kernel
    apply Classical.byContradiction
    intro odd
    have no : 1 ∉ options 1 (-4) := by decide +kernel
    have got := witness.mp yes
    simp only [move,shift,scale,address] at got
    apply no
    rw [show (0+(n:Int)*(-1))%2 = 1 by omega,
      show (0+(n:Int)*(-1))+(-4+(n:Int)*1) = -4 by omega] at got
    exact got
  exact fun d => visits_palette cycle down n (whole cycle down (m:=2) rfl d)

theorem visits (n : Nat) : VisitPeriod w (-1,1) n ↔ 2 ∣ n :=
  ⟨fun h => (phases n).mp (visits_palette cycle down n h),whole cycle down (m:=2) rfl⟩

end OneMask

namespace OnePalette
open Short18.LRLRRLRR

abbrev w := ant band

def cycle : Plan w blank :=
  ⟨129218,120,(2,2),valid_blank _,by decide,by decide,
    proved.classified.translates,proved.classified.least.2⟩

def keys := path.reverse.map (driftKey (2,2))

theorem down : Down cycle.v (1,1) := by unfold Down; decide

theorem exact_keys : cycle.keys = keys := by
  have traced : LastFailure.Path band.word 129218 120 path :=
    trace_sound seg129218 (by decide +kernel)
  rw [keys,positions traced]
  rfl

theorem address (x y : Int) :
    amount cycle (x,y) = keys.count (x%2,y-x+x%2) := by
  have eq : driftKey (2,2) (x,y) = (x%2,y-x+x%2) := by
    simp only [driftKey,copyIndex,show ¬ ((2:Int)=0) by decide,ite_false,Prod.mk.injEq]
    constructor <;> omega
  rw [amount,exact_keys]
  change keys.count (driftKey (2,2) (x,y)) = _
  rw [eq]

def colours (q : Int) :=
  if q < 7 ∨ 17 < q then List.range 8 else if q = 7 ∨ q = 17 then [0,2,5] else [0]

theorem test : ∀ r : Fin 2, ∀ d : Fin 11,
    Short19.phases w (keys.count ((r.val:Int),(d.val:Int)+7+r.val)) 0 =
      colours ((d.val:Int)+7) := by decide +kernel

theorem palette (x y : Int) : choices cycle (x,y) = colours (y-x) := by
  rw [choices,address]
  by_cases inside : 7 ≤ y-x ∧ y-x ≤ 17
  · let r : Fin 2 := ⟨(x%2).toNat,by omega⟩
    let d : Fin 11 := ⟨(y-x-7).toNat,by omega⟩
    have e : (r.val:Int) = x%2 := by dsimp [r];omega
    have f : (d.val:Int)+7 = y-x := by dsimp [d];omega
    have h := test r d
    rw [e,f] at h
    exact h
  have empty : keys.count (x%2,y-x+x%2) = 0 := by
    have ok : (keys.all fun k => decide (7 ≤ k.2-k.1 ∧ k.2-k.1 ≤ 17)) = true :=
      by decide +kernel
    apply List.count_eq_zero_of_not_mem
    intro hr
    have b := of_decide_eq_true (List.all_eq_true.mp ok _ hr)
    dsimp at b
    omega
  rw [empty,colours,ite_eq_left (by omega : y-x < 7 ∨ 17 < y-x)]
  decide +kernel

theorem every (n : Nat) : PalettePeriod w (1,1) n := by
  rw [palette_iff cycle down]
  rintro ⟨x,y⟩ a
  simp only [move,shift,scale,palette]
  rw [show y+(n:Int)*1-(x+(n:Int)*1) = y-x by omega]

theorem masks (n : Nat) : Period w (1,1) n := (every n).forced

/-- On y-x = 9 the counts alternate between seven and four, but
both numbers of departures force phase zero. -/
theorem visits (n : Nat) : VisitPeriod w (1,1) n ↔ 2 ∣ n := by
  constructor
  · intro h
    have witness := (visits_iff cycle down n).mp h (0,9)
    apply Classical.byContradiction
    intro odd
    have a : amount cycle (0,9) = 7 := by rw [address];decide +kernel
    have b : keys.count (1,10) = 4 := by decide +kernel
    have c : amount cycle (move (1,1) n (0,9)) = 4 := by
      simp only [move,shift,scale,address]
      rw [show (0+(n:Int)*1)%2 = 1 by omega,
        show 9+(n:Int)*1-(0+(n:Int)*1)+1 = 10 by omega]
      exact b
    omega
  exact whole cycle down (m:=2) rfl

end OnePalette

namespace TwoPalettes
open Short62.LLLLLRLRLRL

abbrev w := ant band

def cycle : Plan w blank :=
  ⟨2772,196,(-2,-2),valid_blank _,by decide,by decide,
    proved.classified.translates,proved.classified.least.2⟩

def keys := path.reverse.map (driftKey (-2,-2))

theorem down : Down cycle.v (-1,-1) := by unfold Down; decide

theorem exact_keys : cycle.keys = keys := by
  have traced : LastFailure.Path band.word 2772 196 path := trace_sound seg2772 (by decide +kernel)
  rw [keys,positions traced]
  rfl

theorem address (x y : Int) :
    amount cycle (x,y) = keys.count (x%2,y-x+x%2) := by
  have eq : driftKey (-2,-2) (x,y) = (x%2,y-x+x%2) := by
    simp only [driftKey,copyIndex,show ¬ ((-2:Int)=0) by decide,ite_false,
      Int.ediv_neg,Prod.mk.injEq]
    constructor <;> omega
  rw [amount,exact_keys]
  change keys.count (driftKey (-2,-2) (x,y)) = _
  rw [eq]

def colours (r q : Int) :=
  if q < -5 ∨ 3 < q then List.range 11 else
  if q = -5 then [0,1,2,3,10] else
  if q = -4 then [0,1,10] else
  if q = 3 then (if r = 0 then [0,1,10] else [0,1,2,10]) else [0]

theorem test : ∀ r : Fin 2, ∀ d : Fin 9,
    let n := keys.count ((r.val:Int),(d.val:Int)-5+r.val)
    0 < n ∧ Short19.phases w n 0 = colours r.val ((d.val:Int)-5) := by decide +kernel

theorem profile (x y : Int) :
    (0 < amount cycle (x,y) ↔ -5 ≤ y-x ∧ y-x ≤ 3) ∧
    choices cycle (x,y) = colours (x%2) (y-x) := by
  rw [choices,address]
  by_cases inside : -5 ≤ y-x ∧ y-x ≤ 3
  · let r : Fin 2 := ⟨(x%2).toNat,by omega⟩
    let d : Fin 9 := ⟨(y-x+5).toNat,by omega⟩
    have e : (r.val:Int) = x%2 := by dsimp [r];omega
    have f : (d.val:Int)-5 = y-x := by dsimp [d];omega
    have h := test r d
    rw [e,f] at h
    exact ⟨iff_of_true h.1 inside,h.2⟩
  have empty : keys.count (x%2,y-x+x%2) = 0 := by
    have ok : (keys.all fun k => decide (-5 ≤ k.2-k.1 ∧ k.2-k.1 ≤ 3)) = true :=
      by decide +kernel
    apply List.count_eq_zero_of_not_mem
    intro hr
    have b := of_decide_eq_true (List.all_eq_true.mp ok _ hr)
    dsimp at b
    omega
  rw [empty,colours,ite_eq_left (by omega : y-x < -5 ∨ 3 < y-x)]
  exact ⟨by omega,by decide +kernel⟩

theorem mask (x y : Int) : forced cycle (x,y) ↔ -3 ≤ y-x ∧ y-x ≤ 2 := by
  rw [forced,(profile x y).2,colours]
  by_cases mid : -3 ≤ y-x ∧ y-x ≤ 2
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega)]
    exact iff_of_true (by simp) mid
  have hit : (1:Nat) ∈ colours (x%2) (y-x) := by
    unfold colours
    repeat' first | split | (solve | decide | omega)
  exact iff_of_false (fun h => (by decide : (1:Nat) ≠ 0) (h 1 hit)) mid

/-- All cells of the strip are visited. Even on its top diagonal both
parities are visited and flexible, but only odd columns allow phase two. -/
theorem physical :
    ∃ N, ∀ x y : Int, x ≤ -(N:Int) →
      (Seen w (x,y) 0 ↔ -5 ≤ y-x ∧ y-x ≤ 3) ∧
      (Fixed w (x,y) ↔ -3 ≤ y-x ∧ y-x ≤ 2) ∧
      (∀ a, Available w (x,y) a ↔ a ∈ colours (x%2) (y-x)) := by
  obtain ⟨N,h⟩ := eventual cycle down
  refine ⟨N,fun x y hx => ?_⟩
  obtain ⟨visits,allowed,zero⟩ := h (x,y) hx
  exact ⟨(visits 0).trans (profile x y).1,zero.trans (mask x y),fun a => by
    rw [allowed a,(profile x y).2]⟩

theorem every (n : Nat) : Period w (-1,-1) n := by
  rw [period_iff cycle down]
  rintro ⟨x,y⟩
  simp only [move,shift,scale,mask]
  omega

theorem phases (n : Nat) : PalettePeriod w (-1,-1) n ↔ 2 ∣ n := by
  constructor
  · intro h
    have witness := (palette_iff cycle down n).mp h (0,3) 2
    apply Classical.byContradiction
    intro odd
    rw [(profile 0 3).2] at witness
    simp only [move,shift,scale] at witness
    rw [(profile _ _).2,show (0+(n:Int)*(-1))%2 = 1 by omega,
      show 3+(n:Int)*(-1)-(0+(n:Int)*(-1)) = 3 by omega] at witness
    exact (by decide : 2 ∉ colours 0 3) (witness.mpr (by decide))
  exact fun d => visits_palette cycle down n (whole cycle down (m:=2) rfl d)

theorem visits (n : Nat) : VisitPeriod w (-1,-1) n ↔ 2 ∣ n :=
  ⟨fun h => (phases n).mp (visits_palette cycle down n h),whole cycle down (m:=2) rfl⟩

end TwoPalettes

end AtlasFrontier.Short1300
