import Opposite.Approach
import Opposite.Edges
import Opposite.Windows
import Opposite.Patches

/-! Two primitive blank paths with the same drift per least period.
One loses the northeast corner and the other the southwest. -/
namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.Itinerary (scale)
open LastFailure Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit

namespace Short18.LLLLLRRRLLL

/-- Compare corner positions at every start on the translating tail.
Moving ahead one period and adding one period to the lag moves the
northeast corner two columns west and four rows north. -/
theorem corner_shift (S : Nat) (lo : 143356 ≤ S) (x y : Int) :
    axis.Edges band.word S (136*3) y (-x) ↔
      axis.Edges band.word (S+136) (136*4) (y+4) (-(x-2)) := by
  have h := solver.tail.offset (H:=y) (L:= -x) lo (m:=3) (by decide) 1 1
  rw [show -(x-2) = -x+2 by omega]
  exact h

/-- This is a statement about the same two physical marks for all
eligible starts. The second is not the drift translate of the first. -/
theorem paired_marks (S : Nat) (lo : 143405 ≤ S) :
    axis.Blocker band.word S 136 3 0 (-30,14) ↔
      axis.Blocker band.word (S+136) 136 4 0 (-32,18) := by
  have first := solver.boundary.marked (-30,14) (by decide)
  have second := solver.boundary.marked (-32,18) (by decide)
  exact solver.tail.offset_blocker (by omega) lo (m:=3) (by decide) 1 1
    (by decide) (by decide) first.1 first.2 second.1 second.2 (by decide) (by decide)

/-- Both interrupted intervals have residues 25 through 48. The time
domain starts at the first pass for the three-period test. -/
theorem paired_gaps (S : Nat) (lo : 143405 ≤ S) :
    (¬ Pass 3 S ↔ 143517 ≤ S ∧ S < 143541) ∧
    (¬ Pass 4 (S+136) ↔ 143517 ≤ S ∧ S < 143541) ∧
    shift (-2,2) 1 (-30,14) ≠ (-32,18) := by
  rw [exact_schedule 3 S (by decide),exact_schedule 4 (S+136) (by decide)]
  refine ⟨?_,?_,by decide⟩ <;> simp [waitFor] <;> omega

end Short18.LLLLLRRRLLL

namespace Opposite

/-- A necessary condition for the selected corner, stated directly on
physical departures. NE means upper bounds on both coordinates. SW means
lower bounds on both. A point in the original tight box satisfying the
bounds is necessarily the corresponding corner. -/
def Extreme (ne : Bool) (w : Word) (S q : Nat) (z : Cell) : Prop :=
  ∀ i, i < q →
    let v := (orbit w (S+i)).cell
    if ne then v.1 ≤ z.1 ∧ v.2 ≤ z.2 else z.1 ≤ v.1 ∧ z.2 ≤ v.2

/-- Is there a field discrepancy at this corner of the original box? -/
def Hit (ne : Bool) (w : Word) (S q : Nat) (v : Cell) : Prop :=
  ∃ z l r, Clash w S q v 0 z l r ∧ Extreme ne w S q z

section
open Short18.LLLLLRRRLLL

theorem northeast (ne : Bool) (S : Nat) (lo : 143517 ≤ S) (hi : S < 143541) :
    Hit ne band.word S (136*3) (scale (-2,2) 3) ↔ ne = true := by
  obtain ⟨e,off,_⟩ := window3.corner S lo hi
  constructor
  · rintro ⟨z,l,r,hit,ex⟩
    obtain ⟨_,rfl,_,_⟩ := (window3.only S lo hi _ _ _ _).mp hit
    cases ne with
    | true => rfl
    | false =>
      have b := e.bounds 0 (by decide)
      have f := ex 0 (by decide)
      have not_read := solver.tail.never S (by omega)
      simp [axis,Diagonal.idle,Diagonal.X,Diagonal.Y,Diagonal.rawX,
        Diagonal.rawY,Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy] at b f not_read
      omega
  · rintro rfl
    refine ⟨_,_,_,(window3.only S lo hi _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩,?_⟩
    intro i hi
    have b := e.bounds i hi
    simp [axis,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy] at b ⊢
    omega
end

section
open Short18.LLRLRRLLLLLLRL

theorem southwest (ne : Bool) (S : Nat) (lo : 165804 ≤ S) (hi : S < 165850) :
    Hit ne band.word S (260*15) (scale (-2,2) 15) ↔ ne = false := by
  obtain ⟨e,off,_⟩ := window15.corner S lo hi
  constructor
  · rintro ⟨z,l,r,hit,ex⟩
    obtain ⟨_,rfl,_,_⟩ := (window15.only S lo hi _ _ _ _).mp hit
    cases ne with
    | false => rfl
    | true =>
      have b := e.bounds 0 (by decide)
      have f := ex 0 (by decide)
      have not_read := solver.tail.never S (by omega)
      simp [axis,Diagonal.idle,Diagonal.X,Diagonal.Y,Diagonal.rawX,
        Diagonal.rawY,Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy] at b f not_read
      omega
  · rintro rfl
    refine ⟨_,_,_,(window15.only S lo hi _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩,?_⟩
    intro i hi
    have b := e.bounds i hi
    simp [axis,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy] at b ⊢
    omega
end

/-- Give a proposed selector the exact drift over the least observation
period. Ask for an answer only at genuine losses with at least one
of the two named corners in disagreement. -/
def Selects (choose : Cell → Bool) : Prop :=
  ∀ (w : Word) (T p : Nat) (d : Cell),
    AtlasCohort.primitive w.turns = true → 0 < p → d ≠ (0,0) →
    (∀ S q v, 0 < q → (Translation.Events w v q S ↔ T ≤ S ∧ Allowed p d q v)) →
    ∀ m S, 0 < m → Gap (fun s => Good w s (p*m) (scale d m)) T S →
    (∃ side, Hit side w S (p*m) (scale d m)) →
    Hit (choose d) w S (p*m) (scale d m)

open Short18 in
theorem no_drift_selector : ¬ ∃ choose, Selects choose := by
  rintro ⟨choose,predict⟩
  have north := northeast (choose (-2,2)) 143517 (by decide) (by decide)
  have south := southwest (choose (-2,2)) 165804 (by decide) (by decide)
  have n := north.mp (predict LLLLLRRRLLL.band.word 143356 136 (-2,2)
    LLLLLRRRLLL.proved.primitive (by decide) (by decide)
    (fun _ _ _ h => LLLLLRRRLLL.proved.observations h)
    3 143517 (by decide) ((LLLLLRRRLLL.gaps 3 143517 (by decide)).mpr (by decide))
    ⟨true,(northeast true 143517 (by decide) (by decide)).mpr rfl⟩)
  have s := south.mp (predict LLRLRRLLLLLLRL.band.word 165334 260 (-2,2)
    LLRLRRLLLLLLRL.proved.primitive (by decide) (by decide)
    (fun _ _ _ h => LLRLRRLLLLLLRL.proved.observations h)
    15 165804 (by decide) ((LLRLRRLLLLLLRL.gaps 15 165804 (by decide)).mpr (by decide))
    ⟨false,(southwest false 165804 (by decide) (by decide)).mpr rfl⟩)
  exact (by decide : true ≠ false) (n.symm.trans s)

/-! A separate, conditional result for a single primitive trajectory. -/
namespace SameRule
open LastFailure.Switch

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

variable {T : Nat} (hit : Entrance T)
include hit

theorem north_only (side : Bool) (i : Nat) (win : 8 ≤ i ∧ i < 122) :
    Hit side band.word (T+i) (124*1) (scale (2,-2) 1) ↔ side = true := by
  obtain ⟨row,mem,here⟩ := (coverage 1 i).1.mpr ⟨rfl,win⟩
  obtain ⟨⟨e,off,value⟩,ink,test⟩ := Switch.northeast hit mem here
  constructor
  · rintro ⟨x,l,r,bad,ext⟩
    cases side with
    | true => rfl
    | false =>
      have off' := ((test _ _ _ _).mp bad).2.2.2.2.1
      have active := (sides hit).first.never (T+i) (by omega)
      have h := ext 0 (by decide)
      simp [upper,Diagonal.idle,Diagonal.X,Diagonal.Y,Diagonal.rawX,
        Diagonal.rawY,Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy] at off' active h
      omega
  · rintro rfl
    have q := (sides hit).first.inside
    obtain ⟨a,_,x⟩ := e.right
    obtain ⟨b,_,y⟩ := e.floor
    have loc : upper.Q row.cell :=
      ⟨x ▸ (q (T+i+a) (by omega)).1,y ▸ (q (T+i+b) (by omega)).2⟩
    rw [(sides hit).first.fixed off (by omega)] at value
    refine ⟨row.cell,row.phase,0,(test _ _ _ _).mpr
      ⟨rfl,rfl,ink,value,off,loc,by omega,by omega⟩,?_⟩
    intro j hj
    have bound := e.bounds j hj
    simp [upper,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy] at bound ⊢
    omega

theorem south_only (side : Bool) (m i : Nat)
    (win : (m = 4 ∧ 273 ≤ i ∧ i < 357) ∨ (m = 5 ∧ 149 ≤ i ∧ i < 357)) :
    Hit side band.word (T+i) (124*m) (scale (2,-2) m) ↔ side = false := by
  obtain ⟨row,mem,here⟩ := (coverage m i).2.mpr win
  obtain ⟨⟨e,off,value⟩,ink,test⟩ := Switch.southwest hit mem here
  constructor
  · rintro ⟨x,l,r,bad,ext⟩
    cases side with
    | false => rfl
    | true =>
      have off' := ((test _ _ _ _).mp bad).2.2.2.2.1
      have active := (sides hit).second.never (T+i) (by omega)
      have h := ext 0 (by omega)
      simp [lower,Diagonal.idle,Diagonal.X,Diagonal.Y,Diagonal.rawX,
        Diagonal.rawY,Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy] at off' active h
      omega
  · rintro rfl
    have q := (sides hit).second.inside
    obtain ⟨a,_,x⟩ := e.right
    obtain ⟨b,_,y⟩ := e.floor
    have loc : lower.Q row.cell :=
      ⟨x ▸ (q (T+i+a) (by omega)).1,y ▸ (q (T+i+b) (by omega)).2⟩
    rw [(sides hit).second.fixed off (by omega)] at value
    refine ⟨row.cell,row.phase,0,(test _ _ _ _).mpr
      ⟨rfl,rfl,ink,value,off,loc,by omega,by omega⟩,?_⟩
    intro j hj
    have bound := e.bounds j hj
    simp [lower,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy] at bound ⊢
    omega

/-- Even a selector specific to this one word cannot choose a fixed
corner for all of its losses, provided the entrance is reached. -/
theorem switches : ¬ ∃ side, ∀ m S, 0 < m →
    Gap (fun s => Good band.word s (124*m) (scale (2,-2) m)) T S →
    Hit side band.word S (124*m) (scale (2,-2) m) := by
  rintro ⟨side,h⟩
  have n := (north_only hit side 8 (by decide)).mp
    (h 1 _ (by decide) ((gaps hit 1 _ (by decide)).mpr (Or.inl ⟨rfl,rfl⟩)))
  have s := (south_only hit side 4 273 (by decide)).mp
    (h 4 _ (by decide) ((gaps hit 4 _ (by decide)).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  exact (by decide : true ≠ false) (n.symm.trans s)

end SameRule
end Opposite
end AtlasFrontier
