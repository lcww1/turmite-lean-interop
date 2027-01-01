import TwoWait.Edges

/-! A sparse prescription on two rays suffices. The three neighbours on
the same row are blank, so they cannot serve even for multiplier 12. -/
namespace AtlasFrontier.LastFailure.TwoWait
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
open Diagonal
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
set_option Elab.async false
attribute [local irreducible] orbit

def phase (T : Nat) (z : Cell) := (orbit band.word T).symbols z
def left : Cell := (469,198)
def right : Cell := (470,198)
def partner (m : Nat) (z : Cell) := shift (scale axis.d m) 1 z

theorem coords (m : Nat) (z : Cell) :
    partner m z = (z.1+m*2,z.2-m*2) := by
  change (z.1+1*(m*2),z.2+1*(m*(-2))) = _
  simp [Int.sub_eq_add_neg,Int.mul_neg]

structure Entry (T : Nat) : Prop extends ArrivalWithMarks T where
  blank : ∀ x : Int, 466 ≤ x → x ≤ 468 → phase T (x,198) = 0
  west : phase T left = 1
  east : phase T right = 1
  west22 : phase T (513,154) = 4
  east22 : phase T (514,154) = 1
  west23 : phase T (515,152) = 1

variable {T i m : Nat} {z : Cell} (c : Entry T)

theorem idle (z : Cell) : axis.idle z ↔ -690 < -z.2-z.1 := by rw [Diagonal.idle,X,Y];rfl
theorem quad (z : Cell) : axis.Q z ↔ -266 ≤ -z.2 ∧ 438 ≤ z.1 := by rw [Diagonal.Q,X,Y];rfl

include c

theorem blank_partner {x : Int} (a : 466 ≤ x) (b : x ≤ 470) (hm : 11 ≤ m)
    (outside : ¬ Limits (-198+m*2) (x+m*2)) : phase T (partner m (x,198)) = 0 := by
  rw [coords]
  apply Classical.byContradiction
  intro ink
  obtain ⟨v,mem,l,r⟩ := c.exterior.dominates _ ((quad _).mpr (by dsimp;omega))
    ((idle _).mpr (by dsimp;omega)) ink
  apply outside
  apply dominates _ mem
  · simp only [X] at l ⊢;omega
  · simpa only [Y] using r

/-- Exact phases at the entrance and on every later board. In particular
take S = T + i + 260*m to read the partner on the actual later board. -/
theorem phases (S : Nat) (past : T ≤ S) (hm : 11 ≤ m) :
    phase S left = 1 ∧ phase S right = 1 ∧
    phase S (partner m left) = (if m=22 then 4 else if m=23 then 1 else 0) ∧
    phase S (partner m right) = (if m=22 then 1 else 0) := by
  have fix (v : Cell) (h : axis.idle v) : phase S v = phase T v :=
    (solver c.toArrivalWithMarks).tail.unchanged h past
  rw [fix left (by decide),fix right (by decide),fix (partner m left)
    (by rw [idle,coords];simp only [left];omega),
    fix (partner m right) (by rw [idle,coords];simp only [right];omega)]
  refine ⟨c.west,c.east,?_,?_⟩
  · split
    · subst m;exact c.west22
    split
    · subst m;exact c.west23
    exact blank_partner c (x:=469) (by decide) (by decide) hm (by unfold Limits;omega)
  split
  · subst m;exact c.east22
  exact blank_partner c (x:=470) (by decide) (by decide) hm (by unfold Limits;omega)

theorem rays (site : z = left ∨ z = right) (hm : 11 ≤ m) :
    phase T (partner m z) = 1 ↔ (z = left ∧ m = 23 ∨ z = right ∧ m = 22) := by
  obtain ⟨_,_,a,b⟩ := phases c T (Nat.le_refl _) hm
  have ne : left ≠ right := by decide
  rcases site with rfl|rfl
  · rw [a];grind
  rw [b];grind

theorem keep (h : Window i) (site : z = left ∨ z = right) (hm : low i ≤ m) :
    GapBlank.Witness band.word (T+i) 260 axis.d m z ↔
      ¬ (z = left ∧ m = 23 ∨ z = right ∧ m = 22) := by
  have s := solver c.toArrivalWithMarks
  obtain ⟨H,L,e,high,_,lowEdge⟩ := sides c.toArrivalWithMarks h
  have enough : 11 ≤ m := by unfold low at hm;split at hm <;> omega
  have pos : 0 < m := by omega
  have read : (orbit band.word T).symbols z = 1 :=
    site.elim (fun eq => eq.symm ▸ c.west) (fun eq => eq.symm ▸ c.east)
  unfold Window at h
  rw [← rays c site enough]
  constructor
  · rintro ⟨j,l,r,bad⟩ eq
    obtain ⟨_,rfl,rfl,ne⟩ := (s.tail.partners (by omega) (by omega) pos).mp bad
    exact ne (read.trans eq.symm)
  intro ne
  have ink : (orbit band.word T).symbols z ≠ 0 := by rw [read];decide
  have box := e.multiple (fun t ht => s.tail.tr t (by omega)) s.tail.pos (by decide) pos
  have hit : axis.Blocker band.word (T+i) 260 m 0 z := by
    rw [s.tail.blocker_iff (by omega) (by omega) pos box,idle,quad,X,Y]
    rw [show axis.u = 2 by decide]
    rcases site with rfl|rfl <;> simp only [left,right] at * <;>
      refine ⟨by omega,ink,by omega,?_,?_⟩ <;> omega
  exact ⟨0,_,_,(s.tail.partners (by omega) (by omega) pos).mpr
    ⟨.inl hit,rfl,rfl,fun eq => ne (eq.symm.trans read)⟩⟩

theorem exclude (h : Window i) {x : Int} (a : 466 ≤ x) (b : x ≤ 468) :
    ¬ GapBlank.Witness band.word (T+i) 260 axis.d 12 (x,198) := by
  rintro ⟨j,l,r,bad⟩
  unfold Window at h
  obtain ⟨_,rfl,rfl,ne⟩ := ((solver c.toArrivalWithMarks).tail.partners
    (by omega) (by omega) (by decide : 0 < 12)).mp bad
  have e := blank_partner c a (by omega) (m:=12) (by decide) (by unfold Limits;omega)
  exact ne ((c.blank x a b).trans e.symm)

end AtlasFrontier.LastFailure.TwoWait
