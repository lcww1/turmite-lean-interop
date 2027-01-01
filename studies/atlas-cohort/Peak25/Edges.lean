import Peak25.Reduction

/-! Exact trailing and leading edges for multiplier 62 during the four
maximum intervals. Only the signed coordinates -y and -x are used. -/
namespace AtlasFrontier.LastFailure.Peak25
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open GapBlank TurmiteInterop.Interruptions
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
attribute [local irreducible] orbit

def tip (i : Nat) : Cell :=
  if i < 5470 then (42,536) else if i < 5536 then (42,537)
  else if i < 5586 then (43,538) else if i < 5654 then (44,538)
  else if i < 5770 then (44,539) else if i < 5838 then (46,540)
  else if i < 5904 then (46,541) else if i < 5954 then (47,542)
  else (48,542)

def tips : List Cell :=
  [(42,536),(42,537),(43,538),(44,538),(44,539),(46,540),(46,541),(47,542),(48,542)]

def matchesTip (i : Nat) (g : Profile) : Prop :=
  g.lo ≤ i%184 ∧ i%184 < g.stop ∧
  axis.high g.box + ↑(i/184)*axis.u + (↑(62-1 : Nat))*axis.u = (tip i).1 ∧
  axis.low g.box + ↑(i/184)*axis.u = (tip i).2

instance (i : Nat) (g : Profile) : Decidable (matchesTip i g) := by
  unfold matchesTip
  infer_instance

def check (i : Nat) : Bool :=
  !contains (pauses 62) i || (decide (tip i ∈ tips) && plan.any fun g => decide (matchesTip i g))

theorem checked : (List.range' 5402 620).all check = true := by decide +kernel

variable {T i : Nat} (c : ArrivalWithMarks T)

theorem found (h : Peak i) : tip i ∈ tips ∧ ∃ g ∈ plan, matchesTip i g := by
  have mem : i ∈ List.range' 5402 620 := by
    rw [List.mem_range']
    unfold Peak at h
    exact ⟨i-5402,by omega,by omega⟩
  have pass := List.all_eq_true.mp checked _ mem
  simpa only [check,(first_peak i).mpr h,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] using pass

include c

theorem footprint (h : Peak i) :
    axis.Edges band.word (T+i) (184*62) (tip i).1 (tip i).2 := by
  obtain ⟨g,mem,l,u,x,y⟩ := (found h).2
  have s := solver c
  have e := Diagonal.edges (a:=axis) (by decide) (s.hulls g mem _ l u)
  have moved := e.later (fun t ht => s.tail.tr t (by omega)) (i/184)
  rw [Nat.add_assoc,Nat.mod_add_div] at moved
  have tr : Translation.Events band.word axis.d 184 (T+i) :=
    fun t ht => s.tail.tr t (by omega)
  rw [← x,← y]
  exact moved.multiple tr s.tail.pos (by decide) (by decide)

def At (u z : Cell) := axis.X z ≤ u.1 ∧ u.2 ≤ axis.Y z
instance (u z : Cell) : Decidable (At u z) := by unfold At;infer_instance

theorem match_iff (h : Peak i) (z : Cell) :
    Hit T i 62 z ↔ axis.idle z ∧ (orbit band.word T).symbols z ≠ 0 ∧
      axis.Q z ∧ At (tip i) z := by
  have tail := (solver c).tail
  have next := following c i 62 (by decide)
  have eq := tail.blocker_iff (Nat.le_add_right T i) (by omega)
    (by decide : 0<62) (footprint c h) (j:=0) (z:=z)
  simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at eq
  constructor
  · rintro ⟨j,l,r,cl⟩
    have mark := ((tail.clash_iff (Nat.le_add_right T i) (by omega)
      (by decide : 0<62) next).mp cl).1
    have zero : j = 0 := by
      apply Classical.byContradiction
      intro nz
      exact tail.no_later (Nat.le_add_right T i) (by omega) (by decide : 0<62)
        next (by omega) mark
    subst j
    exact eq.mp mark
  intro mark
  exact ⟨0,_,0,(tail.clash_iff (Nat.le_add_right T i) (by omega)
    (by decide : 0<62) next).mpr ⟨eq.mpr mark,rfl,rfl⟩⟩

end AtlasFrontier.LastFailure.Peak25
