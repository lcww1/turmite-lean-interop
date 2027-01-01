import Short3500.Marks
import Short3500.Period232Early
import GapBlank.Peak

/-! Each two-way peak has a single corner accounting for all
interruptions and every larger multiple still waiting for its first
success. See Sample427.Link for the connection to the blank board. -/
namespace AtlasFrontier.Sample427.Corners
open Short3500.LLRLRRLLLRLRR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
open TurmiteInterop.Itinerary (scale)
open TurmiteInterop (Interrupted)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

abbrev Test := GapBlank.Trial band.word 232 (-2,-2)
abbrev Hit (i m : Nat) := GapBlank.Witness band.word (3242097+i) 232 (-2,-2) m
abbrev Common (i : Nat) := GapBlank.Shared band.word (3242097+i) 232 (-2,-2)
abbrev AllFailed (i : Nat) := GapBlank.Explains band.word (3242097+i) 232 (-2,-2)

structure Facts : Prop where
  solver : axis.Solver band.word 3242097 0 232 marks plan
  law : ∀ i m, 0 < m → (Test m (3242097+i) ↔ 1030 ≤ i ∨ m ≤ ceiling i)
  down : ∀ {m n S}, 0 < n → n ≤ m → Test m S → Test n S

def past (i : Nat) := if i = 0 then 0 else if i ≤ 798 then 25 else 26

def Peak (i : Nat) := 524 ≤ i ∧ i < 566 ∨ 756 ≤ i ∧ i < 798

def corner (i : Nat) : Cell := if i < 756 then (-117,8) else (-119,6)

def count (i : Nat) := if 1030 ≤ i then 0 else past i - ceiling i

theorem maximum (i : Nat) : count i ≤ 2 ∧ (count i = 2 ↔ Peak i) := by
  unfold count past ceiling Peak
  grind only

variable {i m : Nat} (c : Facts)
include c

theorem tr (i : Nat) : Translation.Events band.word (-2,-2) 232 (3242097+i) :=
  fun t ht => c.solver.tail.tr t (by omega)

theorem all_later (i n : Nat) (large : 24 ≤ n) : Test n (3242097+i+232*n) := by
  rw [Nat.add_assoc]
  exact (c.law _ n (by omega)).mpr (Or.inl (by omega))

theorem first (hi : i < 1030) :
    GapBlank.First band.word (3242097+i) 232 (-2,-2) (ceiling i+1) ∧
    ∀ n, ceiling i+1 ≤ n → Test n (3242097+i+232*n) := by
  have bound : 23 ≤ ceiling i := by unfold ceiling; grind only
  refine ⟨⟨by omega,fun h => ?_,fun n hn fails => ?_⟩,fun n le => all_later c i n (by omega)⟩
  · have := (c.law i _ (by omega : 0 < ceiling i+1)).mp h
    omega
  have := mt (c.law i n hn).mpr fails
  omega

/-- For the entire 1,030-start interval where any multiple fails,
there exists a physical site explaining every failed multiple. -/

theorem throughout (hi : i < 1030) : ∃ z, AllFailed i z := by
  obtain ⟨h,pass⟩ := first c hi
  exact GapBlank.first_exists (tr c i) (by decide) (by decide) h pass

theorem earlier (hm : 0 < m) (hi : i < 1030) :
    (∃ t, t < 3242097+i ∧ Test m t) ↔ m ≤ past i := by
  constructor
  · rintro ⟨t,lt,yes⟩
    have lo := c.solver.early t ⟨_,_,yes⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3242097 ≤ t by omega)
    have := (c.law j m hm).mp yes
    unfold past
    unfold ceiling at this
    grind only
  intro le
  unfold past at le
  by_cases h : 798 < i
  · exact ⟨3242097+798,by omega,(c.law 798 m hm).mpr (Or.inr
      (by change m ≤ 26;grind only))⟩
  exact ⟨3242097+0,by grind only,(c.law 0 m hm).mpr (Or.inr
    (by change m ≤ 25;grind only))⟩

theorem active (hm : 0 < m) (i : Nat) :
    Interrupted (Test m) (3242097+i) ↔
      i < 1030 ∧ ceiling i < m ∧ m ≤ past i := by
  by_cases hi : i < 1030
  · rw [Interrupted,earlier c hm hi,c.law i m hm]
    have later : Test m (3242097+1030) := (c.law _ _ hm).mpr (Or.inl (by decide))
    exact ⟨fun h => by omega,fun h => ⟨by omega,by omega,_,by omega,later⟩⟩
  exact iff_of_false (fun x => x.2.1 ((c.law i m hm).mpr (by omega))) (fun x => hi x.1)

theorem holds (hit : Interrupted (Test m) (3242097+i)) (hm : 0 < m) (z : Cell) :
    (Common i z ↔ AllFailed i z) ∧ (AllFailed i z ↔ Hit i (ceiling i+1) z) := by
  have ⟨hi,_,_⟩ := (active c hm i).mp hit
  obtain ⟨h,next⟩ := first c hi
  exact ⟨GapBlank.include_waits (tr c i) (by decide) (by decide) h next
    (fun _ _ _ le yes => c.down h.1 le yes) ⟨m,hm,hit⟩,
    GapBlank.first_iff (tr c i) (by decide) (by decide) h next⟩

/-- Exact enumeration, without duplicates, of the interrupted multipliers. -/
theorem listed (i m : Nat) :
    m ∈ List.range' (ceiling i+1) (count i) ↔
      0 < m ∧ Interrupted (Test m) (3242097+i) := by
  rw [List.mem_range']
  by_cases pos : 0 < m
  · rw [active c pos]
    unfold count
    constructor
    · rintro ⟨k,lt,rfl⟩
      split at lt <;> omega
    intro bounds
    exact ⟨m-(ceiling i+1),by split <;> omega,by omega⟩
  exact iff_of_false (fun ⟨_,_,_⟩ => by omega) (fun h => pos h.1)

omit c in
theorem phase (h : Peak i) : 60 ≤ i%232 ∧ i%232 < 102 ∧ ceiling i = 23 ∧
    axis.high ⟨-122,58,10,15⟩ + ↑(i/232)*axis.u + (↑(24-1 : Nat))*axis.u =
      axis.X (corner i) ∧
    axis.low ⟨-122,58,10,15⟩ + ↑(i/232)*axis.u = axis.Y (corner i) := by
  have eq : ceiling i = 23 := by unfold ceiling;unfold Peak at h;grind only
  unfold Peak at h
  refine ⟨by omega,by omega,eq,?_⟩
  rcases h with h|h
  · rw [show i/232 = 2 by omega,corner,ite_eq_left (by omega)];decide
  rw [show i/232 = 3 by omega,corner,ite_eq_right (by omega)];decide

theorem edges (h : Peak i) :
    axis.Edges band.word (3242097+i) (232*24) (axis.X (corner i)) (axis.Y (corner i)) := by
  obtain ⟨lo,hi,_,x,y⟩ := phase h
  have hull := c.solver.hulls ⟨60,102,⟨-122,58,10,15⟩⟩
    (List.getElem_mem (l:=plan) (n:=3) (by decide)) (i%232) lo hi
  have e := Diagonal.edges (a:=axis) (by decide) hull
  have shifted := e.later (fun t ht => c.solver.tail.tr t (by omega)) (i/232)
  rw [Nat.add_assoc,Nat.mod_add_div] at shifted
  rw [← x,← y]
  exact shifted.multiple (tr c i) (by decide) (by decide) (by decide)

theorem exact_corner (h : Peak i) (z : Cell) :
    (Common i z ↔ z = corner i) ∧ (AllFailed i z ↔ z = corner i) := by
  have hi : i < 1030 := by unfold Peak at h;omega
  have mem : corner i ∈ marks := by unfold corner;split <;> decide
  have single : ∀ v ∈ marks, axis.X v ≤ axis.X (corner i) →
      axis.Y (corner i) ≤ axis.Y v → v = corner i := by
    have ok : (marks.all fun u => marks.all fun v =>
      decide (axis.X v ≤ axis.X u → axis.Y u ≤ axis.Y v → v = u)) = true := by decide
    exact fun v hv => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok _ mem) _ hv)
  have first24 := first c hi
  rw [(phase h).2.2.1] at first24
  have hit : Interrupted (Test 24) (3242097+i) := by
    rw [active c (by decide),(phase h).2.2.1]
    unfold past Peak at *
    grind only
  exact c.solver.tail.pinned c.solver.boundary (by omega) (by omega)
    first24.1 hit first24.2 (edges c h) mem single z

theorem change (h : 524 ≤ i ∧ i < 566) :
    corner (i+232) = shift (-2,-2) 1 (corner i) ∧
    corner (i+232) ≠ corner i := by
  have h1 : Peak i := .inl h
  have h2 : Peak (i+232) := .inr (by omega)
  have e := edges c h2
  rw [← Nat.add_assoc] at e
  refine ⟨(Diagonal.corner_displacement (k:=1) (tr c i) (by decide) c.solver.tail.pos
    (by decide) (by decide) (edges c h1) e).2.2.mpr rfl,?_⟩
  rw [corner,corner,ite_eq_right (by omega),ite_eq_left (by omega)]
  decide

theorem no_fixed : ¬∃ z, ∀ i, Peak i → Common i z := by
  rintro ⟨z,all⟩
  have a : Peak 524 := .inl (by decide)
  have b : Peak 756 := .inr (by decide)
  exact (change c (i:=524) (by decide)).2
    (((exact_corner c b z).1.mp (all _ b)).symm.trans ((exact_corner c a z).1.mp (all _ a)))

omit c in
theorem sizes : ((List.range 1030).filter (fun i => count i == 2)).length = 84 := by
  decide +kernel

end AtlasFrontier.Sample427.Corners
