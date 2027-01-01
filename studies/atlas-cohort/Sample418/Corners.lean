import Short3000.Marks
import Short3000.Period224Early
import GapTypes.Single
import GapBlank.First

/-! Each three-way peak has a single corner accounting for all
interruptions and every larger multiple still waiting for its first
success. See Sample418.Link for the connection to the blank board. -/
namespace AtlasFrontier.Sample418.Corners
open Short3000.LLRLRRLRLLLRR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
open TurmiteInterop.Itinerary (scale)
open TurmiteInterop (Interrupted)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

abbrev Test := GapBlank.Trial band.word 224 (2,2)
abbrev Hit (i m : Nat) := GapBlank.Witness band.word (2855905+i) 224 (2,2) m
abbrev Common (i : Nat) := GapBlank.Shared band.word (2855905+i) 224 (2,2)
abbrev AllFailed (i : Nat) := GapBlank.Explains band.word (2855905+i) 224 (2,2)

structure Facts : Prop where
  solver : axis.Solver band.word 2855905 252 224 marks plan
  law : ∀ i m, 0 < m → (Test m (2855905+i) ↔ 2409 ≤ i ∨ m ≤ ceiling i)
  down : ∀ {m n S}, 0 < n → n ≤ m → Test m S → Test n S

def past (i : Nat) :=
  if i ≤ 252 then 0 else if i ≤ 759 then 19 else if i ≤ 1289 then 21 else 26

def Peak (i : Nat) :=
  1285 ≤ i ∧ i < 1289 ∨ 1957 ≤ i ∧ i < 1961 ∨
  2181 ≤ i ∧ i < 2185 ∨ 2405 ≤ i ∧ i < 2409

def corner (i : Nat) : Cell :=
  if i < 1289 then (-7,110) else if i < 1961 then (9,116)
  else if i < 2185 then (11,118) else (13,120)

def count (i : Nat) := if 2409 ≤ i then 0 else past i - ceiling i

theorem maximum (i : Nat) : count i ≤ 3 ∧ (count i = 3 ↔ Peak i) := by
  unfold count past ceiling Peak
  grind only

variable {i m : Nat} (c : Facts)
include c

theorem tr (i : Nat) : Translation.Events band.word (2,2) 224 (2855905+i) :=
  fun t ht => c.solver.tail.tr t (by omega)

theorem all_later (i n : Nat) (large : 19 ≤ n) : Test n (2855905+i+224*n) := by
  rw [Nat.add_assoc]
  exact (c.law _ n (by omega)).mpr (Or.inl (by omega))

theorem first (lo : 252 ≤ i) (hi : i < 2409) :
    GapBlank.First band.word (2855905+i) 224 (2,2) (ceiling i+1) ∧
    ∀ n, ceiling i+1 ≤ n → Test n (2855905+i+224*n) := by
  have bound : 18 ≤ ceiling i := by unfold ceiling; grind only
  refine ⟨⟨by omega,fun h => ?_,fun n hn fails => ?_⟩,fun n le => all_later c i n (by omega)⟩
  · have := (c.law i _ (by omega : 0 < ceiling i+1)).mp h
    omega
  have := mt (c.law i n hn).mpr fails
  omega

/-- For the entire 2,409-start interval where any multiple fails,
there exists a physical site explaining every failed multiple. -/
theorem throughout (hi : i < 2409) : ∃ z, AllFailed i z := by
  by_cases lo : 252 ≤ i
  · obtain ⟨h,next⟩ := first c lo hi
    exact GapBlank.first_exists (tr c i) (by decide) (by decide) h next
  have fails : ¬ Good band.word (2855905+i) 224 (2,2) :=
    fun pass => lo (by have := c.solver.early _ ⟨_,_,pass⟩; omega)
  obtain ⟨z,all⟩ := (GapBlank.universal_iff (tr c i) (by decide) (by decide)).mpr fails
  exact ⟨z,fun n hn _ => all n hn⟩

theorem earlier (hm : 0 < m) (hi : i < 2409) :
    (∃ t, t < 2855905+i ∧ Test m t) ↔ m ≤ past i := by
  constructor
  · rintro ⟨t,lt,yes⟩
    have lo := c.solver.early t ⟨_,_,yes⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2855905 ≤ t by omega)
    have := (c.law j m hm).mp yes
    unfold past
    unfold ceiling at this
    grind only
  intro le
  unfold past at le
  by_cases h : 1289 < i
  · exact ⟨2855905+1289,by omega,(c.law 1289 m hm).mpr (Or.inr
      (by change m ≤ 26;grind only))⟩
  by_cases k : 759 < i
  · exact ⟨2855905+759,by omega,(c.law 759 m hm).mpr (Or.inr
      (by change m ≤ 21;grind only))⟩
  exact ⟨2855905+252,by grind only,(c.law 252 m hm).mpr (Or.inr
    (by change m ≤ 19;grind only))⟩

theorem active (hm : 0 < m) (i : Nat) :
    Interrupted (Test m) (2855905+i) ↔
      i < 2409 ∧ ceiling i < m ∧ m ≤ past i := by
  by_cases hi : i < 2409
  · rw [Interrupted,earlier c hm hi,c.law i m hm]
    have later : Test m (2855905+2409) := (c.law _ _ hm).mpr (Or.inl (by decide))
    exact ⟨fun h => by omega,fun h => ⟨by omega,by omega,_,by omega,later⟩⟩
  exact iff_of_false (fun x => x.2.1 ((c.law i m hm).mpr (by omega))) (fun x => hi x.1)

theorem holds (hit : Interrupted (Test m) (2855905+i)) (hm : 0 < m) (z : Cell) :
    (Common i z ↔ AllFailed i z) ∧ (AllFailed i z ↔ Hit i (ceiling i+1) z) := by
  have ⟨hi,_,le⟩ := (active c hm i).mp hit
  have lo : 252 ≤ i := by unfold past at le;grind only
  obtain ⟨h,next⟩ := first c lo hi
  exact ⟨GapBlank.include_waits (tr c i) (by decide) (by decide) h next
    (fun _ _ _ le yes => c.down h.1 le yes) ⟨m,hm,hit⟩,
    GapBlank.first_iff (tr c i) (by decide) (by decide) h next⟩

/-- Exact enumeration, without duplicates, of the interrupted multipliers. -/
theorem listed (i m : Nat) :
    m ∈ List.range' (ceiling i+1) (count i) ↔
      0 < m ∧ Interrupted (Test m) (2855905+i) := by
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

/- All four windows occur at the same four phases of the base period. -/
omit c in
theorem phase (h : Peak i) :
    165 ≤ i%224 ∧ i%224 < 169 ∧ 19 ≤ ceiling i+1 ∧
    axis.high ⟨-65,100,13,9⟩ + ↑(i/224)*axis.u + (↑(ceiling i+1-1 : Nat))*axis.u =
      axis.X (corner i) ∧
    axis.low ⟨-65,100,13,9⟩ + ↑(i/224)*axis.u = axis.Y (corner i) := by
  have mem : i ∈ [1285,1286,1287,1288,1957,1958,1959,1960,
      2181,2182,2183,2184,2405,2406,2407,2408] := by
    simp only [List.mem_cons,List.not_mem_nil]
    unfold Peak at h
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide +kernel

theorem edges (h : Peak i) :
    axis.Edges band.word (2855905+i) (224*(ceiling i+1)) (axis.X (corner i)) (axis.Y (corner i)) := by
  obtain ⟨lo,hi,_,x,y⟩ := phase h
  have hull := c.solver.hulls ⟨165,169,⟨-65,100,13,9⟩⟩ (List.getElem_mem (l:=plan) (n:=6) (by decide)) (i%224) lo hi
  have e := Diagonal.edges (a:=axis) (by decide) hull
  have shifted := e.later (fun t ht => c.solver.tail.tr t (by omega)) (i/224)
  rw [Nat.add_assoc,Nat.mod_add_div] at shifted
  rw [← x,← y]
  exact shifted.multiple (tr c i) (by decide) (by decide) (by omega)

/-- At each peak exactly one site works, even after all waiting multiples
are included. All four corners are distinct. -/
theorem exact_corner (h : Peak i) (z : Cell) :
    (Common i z ↔ z = corner i) ∧ (AllFailed i z ↔ z = corner i) := by
  have lo : 2855905+252 ≤ 2855905+i := by unfold Peak at h; omega
  have pos : 0 < ceiling i+1 := by omega
  have hit : Interrupted (Test (ceiling i+1)) (2855905+i) := by
    apply (active c pos _).mpr
    have a := (maximum i).2.mpr h
    unfold count at a
    split at a <;> omega
  obtain ⟨same,small⟩ := holds c hit pos z
  have mem : corner i ∈ marks := by unfold corner; repeat first | decide | split
  have single : ∀ v ∈ marks, axis.X v ≤ axis.X (corner i) →
      axis.Y (corner i) ≤ axis.Y v → v = corner i := by
    have ok : (marks.all fun u => marks.all fun v =>
      decide (axis.X v ≤ axis.X u → axis.Y u ≤ axis.Y v → v = u)) = true := by decide +kernel
    exact fun v hv => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok _ mem) _ hv)
  obtain ⟨idle,nz⟩ := c.solver.boundary.marked _ mem
  have next := all_later c i _ (phase h).2.2.1
  have t := c.solver.tail
  have one := fun (j : Nat) => t.sole_corner (j:=j) (z:=z) c.solver.boundary
    (Nat.le_add_right _ _) lo pos next ⟨edges c h,idle,t.unchanged idle (by omega)⟩ nz single
  have eq : Hit i (ceiling i+1) z ↔ z = corner i := by
    constructor
    · rintro ⟨j,l,r,bad⟩
      exact ((one j).mp ((t.clash_iff (Nat.le_add_right _ _) lo pos next).mp bad).1).2
    intro yes
    exact ⟨0,_,0,(t.clash_iff (Nat.le_add_right _ _) lo pos next).mpr
      ⟨(one 0).mpr ⟨rfl,yes⟩,rfl,rfl⟩⟩
  exact ⟨same.trans (small.trans eq),small.trans eq⟩

end AtlasFrontier.Sample418.Corners
