import Lost260.Exact
import GapBlank.Peak

/-! The complete overlap census. The geometry of the two exceptional
ranges has already been checked. Only ten further offsets need an
explicit surviving mark. -/
namespace AtlasFrontier.LastFailure.Lost260
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Interruptions
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
set_option Elab.async false
attribute [local irreducible] orbit

variable {T i : Nat} {z : Cell}

/-- Simultaneous interruptions outside the six ranges were excluded
by `crowded`. Exhibit two actual interrupted tests in each range. -/
theorem overlaps : 2 ≤ (live i).length ↔ Direct i ∨ Later i := by
  refine ⟨crowded,?_⟩
  have two (a b : Nat) (x : 0 < a) (y : 0 < b) (ne : a ≠ b)
      (l : contains (pauses a) i = true) (r : contains (pauses b) i = true) :
      2 ≤ (live i).length := by
    have sub : [a,b] ⊆ live i := by
      intro m hm
      simp at hm
      rcases hm with rfl|rfl
      · exact (listed _ _).mpr ⟨x,l⟩
      exact (listed _ _).mpr ⟨y,r⟩
    exact List.Nodup.length_le_of_subset (by simp [ne]) sub
  rintro ((a|a)|(a|a|a|a))
  · apply two 15 16 (by decide) (by decide) (by decide)
    all_goals simp [pauses,key,gaps,contains];omega
  · apply two 14 18 (by decide) (by decide) (by decide)
    all_goals simp [pauses,key,gaps,contains];omega
  · apply two 19 20 (by decide) (by decide) (by decide)
    all_goals simp [pauses,key,gaps,contains];omega
  · apply two 19 20 (by decide) (by decide) (by decide)
    all_goals simp [pauses,key,gaps,contains];omega
  · apply two 19 20 (by decide) (by decide) (by decide)
    all_goals simp [pauses,key,gaps,contains];omega
  · apply two 26 27 (by decide) (by decide) (by decide)
    all_goals simp [pauses,key,gaps,contains];omega

def Quiet (i : Nat) := 2021 ≤ i ∧ i < 2275 ∨ 2279 ≤ i

variable (c : ArrivalWithMarks T)
include c

theorem following (h : Quiet i) (n : Nat) (pos : 0 < n) :
    GapBlank.Trial band.word 264 axis.d n (T+i+264*n) := by
  unfold Quiet at h
  rw [Nat.add_assoc]
  apply (multiples c _ n pos).mpr
  by_cases small : n < 26
  · have check : ((List.range' 1 25).all fun m =>
      decide (initialWait m ≤ 2021+264*m) && (pauses m).all fun r =>
        decide (r.2 ≤ 2021+264*m ∨ 2275+264*m ≤ r.1 ∧ r.2 ≤ 2279+264*m)) = true := by
      decide +kernel
    have e := List.all_eq_true.mp check n (List.mem_range'.mpr ⟨n-1,by omega,by omega⟩)
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at e
    refine ⟨by omega,Bool.eq_false_iff.mpr (fun g => ?_)⟩
    obtain ⟨r,mem,a,b⟩ := contains_iff.mp g
    have := e.2 r mem
    omega
  exact upper pos (by omega)

theorem quiet_witness (h : Quiet i) (hi : i < 8615) : ∃ z, AllFailed T i z := by
  have bad : ¬ GapBlank.Trial band.word 264 axis.d 35 (T+i) := by
    intro pass
    exact Nat.not_le_of_gt hi ((multiples c i 35 (by decide)).mp pass).1
  have least (k : Nat) (pos : 0 < k) (fail : ¬ GapBlank.Trial band.word 264 axis.d k (T+i)) :
      ∃ m, GapBlank.First band.word (T+i) 264 axis.d m := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases earlier : ∃ j, j < k ∧ 0 < j ∧ ¬ GapBlank.Trial band.word 264 axis.d j (T+i)
      · obtain ⟨j,l,p,b⟩ := earlier
        exact ih j l p b
      exact ⟨k,pos,fail,fun n hn no =>
        Nat.le_of_not_lt (fun lt => earlier ⟨n,lt,hn,no⟩)⟩
  obtain ⟨m,first⟩ := least 35 (by decide) bad
  exact GapBlank.first_exists (fun t ht => (solver c).tail.tr t (by omega))
    (by decide) (by decide) first (fun n le => following c h n (Nat.lt_of_lt_of_le first.1 le))

/-- A second use of the tight one-period edges at phase 163. -/
theorem other_edges (k : Nat) (r : 163 ≤ i-264*k ∧ i-264*k < 173) :
    axis.Edges band.word (T+i) 264 (-130 + k*2)
      (if i-264*k < 167 then 243+k*2 else 244+k*2) := by
  have add : T+(i-264*k)+264*k = T+i := by omega
  split
  · have b := (Diagonal.edges (a:=axis) (solver c).phase.positive
      ((solver c).hulls plan[3] (List.getElem_mem _) _ r.1
        (by change _ < 167;omega))).later (fun t ht => (solver c).tail.tr t (by omega)) k
    rwa [add] at b
  have b := (Diagonal.edges (a:=axis) (solver c).phase.positive
    ((solver c).hulls plan[4] (List.getElem_mem _) (i-264*k)
      (by change 167 ≤ _;omega) r.2)).later (fun t ht => (solver c).tail.tr t (by omega)) k
  rwa [add] at b

theorem late_empty (h : 2011 ≤ i ∧ i < 2015) : ¬∃ z, Common T i z := by
  rintro ⟨z,both⟩
  have e := other_edges c (i:=i) 7 (by omega)
  rw [ite_eq_left (by omega)] at e
  have check {m : Nat} (mem : m ∈ live i) : Region (-116) 257 m z := by
    have hit := (solver c).tail.envelope (solver c).boundary (S:=T+i) (by omega) (by omega)
      ((listed _ _).mp mem).1 e Limits dominates (both _ mem)
    rw [X,Y] at hit
    exact hit
  obtain ⟨a,ax,ay,ab⟩ := check (m:=13) (by rw [listed];simp [pauses,key,gaps,contains];omega)
  obtain ⟨b,bx,by',bb⟩ := check (m:=17) (by rw [listed];simp [pauses,key,gaps,contains];omega)
  unfold Limits at ab bb
  omega

theorem bridge (h : 2015 ≤ i ∧ i < 2021 ∨ 2275 ≤ i ∧ i < 2279) :
    Common T i (-80,263) := by
  intro m mem
  have cut : (19 ≤ m ∧ m ≤ 20 ∧ 2015 ≤ i ∧ i < 2021) ∨
      (18 ≤ m ∧ m ≤ 20 ∧ 2275 ≤ i ∧ i < 2279) := by
    rcases h with h|h
    · have a : m ∈ [19,20] := narrow h.1 h.2 mem
      simp at a;omega
    have a : m ∈ [18,19,20] := narrow h.1 h.2 mem
    simp at a;omega
  have pos : 0 < m := by omega
  obtain ⟨idle,ink⟩ := (solver c).boundary.marked (-80,263) (by decide)
  have clear : (orbit band.word T).symbols (partner m (-80,263)) = 0 := by
    have off : axis.idle (partner m (-80,263)) := by
      rw [Lost260.idle,coords];dsimp;omega
    have q : axis.Q (partner m (-80,263)) := by rw [quad,coords];dsimp;omega
    apply Classical.byContradiction
    intro nonzero
    obtain ⟨v,listed,x,y⟩ := (solver c).boundary.dominates _ q off nonzero
    have check : (marks.all fun u =>
        decide (axis.Y u ≤ 298 ∨ -23 ≤ axis.X u)) = true := by decide
    have := of_decide_eq_true (List.all_eq_true.mp check _ listed)
    rw [X (partner _ _),coords] at x
    rw [Y (partner _ _),coords] at y
    dsimp at x y
    omega
  have late : T+256 ≤ T+i := by omega
  refine ⟨0,_,_,((solver c).tail.partners (by omega) late pos).mpr
    ⟨.inl ?_,rfl,rfl,fun eq => ink (eq.trans clear)⟩⟩
  let k := if i < 2021 then 7 else 8
  have r : 163 ≤ i-264*k ∧ i-264*k < 173 := by unfold k;split <;> omega
  have e := (other_edges c (i:=i) k (by omega)).multiple
    (fun t ht => (solver c).tail.tr t (by omega)) (solver c).tail.pos (by decide) pos
  rw [(solver c).tail.blocker_iff (by omega) late pos e,X,Y,show axis.u = 2 by decide]
  refine ⟨idle,ink,by decide,?_,?_⟩ <;> simp [k] <;> repeat first | omega | split

def Already (i : Nat) :=
  955 ≤ i ∧ i < 959 ∨ 1219 ≤ i ∧ i < 1229 ∨
  1483 ≤ i ∧ i < 1751 ∨ 2011 ≤ i ∧ i < 2015

theorem before (many : 2 ≤ (live i).length) :
    (¬ ∃ z, Common T i z) ↔ Already i := by
  constructor
  · intro none
    rcases crowded many with h|h
    · by_cases yes : Window i
      · exact (none ⟨_,survivor c yes⟩).elim
      unfold Direct at h
      unfold Window at yes
      unfold Already;omega
    unfold Later at h
    by_cases short : i < 2015
    · unfold Already;omega
    by_cases quiet : Quiet i
    · obtain ⟨v,g⟩ := quiet_witness c quiet (by omega)
      exact (none ⟨v,restrict c g⟩).elim
    unfold Quiet at quiet
    exact (none ⟨_,bridge c (by omega)⟩).elim
  intro bad
  by_cases late : 2011 ≤ i ∧ i < 2015
  · exact late_empty c late
  rintro ⟨v,g⟩
  unfold Already at bad
  have w := isolated c (by unfold Direct;omega) g
  unfold Window at w
  omega

theorem after (many : 2 ≤ (live i).length) :
    (¬ ∃ z, AllFailed T i z) ↔ Already i ∨ Window i := by
  constructor
  · intro none
    by_cases first : Already i
    · exact .inl first
    have shared := Classical.byContradiction (mt (before c many).mp first)
    exact .inr ((loss_iff c i).mp ⟨many,shared,none⟩)
  rintro (a|h)
  · rintro ⟨v,e⟩
    exact (before c many).mpr a ⟨v,restrict c e⟩
  exact empty c h

/-- No partial loss can occur on this walk. -/
theorem unchanged (many : 2 ≤ (live i).length) (h : ¬Window i) :
    Common T i z ↔ AllFailed T i z := by
  rcases crowded many with a|b
  · exact ⟨fun e => (h (isolated c a e)).elim,restrict c⟩
  exact remains c b

omit c
def Peak (i : Nat) := 5443 ≤ i ∧ i < 5447

theorem full (h : Peak i) : live i = [13,14,15,16,17,18,19,20] := by
  have check : ((List.range' 5443 4).all fun j =>
    decide (live j = [13,14,15,16,17,18,19,20])) = true := by decide +kernel
  unfold Peak at h
  exact of_decide_eq_true (List.all_eq_true.mp check _
    (List.mem_range'.mpr ⟨i-5443,by omega,by omega⟩))

theorem maximum (i : Nat) :
    (live i).length ≤ 8 ∧ ((live i).length = 8 ↔ Peak i) := by
  by_cases h : Peak i
  · rw [full h];exact ⟨by decide,iff_of_true rfl h⟩
  suffices b : (live i).length < 8 from ⟨by omega,iff_of_false (by omega) h⟩
  by_cases late : 8615 ≤ i
  · rw [ended late];decide
  by_cases hi : 7301 ≤ i
  · exact Nat.lt_of_le_of_lt ((distinct i).length_le_of_subset (narrow hi (Nat.lt_of_not_ge late)))
      (by decide)
  by_cases cut : 13 ∈ live i
  · have mem := ((listed _ _).mp cut).2
    simp [pauses,key,gaps,contains] at mem
    unfold Peak at h
    exact Nat.lt_of_le_of_lt ((distinct i).length_le_of_subset (narrow (a:=2011) (b:=2015)
      (by omega) (by omega))) (by decide)
  have subset : live i ⊆ [14,15,16,17,18,19,20] := by
    intro m mem
    have all : m ∈ [13,14,15,16,17,18,19,20] := narrow (Nat.zero_le i) (Nat.lt_of_not_ge hi) mem
    exact (List.mem_cons.mp all).resolve_left (fun eq => cut (eq ▸ mem))
  exact Nat.lt_of_le_of_lt ((distinct i).length_le_of_subset subset) (by decide)

include c in
theorem peak_site (h : Peak i) (z : Cell) :
    (Common T i z ↔ z = (-66,283)) ∧ (AllFailed T i z ↔ z = (-66,283)) := by
  have quiet : Quiet i := by unfold Quiet;unfold Peak at h;omega
  have act : TurmiteInterop.Interrupted (GapBlank.Trial band.word 264 axis.d 13) (T+i) := by
    have ok := ((listed i 13).mp (by rw [full h];decide)).2
    exact (interrupted_at c _ _ (by decide : 0 < 13)).mpr ⟨by omega,by simpa⟩
  have first : GapBlank.First band.word (T+i) 264 axis.d 13 := by
    refine ⟨by decide,act.2.1,?_⟩
    intro n pos fail
    apply Nat.le_of_not_lt
    intro lt
    have small : initialWait n = 256 ∧ pauses n = [] := by
      have all : ((List.range' 1 12).all fun m =>
          decide (initialWait m = 256 ∧ pauses m = [])) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_range'.mpr ⟨n-1,by omega,by omega⟩))
    apply fail
    apply (multiples c _ n pos).mpr
    rw [small.1,small.2]
    exact ⟨by unfold Peak at h;omega,rfl⟩
  have e := other_edges c (i:=i) 20 (by unfold Peak at h;omega)
  rw [ite_eq_left (by unfold Peak at h;omega)] at e
  have mark : (-66,283) ∈ marks := by decide
  have tr : Translation.Events band.word axis.d 264 (T+i) :=
    fun t ht => (solver c).tail.tr t (by omega)
  have single : ∀ v ∈ marks, axis.X v ≤ axis.X (-66,283) →
      axis.Y (-66,283) ≤ axis.Y v → v = (-66,283) := by
    have ok : (marks.all fun v => decide (axis.X v ≤ axis.X (-66,283) →
      axis.Y (-66,283) ≤ axis.Y v → v = (-66,283))) = true := by decide
    exact fun v hv => of_decide_eq_true (List.all_eq_true.mp ok _ hv)
  rw [common_iff c]
  exact (solver c).tail.pinned (solver c).boundary (by omega) (by unfold Peak at h;omega)
    first act (fun n hn => following c quiet n (by omega))
    (e.multiple tr (by decide) (by decide) (by decide)) mark single z

instance (i : Nat) : Decidable (Direct i) := by unfold Direct;infer_instance
instance (i : Nat) : Decidable (Later i) := by unfold Later;infer_instance
instance (i : Nat) : Decidable (Already i) := by unfold Already;infer_instance
instance (i : Nat) : Decidable (Window i) := by unfold Window;infer_instance

def times := (List.range 8615).filter fun j => decide (Direct j ∨ Later j)

theorem complete (i : Nat) : i ∈ times ↔ 2 ≤ (live i).length := by
  simp only [times,List.mem_filter,List.mem_range,decide_eq_true_eq,overlaps]
  unfold Direct Later
  omega

theorem census : times.Nodup ∧ times.length = 4524 ∧
    (times.filter fun j => decide (Already j)).length = 286 ∧
    (times.filter fun j => decide (Window j)).length = 260 ∧
    (times.filter fun j => decide (¬Already j ∧ ¬Window j)).length = 3978 := by
  refine ⟨List.nodup_range.sublist List.filter_sublist,?_⟩
  decide +kernel

end AtlasFrontier.LastFailure.Lost260
