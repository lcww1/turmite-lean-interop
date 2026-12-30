import LRPowers.Boxes

/-! Exact conflicts on the forward quadrant. Unlike disagreements at
the head, a field conflict can remain unread forever. -/
namespace AtlasFrontier.LRPowers
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 150000
attribute [local irreducible] orbit
set_option Elab.async false
set_option synthInstance.maxSize 1024
variable {k m S T : Nat} (hk : 0 < k) {z : Cell}

def Conflict (w : Word) (T m : Nat) (z : Cell) : Prop :=
  (orbit w (T+104*m)).symbols (shift drift m z) ≠ (orbit w T).symbols z

theorem preserve {w : Word} (e : Translation.Events w drift 104 T) (lo : T ≤ S) :
    Conflict w S m z ↔ Conflict w T m z := by
  have tr : Translation.Events w (scale drift m) (104*m) T := by
    intro i hi
    exact (repeat_observe e i hi m).trans (by simp [translate,shift,scale])
  unfold Conflict
  rw [show shift drift m z = shift (scale drift m) 1 z by simp [shift,scale]]
  exact ⟨fun bad ok => bad (agreement tr ok S lo),fun bad => conflict_persists tr bad lo⟩

def six : List Cell := [(15,-6),(15,-1),(16,-5),(16,-4),(16,-3),(16,-2)]
def extra : List Cell := [(15,-5),(15,-4),(15,-3),(15,-2)]
def fourteen : List Cell :=
  six ++ [(14,-7),(14,-6),(14,-5),(14,-3),(14,-2),(14,-1),(14,5),(14,10)]
def twelve : List Cell := six ++ [(14,-7),(14,-6),(14,-5),(14,0),(14,5),(14,10)]

def sites (k m : Nat) : List Cell :=
  if k=1 then (if m=1 then fourteen else twelve) else
  if k=2 then six else six ++ extra

def quadrant (k : Nat) (z : Cell) :=
  if k=1 then 14 ≤ z.1 ∧ z.2 ≤ 10 else 15 ≤ z.1 ∧ z.2 ≤ 9

theorem sizes (k m : Nat) : (sites k m).Nodup ∧
    (sites k m).length = (if k=1 then (if m=1 then 14 else 12) else if k=2 then 6 else 10) := by
  unfold sites; split <;> split <;> decide +kernel

private def window : Panel := ⟨14,-22,8,33⟩

private theorem exterior (q : 14 ≤ z.1 ∧ z.2 ≤ 10) (off : ¬ window.Inside z) :
    ¬grid.Inside z ∧ ¬grid.Inside (shift drift 1 z) := by
  simp only [Frame.Inside,Panel.Inside,window,grid,shift] at *
  omega

private def rawTest (y : Cell) (a b : Nat) : Bool :=
  decide (15 ≤ y.1 ∧ y.2 ≤ 9 →
        (y ∈ six ∧ a=1 ∧ b=0) ∨ (y ∈ extra ∧ y ∉ six ∧ a=4 ∧ b=0) ∨
        (y ∉ six ∧ y ∉ extra ∧ a=b))

private theorem raw (q : 15 ≤ z.1 ∧ z.2 ≤ 9) :
    let a := grid.read at10077.board z
    let b := grid.read at10181.board (shift drift 1 z)
    (z ∈ six ∧ a=1 ∧ b=0) ∨ (z ∈ extra ∧ z ∉ six ∧ a=4 ∧ b=0) ∨
    (z ∉ six ∧ z ∉ extra ∧ a=b) := by
  have test : (window.cells.all fun y =>
      rawTest y (grid.read at10077.board y) (grid.read at10181.board (shift drift 1 y))) = true := by decide +kernel
  by_cases inside : window.Inside z
  · have checked := List.all_eq_true.mp test _ (window.covers inside)
    unfold rawTest at checked
    exact of_decide_eq_true checked q
  have off := exterior (z := z) (by omega) inside
  have all : ((six ++ extra).all fun x => decide (window.Inside x)) = true := by decide +kernel
  have out : z ∉ six ++ extra := fun h => inside
    (of_decide_eq_true (List.all_eq_true.mp all _ h))
  refine Or.inr (Or.inr ⟨fun a => out (List.mem_append.mpr (.inl a)),
    fun b => out (List.mem_append.mpr (.inr b)),?_⟩)
  simp only [Frame.read,ite_eq_right off.1,ite_eq_right off.2]

theorem common (hm : 0 < m) (lo : 10077 ≤ S) (q : 15 ≤ z.1 ∧ z.2 ≤ 9) :
    Conflict (rule k hk) S m z ↔ z ∈ six ∨ 3 ≤ k ∧ z ∈ extra := by
  rw [preserve (events hk) lo]
  cases m with
  | zero => omega
  | succ n =>
    have next : safe (shift drift 1 z) := by simp only [safe,shift]; omega
    have eq := field hk (m := n) (S := 10181) (by decide) _ next
    unfold Conflict
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm,← add_shift drift n 1,
      eq,(count10181.state k hk).2.2,(count10077.state k hk).2.2]
    rw [show root.turns.length=2 by rfl]
    rcases raw q with ⟨in₁,a,b⟩|⟨in₂,out,a,b⟩|⟨out₁,out₂,e⟩
    · rw [a,b,Nat.zero_mod,Nat.mod_eq_of_lt (by omega)]
      exact iff_of_true (by decide) (.inl in₁)
    · rw [a,b,Nat.zero_mod]
      have h : k=1 ∨ k=2 ∨ 3≤k := by omega
      rcases h with rfl|rfl|h
      · simp [out]
      · simp [out]
      rw [Nat.mod_eq_of_lt (by omega)];exact iff_of_true (by decide) (.inr ⟨h,in₂⟩)
    · simp [e,out₁,out₂]

private def rootTest (y : Cell) (a b : Nat) : Bool :=
  decide ((b % 2 ≠ a % 2) ↔ y ∈ fourteen)

private theorem root_check (q : 14 ≤ z.1 ∧ z.2 ≤ 10) :
    grid.read at10081.board (shift drift 1 z) % 2 ≠ grid.read at9977.board z % 2 ↔ z ∈ fourteen := by
  have test : (window.cells.all fun y =>
      rootTest y (grid.read at9977.board y) (grid.read at10081.board (shift drift 1 y))) = true := by decide +kernel
  by_cases inside : window.Inside z
  · have checked := List.all_eq_true.mp test _ (window.covers inside)
    unfold rootTest at checked
    exact of_decide_eq_true checked
  have off := exterior q inside
  have all : (fourteen.all fun x => decide (window.Inside x)) = true := by decide +kernel
  have out : z ∉ fourteen := fun h => inside (of_decide_eq_true (List.all_eq_true.mp all _ h))
  simp only [Frame.read,ite_eq_right off.1,ite_eq_right off.2]
  simp [out]

private theorem transfer (h : grid.read at10081.board (shift drift 1 z) % (k*2) ≠
    grid.read at9977.board z % (k*2) ↔ z ∈ fourteen) :
    Conflict (rule k hk) 9977 1 z ↔ z ∈ fourteen := by
  unfold Conflict
  rw [show 9977+104*1=10081 by rfl,(count10081.state k hk).2.2,(count9977.state k hk).2.2]
  exact h

private theorem root_one (q : 14 ≤ z.1 ∧ z.2 ≤ 10) :
    Conflict root 9977 1 z ↔ z ∈ fourteen :=
  transfer (by decide : 0 < 1) (root_check q)

private theorem binary {a b c : Nat} (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (c ≠ a ↔ ¬ (b ≠ a ↔ c ≠ b)) := by omega

private theorem combine (m : Nat) (z : Cell) :
    Conflict root 9977 (1+m) z ↔
      ¬ (Conflict root 9977 1 z ↔ Conflict root 10081 m (shift drift 1 z)) := by
  unfold Conflict
  rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_one,show 9977+104=10081 by rfl,
    Nat.add_comm 1 m,← add_shift drift m 1]
  exact binary (orbit_symbol_lt root _ _) (orbit_symbol_lt root _ _) (orbit_symbol_lt root _ _)

private theorem cancel (z : Cell) (lo : 14 ≤ z.1) :
    (¬ (z ∈ fourteen ↔ shift drift 1 z ∈ six)) ↔ z ∈ twelve := by
  have test : (window.cells.all fun y => decide
    ((¬ (y ∈ fourteen ↔ shift drift 1 y ∈ six)) ↔ y ∈ twelve)) = true := by decide +kernel
  by_cases inside : window.Inside z
  · exact of_decide_eq_true (List.all_eq_true.mp test _ (window.covers inside))
  have all : ((fourteen ++ twelve ++ six.map (back drift 1)).all
      fun x => decide (14 ≤ x.1 → window.Inside x)) = true := by decide +kernel
  have out : z ∉ fourteen ++ twelve ++ six.map (back drift 1) := fun h => inside
    (of_decide_eq_true (List.all_eq_true.mp all _ h) lo)
  simp only [List.mem_append,not_or] at out
  have miss : shift drift 1 z ∉ six := fun h =>
    out.2 (List.mem_map.mpr ⟨_,h,back_shift _ _ _⟩)
  simp [miss,out.1.1,out.1.2]

theorem root_inventory (hm : 0 < m) (q : 14 ≤ z.1 ∧ z.2 ≤ 10) :
    Conflict root 9977 m z ↔ z ∈ sites 1 m := by
  by_cases one : m=1
  · subst m; exact root_one q
  obtain ⟨n,hn,rfl⟩ : ∃ n, 0<n ∧ m=1+n := ⟨m-1,by omega,by omega⟩
  have later : Conflict root 10081 n (shift drift 1 z) ↔ shift drift 1 z ∈ six :=
    (common (by decide : 0<1) hn (by decide : 10077≤10081)
      (z := shift drift 1 z) (by simp only [shift];omega)).trans (by simp)
  rw [combine,root_one q,later,cancel z q.1,sites,ite_eq_left rfl,ite_eq_right one]

theorem inventory (hm : 0 < m) (lo : clock k ≤ S) (q : quadrant k z) :
    Conflict (rule k hk) S m z ↔ z ∈ sites k m := by
  by_cases one : k=1
  · subst k
    exact (preserve root_events lo).trans (root_inventory hm q)
  simp only [clock,quadrant,ite_eq_right one] at lo q
  rw [common hk hm lo q,sites,ite_eq_right one]
  by_cases two : k=2
  · simp [two]
  simp [two,show 3 ≤ k by omega]

end AtlasFrontier.LRPowers
