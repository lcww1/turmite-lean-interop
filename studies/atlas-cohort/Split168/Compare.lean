import Split168.Schedule

/-! All literal discrepancies, including their phases and forward copies.
The first interruption has three stages. The second has just one. -/
namespace AtlasFrontier.Short19.LRLLRRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
open TurmiteInterop.Itinerary (scale)
open Diagonal (Contact)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
attribute [local irreducible] orbit

def anchor (r : Contact) : Cell := if r.lo < 300 then (46,-26) else (47,-29)

def pool : Panel := ⟨45,-29,3,4⟩

private theorem bounded {r : Contact} (mem : r ∈ contacts) {z : Cell}
    (h : axis.Patch r.cell (anchor r) z) : pool.Inside z := by
  simp [contacts] at mem
  rcases mem with rfl|rfl|rfl|rfl <;>
    simp [Diagonal.Patch,anchor,pool,Panel.Inside,axis,Diagonal.X,Diagonal.Y,Diagonal.rawX,
          Diagonal.rawY,Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy] at * <;> omega

private theorem filled {r : Contact} (mem : r ∈ contacts) (z : Cell)
    (h : axis.Patch r.cell (anchor r) z) :
    axis.idle z ∧ (orbit band.word 192632).symbols z ≠ 0 ∧ axis.Q z := by
  rw [(Comparison.state_at seg192632).2.2]
  have ok : ∀ row ∈ contacts, ∀ u ∈ pool.cells,
      axis.X (anchor row) ≤ axis.X u ∧ axis.X u ≤ axis.X row.cell ∧
      axis.Y row.cell ≤ axis.Y u ∧ axis.Y u ≤ axis.Y (anchor row) →
        axis.idle u ∧ grid.read at192632.board u ≠ 0 ∧ axis.Q u := by decide +kernel
  exact ok r mem z (pool.covers (bounded mem h)) h

theorem patch {m i : Nat} {row : Contact} (mem : row ∈ contacts) (hit : row.Covers m i)
    (j : Nat) (z : Cell) (l r : Nat) :
    Clash band.word (192632+i) (168*m) (scale (2,-2) m) j z l r ↔
      j = 0 ∧ r = 0 ∧ axis.Patch row.cell (anchor row) z ∧
      grid.read at192632.board z = l := by
  have reach : ∀ u ∈ contacts, ∀ v ∈ marks, axis.X v ≤ axis.X u.cell →
      axis.Y u.cell ≤ axis.Y v → axis.X (anchor u) ≤ axis.X v ∧ axis.Y v ≤ axis.Y (anchor u) :=
    by decide +kernel
  have limits : ∀ u ∈ contacts, u.m = 5 ∧ 100 ≤ u.lo := by decide +kernel
  obtain ⟨eq,lo⟩ := limits row mem
  have five : m = 5 := hit.1.trans eq
  have later := hit.2.1
  subst m
  have next := pass_next 5 i (by decide) (by change 100 ≤ i; omega)
  rw [← (Comparison.state_at seg192632).2.2]
  exact solver.tail.exact_patch solver.boundary (by omega) (by omega) (by decide : 0 < 5)
    next (located mem hit).1.1 (reach row mem) (filled mem)

/-- An entry gives a site, its phase, and its interval of offsets.
The two endpoints have the usual inclusive and exclusive conventions. -/
structure Site where
  z : Cell
  phase : Nat
  lo : Nat
  stop : Nat

def losses : List Site := [
  ⟨(45,-26),1,177,227⟩,
  ⟨(46,-26),1,177,233⟩,
  ⟨(45,-27),4,183,227⟩,
  ⟨(46,-27),2,183,233⟩,
  ⟨(47,-29),1,351,395⟩]

def Report (i : Nat) (z : Cell) (l : Nat) :=
  ∃ s ∈ losses, z = s.z ∧ l = s.phase ∧ s.lo ≤ i ∧ i < s.stop

private theorem row_report {m i : Nat} {u : Contact} (mem : u ∈ contacts)
    (h : u.Covers m i) (z : Cell) (l : Nat) :
    axis.Patch u.cell (anchor u) z ∧ grid.read at192632.board z = l ↔ Report i z l := by
  have ok : ∀ x ∈ pool.cells, ∀ s ∈ losses, x = s.z →
      grid.read at192632.board x = s.phase := by decide +kernel
  have known : ∀ r ∈ contacts, ∀ x ∈ pool.cells,
      axis.X (anchor r) ≤ axis.X x ∧ axis.X x ≤ axis.X r.cell ∧
      axis.Y r.cell ≤ axis.Y x ∧ axis.Y x ≤ axis.Y (anchor r) →
      ∃ s ∈ losses, x = s.z ∧ s.lo ≤ r.lo ∧ r.stop ≤ s.stop := by decide +kernel
  constructor
  · rintro ⟨inside,rfl⟩
    have x := pool.covers (bounded mem inside)
    obtain ⟨s,sm,e,b,c⟩ := known u mem z x inside
    exact ⟨s,sm,e,ok z x s sm e,Nat.le_trans b h.2.1,Nat.lt_of_lt_of_le h.2.2 c⟩
  rintro ⟨s,sm,rfl,rfl,lo,hi⟩
  have all : ∀ r ∈ contacts, ∀ b ∈ losses, b.lo < r.stop → r.lo < b.stop →
      (axis.X (anchor r) ≤ axis.X b.z ∧ axis.X b.z ≤ axis.X r.cell ∧
       axis.Y r.cell ≤ axis.Y b.z ∧ axis.Y b.z ≤ axis.Y (anchor r)) ∧
       grid.read at192632.board b.z = b.phase := by decide +kernel
  exact all u mem s sm (Nat.lt_of_le_of_lt lo h.2.2) (Nat.lt_of_le_of_lt h.2.1 hi)

theorem discrepancies (m i j : Nat) (z : Cell) (l r : Nat)
    (hm : 0 < m) (late : waitFor m ≤ i) :
    Clash band.word (192632+i) (168*m) (scale (2,-2) m) j z l r ↔
    m = 5 ∧ j = 0 ∧ r = 0 ∧ Report i z l := by
  by_cases bad : ¬ Pass m (192632+i)
  · obtain ⟨row,mem,h⟩ := (coverage m i hm late).mp bad
    have all : ∀ u ∈ contacts, u.m = 5 := by decide +kernel
    rw [patch mem h,row_report mem h]
    exact ⟨fun x => ⟨h.1.trans (all row mem),x⟩,And.right⟩
  have ok := Classical.byContradiction bad
  constructor
  · intro c
    obtain ⟨B,h⟩ := ok
    exact False.elim ((Clash.free h.readings h.positive h.moves).mp ⟨B,h⟩ j z l r c)
  rintro ⟨rfl,_,_,s,sm,_,_,lo,hi⟩
  have stopped := (schedule _ _ hm).mp ok
  simp [losses] at sm
  unfold Lost at stopped
  rcases sm with rfl|rfl|rfl|rfl|rfl <;> dsimp at lo hi <;> omega

theorem census : (losses.map Site.z).Nodup ∧
    (losses.map fun s => s.stop-s.lo).sum = 244 ∧
    (contacts.map fun r => r.stop-r.lo).sum = 100 := by decide +kernel

end AtlasFrontier.Short19.LRLLRRL
