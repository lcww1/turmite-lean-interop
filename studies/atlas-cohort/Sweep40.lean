import Sweep40.Contrast
import Sweep40.Gap5886
import Sweep40.Chain
import Sweep40.Census
import Sweep40.Group1
import Sweep40.Group2
import Sweep40.Group3
import Sweep40.Group4
import Sweep40.Group5
import Sweep40.Group6
import Sweep40.Group7
import Sweep40.Group8
import Sweep40.Group9
import Sweep40.Group10
import Sweep40.Group11

/-! Thirty-one old extremes are displaced on 31 different landings.
Sixteen of those landings also displace a more recent extreme. -/
namespace AtlasFrontier.SwitchGuard.Loss40
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay Events
open LastFailure LastFailure.Switch
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

theorem complete (sx sy : Bool) (z : Cell) (v : Nat) :
    (Extreme sx sy (Reached word 41943040) z ∧ rank (pos word blank) z 41943040 = v) ↔
    ∃ r ∈ rows, r.east = sx ∧ r.north = sy ∧ r.site = z ∧ r.count = v :=
  complete_of Switch40.checked sx sy z v



theorem correct (r : Loss) (h : r ∈ rows) : Evidence r := by
  have first := (complete r.east r.north r.site r.count).mpr ⟨r,h,rfl,rfl,rfl,rfl⟩
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact verified first state44048384 test44048792 rfl (by decide)
  · exact verified first state44048384 test44049356 rfl (by decide)
  · exact verified first state44049408 test44050032 rfl (by decide)
  · exact verified first state44049408 test44050112 rfl (by decide)
  · exact verified first state44049408 test44050224 rfl (by decide)
  · exact verified first state44051456 test44051712 rfl (by decide)
  · exact verified first state44053504 test44054053 rfl (by decide)
  · exact verified first state44054528 test44054741 rfl (by decide)
  · exact verified first state44055552 test44056061 rfl (by decide)
  · exact verified first state44060672 test44061614 rfl (by decide)
  · exact verified first state44065536 test44065718 rfl (by decide)
  · exact verified first state44065536 test44065734 rfl (by decide)
  · exact verified first state44065536 test44065750 rfl (by decide)
  · exact verified first state44065792 test44065814 rfl (by decide)
  · exact verified first state44065792 test44066422 rfl (by decide)
  · exact verified first state44065792 test44066766 rfl (by decide)
  · exact verified first state44065792 test44066786 rfl (by decide)
  · exact verified first state44065792 test44066802 rfl (by decide)
  · exact verified first state44065792 test44066818 rfl (by decide)
  · exact verified first state44066816 test44066882 rfl (by decide)
  · exact verified first state44066816 test44066898 rfl (by decide)
  · exact verified first state44066816 test44066914 rfl (by decide)
  · exact verified first state44066816 test44066930 rfl (by decide)
  · exact verified first state44066816 test44066946 rfl (by decide)
  · exact verified first state44066816 test44066962 rfl (by decide)
  · exact verified first state44066816 test44067555 rfl (by decide)
  · exact verified first state44067840 test44068571 rfl (by decide)
  · exact verified first state44067840 test44068855 rfl (by decide)
  · exact verified first state44069888 test44070451 rfl (by decide)
  · exact verified first state44069888 test44070607 rfl (by decide)
  · exact verified first state44072704 test44072756 rfl (by decide)

/-- These are all losses at the listed clocks, across all four orders. -/
theorem exact_losses (r : Loss) (h : r ∈ rows) (u v : Bool) (z : Cell) :
    (Extreme u v (Reached word (r.time-1)) z ∧ ¬ Extreme u v (Reached word r.time) z) ↔
      u = r.east ∧ v = r.north ∧ z ∈ displaced r := by
  rw [(correct r h).classify]
  unfold displaced
  cases pair r <;> simp

theorem read_iff (r : Loss) (h : r ∈ rows) :
    (Extreme r.east r.north (Reached word (r.time-1)) (A r) ∧
      ¬ Extreme r.east r.north (Reached word r.time) (A r)) ↔
    old word blank (r.time-4) = 0 := (correct r h).predict

/-- A comparison on two identically oriented squares of the same blank
walk. The four reads and relative positions agree, the loss sets differ. -/
theorem contrast :
    Contrast.Square blank 3740690 (-173) (-20) ∧
    Contrast.Square blank 44048788 (-290) 567 ∧
    (∀ z, (Extreme false true (Reached word 3740693) z ∧
      ¬ Extreme false true (Reached word 3740694) z) ↔ z = (-173,-20)) ∧
    (∀ z, (Extreme false true (Reached word 44048791) z ∧
      ¬ Extreme false true (Reached word 44048792) z) ↔
        z = (-290,567) ∨ z = (-289,568)) := by
  have mem : r44048792 ∈ rows := by decide +kernel
  have h := correct _ mem
  obtain ⟨a,b,c,d,e,f,g,i,_⟩ := h.approach
  refine ⟨Contrast.square,⟨a,b,c,d,e,f,g,i,h.history.2.2.1⟩,Contrast.single,?_⟩
  intro z
  have p := h.classify false true z
  have pairOK : pair r44048792 = true := by decide +kernel
  simp only [pairOK,and_true] at p
  exact ⟨fun q => (p.mp q).2.2,fun q => p.mpr ⟨rfl,rfl,q⟩⟩

theorem sharp (t : Nat) (lo : 41943040 ≤ t) :
    (∀ sx sy z, Extreme sx sy (Reached word 41943040) z →
      ¬ Extreme sx sy (Reached word t) z) ↔ 44072756 ≤ t :=
  sharp_of Switch40.checked (fun r h => (correct r h).history) t lo

theorem endpoint :
    pos word blank 44072756 = (-274,608) ∧ dir word blank 44072756 = .north := by
  rw [pos,dir,finish]
  exact ⟨rfl,rfl⟩

def rest := walk word (decode thin LastWest.at44072756) 17514700

theorem remaining : Middle ↔ Clean rest ∧ Input rest := by
  rw [Switch40.remaining]
  unfold Step40.remainder rest
  rw [← Switch40.checkpoint.1,← finish,join,join]

theorem join_tail {c : Snapshot}
    (tail : Segment thin word LastWest.at44072756 c 17514700) (ok : probe c = true) :
    Middle := Switch40.join_tail (interval.append tail) ok

theorem candidate (tail : Segment thin word LastWest.at44072756 Candidate.proposed 17514700) :
    Entrance 62357192 := entrance (join_tail tail Candidate.accepts)

end AtlasFrontier.SwitchGuard.Loss40
