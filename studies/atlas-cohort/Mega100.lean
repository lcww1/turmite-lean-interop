import Mega100.LLRRRRLRRLRLRLRR
import Mega100.Join
import Mega100.Visits
import Mega88
import Cohort.Primitive

/-! Close the last 616 blocks and the saved terminal handoff for
LLRRRRLRRLRLRLRR. All results here concern the trajectory from blank. -/

namespace AtlasFrontier.Mega100
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band a0)
open AtlasFrontier.Mega100.LLRRRRLRRLRLRLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem exact_horizons (n : Nat) :
    (Octa.Fits (ant band) grid0 n ↔ n ≤ 92794292) ∧
    (Octa.Fits (ant band) grid1 n ↔ n ≤ 95313813) :=
  ⟨Octa.horizon prior0 first_exit0.2.2 n,
   Octa.horizon prior1 first_exit1.2.2 n⟩

/-- Every departure stays within the final write window despite all three
storage frames extending outside it. -/
theorem physical_bound :
    ∀ i, i < 102367232 → Mega56Handoff.grid.Inside (pos (ant band) blank i) := by
  have early := Mega88.Guarded.extend Mega88.LLRRRRLRRLRLRLRR.replay
    Mega88.physical_bound continuation0
  have middle := Mega88.Guarded.extend lifted0 early continuation1
  exact Mega88.Guarded.extend lifted1 middle continuation2

abbrev finish := walk (ant band) blank 102367232

theorem checkpoint : finish = decode Mega56Handoff.grid Mega56Handoff.at102367232 :=
  endpoint.trans Join.terminal_eq

theorem prefixProof : Times.Prior := by
  refine ⟨?_,?_⟩
  · rw [SparseReplay.start]
    exact checkpoint
  rw [SparseReplay.start]
  exact physical_bound

/-- Discharge exactly the former bridge obligation. -/
theorem bridge :
    Segment Mega56Handoff.grid (ant band) Mega88.widened Mega56Handoff.at102367232 10092544 :=
  ReplayCut.suffix (n := 102367232) (t := 92274688) prefixProof (by decide) Mega88.widened_prefix

/-- Support counts phases that have not returned to zero. -/
theorem support_count :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 249011 ∧
      ∀ z, z ∈ cells ↔ finish.symbols z ≠ 0 := by
  rw [checkpoint]
  exact Join.size

theorem exact_support (f : Replay.Frame) :
    (∀ z, finish.symbols z ≠ 0 → f.Inside z) ↔
    f.west ≤ -317 ∧ 277 < f.west + f.width ∧
    f.south ≤ -275 ∧ 281 < f.south + f.height := by
  rw [checkpoint]
  constructor
  · intro h
    obtain ⟨west,east,south,north⟩ := Join.extremes
    exact ⟨(h (-317,3) (by rw [west]; decide)).1,
           (h (277,170) (by rw [east]; decide)).2.1,
           (h (-59,-275) (by rw [south]; decide)).2.2.1,
           (h (-66,281) (by rw [north]; decide)).2.2.2⟩
  · intro bounds z nz
    have inside : Mega56Handoff.grid.Inside z := by
      by_cases h : Mega56Handoff.grid.Inside z
      · exact h
      · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
    change (⟨-317,-275,595,557,4⟩ : Replay.Frame).Inside z at inside
    simp only [Replay.Frame.Inside] at inside
    unfold Replay.Frame.Inside
    omega

/-- The last segment ends eleven moves inside a pre-existing block. -/
theorem complete :
    Segment Mega56Handoff.grid (ant band) initial (Mega56Handoff.cut 11 (by decide)) 102375435 :=
  Times.atCut prefixProof 11 (by decide)

theorem entered : band.Entry a0 (TurmiteLean.Highways.orbit band.word 102375435) :=
  Times.entered prefixProof

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

theorem classified : Classified band blank 102375435 208 1 true :=
  Mega88.classified_if_bridge bridge

theorem flexible : Flexible band blank 208 := classified.outcome

theorem clocks : Translation.Join band.word (-2,-2) 208 102375434 :=
  Times.clocks prefixProof

theorem rectangle_lags (S q : Nat) (v : Cell) :
    LastFailure.Good band.word S q v ↔ 102375679 ≤ S ∧ Allowed 208 (-2,-2) q v :=
  Times.rectangle_lags prefixProof S q v

theorem blocker {S m : Nat} (lo : 102375435 ≤ S) (hi : S < 102375679) (hm : 0 < m) :
    LastFailure.Clash band.word S (208*m) (scale (-2,-2) m) 0 (-301,-185) 10 9 :=
  Times.blocker prefixProof lo hi hm

theorem clashes (i m j : Nat) (hm : 0 < m) (z : Cell) (l r : Nat) :
    LastFailure.Clash band.word (102375435+i) (208*m) (scale (-2,-2) m) j z l r ↔
      let t := i + 208*m*j
      t < 244 ∧ -301 ≤ z.1 ∧ z.1 ≤ Times.east t ∧ -185 ≤ z.2 ∧ z.2 ≤ Times.north t ∧
      l = Times.left z ∧ r = Times.right m z :=
  Times.clashes prefixProof i m j hm z l r

theorem overlaps (i m j : Nat) (hm : 0 < m) (z : Cell) :
    (∃ l r, LastFailure.Clash band.word (102375435+i) (208*m) (scale (-2,-2) m) (j+1) z l r) ↔
      m = 1 ∧ j = 0 ∧ ((i < 36 ∧ z = (-301,-185)) ∨ (i < 3 ∧ z = (-301,-184))) :=
  Times.overlaps prefixProof i m j hm z

theorem visits :
    ∃ h : Plan (ant band) blank, h.N = 102375435 ∧ h.p = 208 ∧ h.v = (-2,-2) ∧
    ∀ K, 102377343 ≤ K → h.Clear K ∧ h.MinimumVisits K 1 :=
  Times.visits prefixProof

theorem late {t : Nat} (ht : 102377343 ≤ t) :
    let i := (t-102375435)%208
    rank Times.X (Times.X t) (t+horizon 208 (-2,-2)+1) = Times.degree i ∧
    ((∀ u, Times.X u = Times.X t → u = t) ↔ (i = 2 ∨ i = 8 ∨ i = 30 ∨ i = 116)) :=
  Times.late prefixProof ht

namespace Tests

theorem crossings :
    MovingReplay.run grid0 (ant band) 1 at92794292 = none ∧
    MovingReplay.run grid1 (ant band) 1 after92794292 ≠ none ∧
    MovingReplay.run grid1 (ant band) 1 at95313813 = none ∧
    MovingReplay.run grid (ant band) 1 after95313813 ≠ none := by decide +kernel

theorem reject_transfers :
    pad0.check at92794292 {after92794292 with heading := .south} = false ∧
    pad1.check at95313813 at95313813 = false ∧
    pad1.check at95313813 {after95313813 with heading := .north} = false := by decide +kernel

theorem reject_split :
    Mega88.Guarded.check Mega88.window88 grid0 (ant band) at92793856 435 at92794292 = false ∧
    Mega88.Guarded.check Mega88.window88 grid1 (ant band) after92794292 587 at92794880 = false ∧
    Mega88.Guarded.check Mega88.window88 grid1 (ant band) at95312896 916 at95313813 = false ∧
    Mega88.Guarded.check Mega88.window88 grid (ant band) after95313813 106 at95313920 = false :=
  by decide +kernel

theorem reject_final :
    Mega88.Guarded.check Mega88.window88 grid (ant band) at102366208 1024
      {at102367232 with board := at102366208.board} = false ∧
    Mega88.Guarded.check Mega88.window88 grid (ant band) at102366208 1024
      {at102367232 with heading := .south} = false := by decide +kernel

theorem reject_repack :
    Octa.Repack.check grid at102367232 Join.terminal {Join.target with heading := .south} = false ∧
    Octa.Repack.check grid at102367232 Join.terminal {Join.target with board := .empty} = false ∧
    Octa.Repack.check grid at102367232 {Join.terminal with west := -318} Join.target = false :=
  by decide +kernel

theorem final_pose : finish.cell = (-250,-216) ∧ finish.heading = .north := by
  rw [finish,endpoint]
  decide +kernel

end Tests
end AtlasFrontier.Mega100
