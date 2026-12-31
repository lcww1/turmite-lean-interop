import Sweep32.Twins
import Switch32.Entries
import Sweep32.Census
import Sweep32.Square
import Sweep32.Chain
import Sweep32.Group1
import Sweep32.Group2
import Sweep32.Group3
import Sweep32.Group4
import Sweep32.Group5
import Sweep32.Group6
import Sweep32.Group7
import Sweep32.Group8
import Sweep32.Group9
import Sweep32.Group10
import Sweep32.Group11

/-! At the final displacement two distinct old extremes disappear
on one landing, with different histories since the census. -/
namespace AtlasFrontier.SwitchGuard.Loss32
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay Events
open LastFailure LastFailure.Switch
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

theorem complete (sx sy : Bool) (z : Cell) (v : Nat) :
    (Extreme sx sy (Reached word 33554432) z ∧ rank (pos word blank) z 33554432 = v) ↔
    ∃ r ∈ rows, r.east = sx ∧ r.north = sy ∧ r.site = z ∧ initial r = v :=
  complete_of Switch32.checked sx sy z v


private theorem verified {a : Snapshot} {t n : Nat} {r : Loss}
    (first : Extreme r.east r.north (Reached word 33554432) r.site)
    (before : walk word blank t = decode thin a)
    (ok : r.test thin word a n = true)
    (when : t+n+1 = r.time) (later : 33554432 < r.time) : Accurate r := by
  obtain ⟨e,k,src,dst,over,ne⟩ := Loss.witness Landing.first_three before ok when
  have eq : r.time-1 = t+n := by omega
  refine ⟨later,eq.symm ▸ src,dst,?_,eq.symm ▸ k⟩
  intro u lo
  exact ⟨fun x => Nat.lt_of_not_le fun h => ne (x.2 _ ⟨_,h,dst⟩ over),
    fun hi => first.between e lo (by omega)⟩

theorem correct (r : Loss) (h : r ∈ rows) : Accurate r := by
  have first := ((complete r.east r.north r.site (initial r)).mpr ⟨r,h,rfl,rfl,rfl,rfl⟩).1
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact verified first state34442240 test34442402 rfl (by decide)
  · exact verified first state34443264 test34443414 rfl (by decide)
  · exact verified first state34443264 test34443558 rfl (by decide)
  · exact verified first state34443264 test34443670 rfl (by decide)
  · exact verified first state34444288 test34445190 rfl (by decide)
  · exact verified first state34447104 test34447151 rfl (by decide)
  · exact verified first state34447360 test34447935 rfl (by decide)
  · exact verified first state34448384 test34449287 rfl (by decide)
  · exact verified first state34454528 test34454540 rfl (by decide)
  · exact verified first state34458624 test34458676 rfl (by decide)
  · exact verified first state34458624 test34458692 rfl (by decide)
  · exact verified first state34458624 test34458708 rfl (by decide)
  · exact verified first state34458624 test34458772 rfl (by decide)
  · exact verified first state34458624 test34459172 rfl (by decide)
  · exact verified first state34458624 test34459484 rfl (by decide)
  · exact verified first state34458624 test34459520 rfl (by decide)
  · exact verified first state34458624 test34459536 rfl (by decide)
  · exact verified first state34458624 test34459552 rfl (by decide)
  · exact verified first state34458624 test34459616 rfl (by decide)
  · exact verified first state34458624 test34459632 rfl (by decide)
  · exact verified first state34458624 test34459648 rfl (by decide)
  · exact verified first state34459648 test34459664 rfl (by decide)
  · exact verified first state34459648 test34459680 rfl (by decide)
  · exact verified first state34459648 test34459696 rfl (by decide)
  · exact verified first state34459648 test34459997 rfl (by decide)
  · exact verified first state34460928 test34460981 rfl (by decide)
  · exact verified first state34461184 test34461281 rfl (by decide)
  · exact verified first state34462720 test34462861 rfl (by decide)
  · exact verified first state34462720 test34463001 rfl (by decide)
  · exact verified first state34464768 test34465130 rfl (by decide)
  · exact verified first state34464768 test34465562 rfl (by decide)
  · exact verified first state34464768 test34465562Away rfl (by decide)

theorem sharp (t : Nat) (lo : 33554432 ≤ t) :
    (∀ sx sy z, Extreme sx sy (Reached word 33554432) z →
      ¬ Extreme sx sy (Reached word t) z) ↔ 34465562 ≤ t :=
  sharp_of Switch32.checked correct t lo

private theorem away : Accurate r34465562Away := correct _ (by decide +kernel)
private theorem here : Accurate r34465562 := correct _ (by decide +kernel)

/-- During the last 432 clocks only these two original marks survive.
New extremes are unrestricted. -/
theorem last (sx sy : Bool) (z : Cell) (t : Nat)
    (lo : 34465130 ≤ t) (hi : t < 34465562) :
    (Extreme sx sy (Reached word 33554432) z ∧ Extreme sx sy (Reached word t) z) ↔
      sx = false ∧ sy = true ∧ (z = (-264,543) ∨ z = (-265,542)) := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨r,h,rfl,rfl,rfl,_⟩ := (complete sx sy z _).mp ⟨a,rfl⟩
    have lt := ((correct r h).2.2.2.1 t (by omega)).mp b
    have mem : r ∈ rows.filter (fun r => 34465130 < r.time) :=
      List.mem_filter.mpr ⟨h,decide_eq_true (by omega)⟩
    rw [final_two.1] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide
  · rintro ⟨rfl,rfl,rfl|rfl⟩
    · exact ⟨(away.2.2.2.1 _ (by decide)).mpr (by decide),(away.2.2.2.1 _ (by omega)).mpr hi⟩
    · exact ⟨(here.2.2.2.1 _ (by decide)).mpr (by decide),(here.2.2.2.1 _ (by omega)).mpr hi⟩

theorem trace : reads blank 34465559 := trace_of state34464768

theorem joint : Joint word false true (-264,543) (-265,542) 34465561 := by
  have a := (away.2.2.2.1 34465559 (by decide)).mpr (by decide)
  have c := (here.2.2.2.1 34465559 (by decide)).mpr (by decide)
  obtain ⟨start,_,_,_,_,_,stop,_,_,land,_,_⟩ := trace
  apply (Extreme.third_iff a c (by decide) start).mpr
  exact ⟨stop,by rw [land]; unfold Outer; decide +kernel⟩

/-- The parity theorem alone recovers the departure count at C,
without using a count test there. -/
theorem saturation : rank (pos word blank) (-265,542) 34465561 = 3 := by
  have src : pos word blank 34465561 = (-265,542) := here.2.1
  exact joint.count (i:=34465559) (by decide) (by rw [src]; decide)
    Landing.first_three (by decide) (by decide) trace.1

theorem update (z : Cell) :
    Extreme false true (Reached word 34465562) z ↔ z = (-265,543) ∨
      (Extreme false true (Reached word 34465561) z ∧ z ≠ (-264,543) ∧ z ≠ (-265,542)) := by
  have eq : pos word blank 34465562 = (-265,543) := here.2.2.1
  rw [← eq]
  exact joint.update (by decide) z

theorem unchanged (sx sy : Bool) (diff : ¬ (sx = false ∧ sy = true)) (z : Cell) :
    Extreme sx sy (Reached word 34465562) z ↔ Extreme sx sy (Reached word 34465561) z := by
  have src : pos word blank 34465561 = (-265,542) := here.2.1
  exact joint.1.unchanged (by rw [src]; decide) joint.2.2.1 diff z

/-- Prior visits are all departures strictly before the joint landing.
The fourth visit to C is its losing departure. -/
theorem prior (i : Nat) (hi : i < 34465562) :
    (pos word blank i = (-264,543) ↔ i ∈ [32687411,32687415,34465559]) ∧
    (pos word blank i = (-265,542) ↔ i ∈ [32687393,32687397,32687401,34465561]) := by
  have src : pos word blank 34465561 = (-265,542) := here.2.1
  by_cases lt : i < 34465561
  · constructor
    · refine Step24.exhaust [32687411,32687415,34465559] (by decide) ?_
        (show rank (pos word blank) (-264,543) 34465561 = 3 from away.2.2.2.2) lt
      intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl
      · exact ⟨by decide,((Switch32.previous _ (by decide)).1.mpr (by decide))⟩
      · exact ⟨by decide,((Switch32.previous _ (by decide)).1.mpr (by decide))⟩
      · exact ⟨by decide,trace.1⟩
    · have smaller : (pos word blank i = (-265,542) ↔ i ∈ [32687393,32687397,32687401]) := by
        refine Step24.exhaust [32687393,32687397,32687401] (by decide) ?_
          (show rank (pos word blank) (-265,542) 34465561 = 3 from here.2.2.2.2) lt
        intro j hj
        have low : j < 33554432 := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
          omega
        exact ⟨by omega,(Switch32.previous j low).2.mpr hj⟩
      rw [smaller]
      simp [Nat.ne_of_lt lt]
  · rw [show i = 34465561 by omega,src]
    decide

private theorem monotone (z : Cell) {i j : Nat} (le : i ≤ j) :
    rank (pos word blank) z i ≤ rank (pos word blank) z j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; split <;> omega

/-- Every count is three up to loss, with one precisely timed exception.
The visit at 34,465,559 contributes at the *next* clock. -/
theorem departures (r : Loss) (h : r ∈ rows) (t : Nat) (lo : 33554432 ≤ t) (hi : t < r.time) :
    rank (pos word blank) r.site t =
      if r.site = (-264,543) ∧ t ≤ 34465559 then 2 else 3 := by
  have count : r.count = 3 := beq_iff_eq.mp (List.all_eq_true.mp final_two.2 r h)
  have start := ((complete r.east r.north r.site (initial r)).mpr ⟨r,h,rfl,rfl,rfl,rfl⟩).2
  have finish := (correct r h).2.2.2.2
  have lower := monotone r.site lo
  have upper := monotone r.site (show t ≤ r.time-1 by omega)
  unfold initial at start
  by_cases eq : r.site = (-264,543)
  · rw [eq] at lower upper start ⊢
    have cap : rank (pos word blank) (-264,543) 34465561 = 3 := away.2.2.2.2
    have step : rank (pos word blank) (-264,543) 34465560 =
        rank (pos word blank) (-264,543) 34465559 + 1 := by
      rw [show 34465560 = 34465559+1 by decide,rank,ite_eq_left trace.1.symm]
    have l := monotone (-264,543) (show 33554432 ≤ 34465559 by decide)
    have u := monotone (-264,543) (show 34465560 ≤ 34465561 by decide)
    have small : rank (pos word blank) (-264,543) 33554432 = 2 := start
    by_cases before : t ≤ 34465559
    · have := monotone (-264,543) before
      rw [ite_eq_left ⟨rfl,before⟩]
      omega
    · have := monotone (-264,543) (show 34465560 ≤ t by omega)
      rw [eq] at finish
      rw [ite_eq_right (fun x => before x.2)]
      omega
  · rw [ite_eq_right eq] at start
    rw [ite_eq_right (fun x => eq x.1)]
    omega

theorem fresh : ¬ Reached word 34465561 (-265,543) := by
  have eq : pos word blank 34465562 = (-265,543) := here.2.2.1
  rw [← eq]
  exact (joint.1.replacement joint.2.2.1).1

theorem return17 :
    (∀ i, 34465562 ≤ i → i < 34465579 → pos word blank i ≠ (-264,543)) ∧
    pos word blank 34465579 = (-264,543) ∧ dir word blank 34465579 = .east ∧
    old word blank 34465579 = 3 := return_of finish

def rest := walk word (decode thin NorthwestPair.at34465562) 27121894

theorem remaining : Middle ↔ Clean rest ∧ Input rest := by
  rw [Switch32.remaining]
  unfold Step32.remainder rest
  rw [← Switch32.checkpoint.1,← finish,join,join]

theorem join_tail {c : Snapshot}
    (tail : Segment thin word NorthwestPair.at34465562 c 27121894) (ok : probe c = true) :
    Middle := Switch32.join_tail (interval.append tail) ok

theorem candidate (tail : Segment thin word NorthwestPair.at34465562 Candidate.proposed 27121894) :
    Entrance 62357192 := entrance (join_tail tail Candidate.accepts)

end AtlasFrontier.SwitchGuard.Loss32
