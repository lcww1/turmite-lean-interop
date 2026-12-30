import Mega48Handoff
import Frontier256.Bounds
import Moving.LLRRRRLRRLRLRLRR
import Mega56Handoff.Data

/-! Check the control's own entrance test conditionally on the supplied late state.
The nine local blocks and the query answers are unconditional. The blank prefix
to time 102,367,232 is *not* supplied by this file. -/

namespace AtlasFrontier.Mega56Handoff
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

abbrev row := Moving.LLRRRRLRRLRLRLRR.saved.row
abbrev window := Short.Through256.windows[112]
abbrev grid := window.frame 4

theorem part102368256 : Segment grid (ant band) at102367232 at102368256 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part102369280 : Segment grid (ant band) at102368256 at102369280 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part102370304 : Segment grid (ant band) at102369280 at102370304 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part102371328 : Segment grid (ant band) at102370304 at102371328 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part102372352 : Segment grid (ant band) at102371328 at102372352 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part102373376 : Segment grid (ant band) at102372352 at102373376 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part102374400 : Segment grid (ant band) at102373376 at102374400 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part102375424 : Segment grid (ant band) at102374400 at102375424 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part102376448 : Segment grid (ant band) at102375424 at102376448 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem firstEight : Segment grid (ant band) at102367232 at102375424 8192 :=
  Segment.append
    ((part102368256.append part102369280).append (part102370304.append part102371328))
    ((part102372352.append part102373376).append (part102374400.append part102375424))

abbrev cut (n : Nat) (h : n ≤ 1024) :=
  ReplayCut.checkpoint part102376448 (by decide) h

/-- The proposed entrance is eleven moves into the ninth verified block. -/
theorem last : Segment grid (ant band) at102375424 (cut 11 (by decide)) 11 :=
  (ReplayCut.cut part102376448 (by decide) (by decide : 11 ≤ 1024)).2.1

theorem queries :
    (window.targets band).length = 408 ∧
    (window.targets band).eraseDups.length = 222 := by decide +kernel

theorem cutoff : window.finished band = true := by decide +kernel

theorem match_all : Handoff.test row window grid (cut 11 (by decide)) = true :=
  by decide +kernel

theorem complete : Remaining row window (decode grid at102367232) 8203 :=
  (Handoff.remaining_iff (r := row) (firstEight.append last) (by decide)).mpr match_all

theorem neighbors :
    Handoff.test row window grid (cut 10 (by decide)) = false ∧
    Handoff.test row window grid (cut 12 (by decide)) = false := by decide +kernel

/-- Change a queried nonzero symbol, then separately erase the origin.
Only the queried edit changes the test result. -/
theorem marks :
    let t := cut 11 (by decide)
    let changed := {t with board := put grid t.board (-303,-189) 0}
    let off := {t with board := put grid t.board (0,0) 0}
    Handoff.test row window grid changed = false ∧
      Handoff.test row window grid off = true ∧
      read grid off.board (0,0) ≠ read grid t.board (0,0) := by decide +kernel

/-- A future prefix can end in a different frame. Only exact agreement at
the join is required, together with containment of the earlier writes. -/
theorem classified {f : Replay.Frame} {b : Snapshot}
    (earlier : Segment f (ant band) initial b 102367232)
    (fits : coversFrame window f)
    (same : decode f b = decode grid at102367232) :
    Classified band blank 102375435 208 1 true := by
  apply row.from_blank
  apply resume_from (r := row) earlier.from_blank.2 earlier.resume fits (by decide) cutoff
  rw [same]
  exact complete

end AtlasFrontier.Mega56Handoff
