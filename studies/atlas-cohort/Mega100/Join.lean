import Mega100.Shared
import Mega56Handoff
import Mega4
import Repack

/-! Physical equality across the final frame change. The two sparse tries have
different dimensions, origins and keys. Include the padded part of the larger
one in the comparison before discharging the old handoff. -/

namespace AtlasFrontier.Mega100.Join
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

abbrev expanded := LLRRRRLRRLRLRLRR.grid
abbrev candidate := LLRRRRLRRLRLRLRR.at102367232
abbrev target := Mega56Handoff.at102367232
abbrev terminal := Mega56Handoff.grid

theorem rows0 : Repack.equalRows expanded candidate terminal target 0 16 = true := by decide +kernel
theorem rows1 : Repack.equalRows expanded candidate terminal target 16 16 = true := by decide +kernel
theorem rows2 : Repack.equalRows expanded candidate terminal target 32 16 = true := by decide +kernel
theorem rows3 : Repack.equalRows expanded candidate terminal target 48 16 = true := by decide +kernel
theorem rows4 : Repack.equalRows expanded candidate terminal target 64 16 = true := by decide +kernel
theorem rows5 : Repack.equalRows expanded candidate terminal target 80 16 = true := by decide +kernel
theorem rows6 : Repack.equalRows expanded candidate terminal target 96 16 = true := by decide +kernel
theorem rows7 : Repack.equalRows expanded candidate terminal target 112 16 = true := by decide +kernel
theorem rows8 : Repack.equalRows expanded candidate terminal target 128 16 = true := by decide +kernel
theorem rows9 : Repack.equalRows expanded candidate terminal target 144 16 = true := by decide +kernel
theorem rows10 : Repack.equalRows expanded candidate terminal target 160 16 = true := by decide +kernel
theorem rows11 : Repack.equalRows expanded candidate terminal target 176 16 = true := by decide +kernel
theorem rows12 : Repack.equalRows expanded candidate terminal target 192 16 = true := by decide +kernel
theorem rows13 : Repack.equalRows expanded candidate terminal target 208 16 = true := by decide +kernel
theorem rows14 : Repack.equalRows expanded candidate terminal target 224 16 = true := by decide +kernel
theorem rows15 : Repack.equalRows expanded candidate terminal target 240 16 = true := by decide +kernel
theorem rows16 : Repack.equalRows expanded candidate terminal target 256 16 = true := by decide +kernel
theorem rows17 : Repack.equalRows expanded candidate terminal target 272 16 = true := by decide +kernel
theorem rows18 : Repack.equalRows expanded candidate terminal target 288 16 = true := by decide +kernel
theorem rows19 : Repack.equalRows expanded candidate terminal target 304 16 = true := by decide +kernel
theorem rows20 : Repack.equalRows expanded candidate terminal target 320 16 = true := by decide +kernel
theorem rows21 : Repack.equalRows expanded candidate terminal target 336 16 = true := by decide +kernel
theorem rows22 : Repack.equalRows expanded candidate terminal target 352 16 = true := by decide +kernel
theorem rows23 : Repack.equalRows expanded candidate terminal target 368 16 = true := by decide +kernel
theorem rows24 : Repack.equalRows expanded candidate terminal target 384 16 = true := by decide +kernel
theorem rows25 : Repack.equalRows expanded candidate terminal target 400 16 = true := by decide +kernel
theorem rows26 : Repack.equalRows expanded candidate terminal target 416 16 = true := by decide +kernel
theorem rows27 : Repack.equalRows expanded candidate terminal target 432 16 = true := by decide +kernel
theorem rows28 : Repack.equalRows expanded candidate terminal target 448 16 = true := by decide +kernel
theorem rows29 : Repack.equalRows expanded candidate terminal target 464 16 = true := by decide +kernel
theorem rows30 : Repack.equalRows expanded candidate terminal target 480 16 = true := by decide +kernel
theorem rows31 : Repack.equalRows expanded candidate terminal target 496 16 = true := by decide +kernel
theorem rows32 : Repack.equalRows expanded candidate terminal target 512 16 = true := by decide +kernel
theorem rows33 : Repack.equalRows expanded candidate terminal target 528 16 = true := by decide +kernel
theorem rows34 : Repack.equalRows expanded candidate terminal target 544 16 = true := by decide +kernel
theorem rows35 : Repack.equalRows expanded candidate terminal target 560 16 = true := by decide +kernel

section
attribute [local irreducible] Repack.equalRows

theorem rows : Repack.equalRows expanded candidate terminal target 0 expanded.height = true := by
  have h := (Repack.joinEq (Repack.joinEq (Repack.joinEq (Repack.joinEq (Repack.joinEq rows0 rows1)
    (Repack.joinEq rows2 rows3)) (Repack.joinEq (Repack.joinEq rows4 rows5) (Repack.joinEq rows6
    (Repack.joinEq rows7 rows8)))) (Repack.joinEq (Repack.joinEq (Repack.joinEq rows9 rows10) (Repack.joinEq
    rows11 rows12)) (Repack.joinEq (Repack.joinEq rows13 rows14) (Repack.joinEq rows15 (Repack.joinEq rows16
    rows17))))) (Repack.joinEq (Repack.joinEq (Repack.joinEq (Repack.joinEq rows18 rows19) (Repack.joinEq
    rows20 rows21)) (Repack.joinEq (Repack.joinEq rows22 rows23) (Repack.joinEq rows24 (Repack.joinEq rows25
    rows26)))) (Repack.joinEq (Repack.joinEq (Repack.joinEq rows27 rows28) (Repack.joinEq rows29 rows30))
    (Repack.joinEq (Repack.joinEq rows31 rows32) (Repack.joinEq rows33 (Repack.joinEq rows34 rows35))))))
  exact h
end

/-- Equality of the full states over the unbounded lattice, including the pose. -/
theorem terminal_eq : decode expanded candidate = decode terminal target :=
  Octa.Repack.decode_eq (Repack.check (by decide +kernel) rows)

theorem strip0 : Repack.countRows expanded candidate 0 16 = 676 := by decide +kernel
theorem strip1 : Repack.countRows expanded candidate 16 16 = 4194 := by decide +kernel
theorem strip2 : Repack.countRows expanded candidate 32 16 = 5590 := by decide +kernel
theorem strip3 : Repack.countRows expanded candidate 48 16 = 6809 := by decide +kernel
theorem strip4 : Repack.countRows expanded candidate 64 16 = 7267 := by decide +kernel
theorem strip5 : Repack.countRows expanded candidate 80 16 = 7495 := by decide +kernel
theorem strip6 : Repack.countRows expanded candidate 96 16 = 7806 := by decide +kernel
theorem strip7 : Repack.countRows expanded candidate 112 16 = 7805 := by decide +kernel
theorem strip8 : Repack.countRows expanded candidate 128 16 = 7802 := by decide +kernel
theorem strip9 : Repack.countRows expanded candidate 144 16 = 8065 := by decide +kernel
theorem strip10 : Repack.countRows expanded candidate 160 16 = 8154 := by decide +kernel
theorem strip11 : Repack.countRows expanded candidate 176 16 = 8234 := by decide +kernel
theorem strip12 : Repack.countRows expanded candidate 192 16 = 8250 := by decide +kernel
theorem strip13 : Repack.countRows expanded candidate 208 16 = 8479 := by decide +kernel
theorem strip14 : Repack.countRows expanded candidate 224 16 = 8592 := by decide +kernel
theorem strip15 : Repack.countRows expanded candidate 240 16 = 8620 := by decide +kernel
theorem strip16 : Repack.countRows expanded candidate 256 16 = 8563 := by decide +kernel
theorem strip17 : Repack.countRows expanded candidate 272 16 = 8567 := by decide +kernel
theorem strip18 : Repack.countRows expanded candidate 288 16 = 8425 := by decide +kernel
theorem strip19 : Repack.countRows expanded candidate 304 16 = 8308 := by decide +kernel
theorem strip20 : Repack.countRows expanded candidate 320 16 = 8217 := by decide +kernel
theorem strip21 : Repack.countRows expanded candidate 336 16 = 7895 := by decide +kernel
theorem strip22 : Repack.countRows expanded candidate 352 16 = 8046 := by decide +kernel
theorem strip23 : Repack.countRows expanded candidate 368 16 = 8172 := by decide +kernel
theorem strip24 : Repack.countRows expanded candidate 384 16 = 7944 := by decide +kernel
theorem strip25 : Repack.countRows expanded candidate 400 16 = 7699 := by decide +kernel
theorem strip26 : Repack.countRows expanded candidate 416 16 = 7486 := by decide +kernel
theorem strip27 : Repack.countRows expanded candidate 432 16 = 7558 := by decide +kernel
theorem strip28 : Repack.countRows expanded candidate 448 16 = 7670 := by decide +kernel
theorem strip29 : Repack.countRows expanded candidate 464 16 = 7291 := by decide +kernel
theorem strip30 : Repack.countRows expanded candidate 480 16 = 6717 := by decide +kernel
theorem strip31 : Repack.countRows expanded candidate 496 16 = 6168 := by decide +kernel
theorem strip32 : Repack.countRows expanded candidate 512 16 = 5800 := by decide +kernel
theorem strip33 : Repack.countRows expanded candidate 528 16 = 3287 := by decide +kernel
theorem strip34 : Repack.countRows expanded candidate 544 16 = 1342 := by decide +kernel
theorem strip35 : Repack.countRows expanded candidate 560 16 = 18 := by decide +kernel

section
attribute [local irreducible] Repack.countRows

theorem strips : Repack.countRows expanded candidate 0 expanded.height = 249011 := by
  have h := (Repack.joinCount (Repack.joinCount (Repack.joinCount (Repack.joinCount (Repack.joinCount strip0
    strip1) (Repack.joinCount strip2 strip3)) (Repack.joinCount (Repack.joinCount strip4 strip5)
    (Repack.joinCount strip6 (Repack.joinCount strip7 strip8)))) (Repack.joinCount (Repack.joinCount
    (Repack.joinCount strip9 strip10) (Repack.joinCount strip11 strip12)) (Repack.joinCount
    (Repack.joinCount strip13 strip14) (Repack.joinCount strip15 (Repack.joinCount strip16 strip17)))))
    (Repack.joinCount (Repack.joinCount (Repack.joinCount (Repack.joinCount strip18 strip19)
    (Repack.joinCount strip20 strip21)) (Repack.joinCount (Repack.joinCount strip22 strip23)
    (Repack.joinCount strip24 (Repack.joinCount strip25 strip26)))) (Repack.joinCount (Repack.joinCount
    (Repack.joinCount strip27 strip28) (Repack.joinCount strip29 strip30)) (Repack.joinCount
    (Repack.joinCount strip31 strip32) (Repack.joinCount strip33 (Repack.joinCount strip34 strip35))))))
  exact h
end

theorem size :
    ∃ cells : List Cell, cells.Nodup ∧ cells.length = 249011 ∧
      ∀ z, z ∈ cells ↔ (decode terminal target).symbols z ≠ 0 := by
  rw [← terminal_eq]
  refine ⟨SnapshotCells.enumerate expanded candidate, SnapshotCells.distinct _ _, ?_,
    SnapshotCells.mem _ _⟩
  rw [SnapshotCells.length]
  have h := strips
  unfold Repack.countRows at h
  rw [← List.range_eq_range'] at h
  exact h

theorem extremes :
    (decode terminal target).symbols (-317,3) = 1 ∧
    (decode terminal target).symbols (277,170) = 2 ∧
    (decode terminal target).symbols (-59,-275) = 1 ∧
    (decode terminal target).symbols (-66,281) = 1 := by decide +kernel

end AtlasFrontier.Mega100.Join
