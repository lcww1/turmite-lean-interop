import GainEight.Bounds
import GainTwentyFour.Variants
import GainOnly.Tape

/-! Three bits suffice for every occupied site. The bounding rectangle
has a partial final column of tiles. -/
namespace AtlasFrontier.GainTwentyFour
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def widen : Continue.Padding := ⟨-168,-176,22,21,2,2,2,2,3⟩
abbrev saved := decode grid at25165824

theorem transported : widen.check at25165824 wide = true := by decide +kernel

theorem common : decode (GainOnly.screen.frame 3) wide = saved :=
  Continue.Padding.decode_eq transported

theorem reduced : saved = decode tight compact := Octa.Repack.decode_eq repacked

theorem final_pose : saved.cell = (0,12) ∧ saved.heading = .north := by decide +kernel

theorem limits : GainFour.Limits saved tight :=
  ⟨⟨-57,by decide +kernel⟩,⟨-5,by decide +kernel⟩,
   ⟨33,by decide +kernel⟩,⟨-35,by decide +kernel⟩⟩

theorem witness : saved.symbols (35,-163) = 6 := by decide +kernel

/-- Exact classification of lossless endpoint frames, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ b, saved = decode f b) ↔
    (f.west ≤ -155 ∧ 168 < f.west + f.width ∧
     f.south ≤ -165 ∧ 154 < f.south + f.height) ∧ 3 ≤ f.bits := by
  have high : 2^2 ≤ saved.symbols (35,-163) := by rw [witness]; decide
  rw [GainEight.encodings (k := 2) reduced limits (by decide) high]
  simp only [Octa.Repack.contains,tight]
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot}
    (eq : saved = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    336 ≤ f.width ∧ 320 ≤ f.height ∧ 3 ≤ f.bits := by
  have bounds := (possible f).mp ⟨a,eq⟩
  omega

def origins : List Cell :=
  (List.range 13).map fun (i : Nat) => ((i:Int)-167,-165)

/-- List all origins for a minimum whole-tile rectangle using three-bit phases. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 13 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ b, saved = decode ⟨z.1,z.2,336,320,3⟩ b := by
  refine ⟨by decide +kernel,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible]
  simp only [origins,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨i,li,ex,ey⟩
    omega
  · intro h
    exact ⟨(x+167).toNat,by omega,by omega,by omega⟩

end AtlasFrontier.GainTwentyFour
