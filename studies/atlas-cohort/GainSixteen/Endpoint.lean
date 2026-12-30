import GainEight.Bounds
import GainSixteen.Variants
import GainOnly.Tape

/-! Three bits suffice for every occupied site. The bounding rectangle
has a partial row and column of tiles. -/
namespace AtlasFrontier.GainSixteen
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def widen : Continue.Padding := ⟨-152,-160,20,19,3,3,3,3,3⟩
abbrev saved := decode grid at16777216

theorem transported : widen.check at16777216 wide = true := by decide +kernel

theorem common : decode (GainOnly.screen.frame 3) wide = saved :=
  Continue.Padding.decode_eq transported

theorem reduced : saved = decode tight compact := Octa.Repack.decode_eq repacked

theorem final_pose : saved.cell = (42,70) ∧ saved.heading = .south := by decide +kernel

theorem limits : GainFour.Limits saved tight :=
  ⟨⟨-53,by decide +kernel⟩,⟨2,by decide +kernel⟩,
   ⟨37,by decide +kernel⟩,⟨43,by decide +kernel⟩⟩

theorem witness : saved.symbols (38,-148) = 5 := by decide +kernel

/-- Exact classification of lossless endpoint frames, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ b, saved = decode f b) ↔
    (f.west ≤ -141 ∧ 157 < f.west + f.width ∧
     f.south ≤ -149 ∧ 140 < f.south + f.height) ∧ 3 ≤ f.bits := by
  have high : 2^2 ≤ saved.symbols (38,-148) := by rw [witness]; decide
  rw [GainEight.encodings (k := 2) reduced limits (by decide) high]
  simp only [Octa.Repack.contains,tight]
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot}
    (eq : saved = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    304 ≤ f.width ∧ 304 ≤ f.height ∧ 3 ≤ f.bits := by
  have bounds := (possible f).mp ⟨a,eq⟩
  omega

def origins : List Cell :=
  (List.range 6).flatMap fun (i : Nat) => (List.range 15).map fun (j : Nat) => ((i:Int)-146,(j:Int)-163)

/-- List all origins for a minimum whole-tile rectangle using three-bit phases. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 90 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ b, saved = decode ⟨z.1,z.2,304,304,3⟩ b := by
  refine ⟨by decide +kernel,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible]
  simp only [origins,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨i,li,j,lj,ex,ey⟩
    omega
  · intro h
    exact ⟨(x+146).toNat,by omega,(y+163).toNat,by omega,by omega,by omega⟩

end AtlasFrontier.GainSixteen
