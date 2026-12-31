import GainFortyEight.Shared
import GainForty.Placements

/-! The endpoint is exactly 368 cells wide. A tight enclosure follows
from three empty strips, without exhibiting another encoding of the tape. -/
namespace AtlasFrontier.GainFortyEight
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR
open GainThirtyTwo.Projection (Single alignment)
open GainForty (candidate Plan)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

abbrev saved := decode grid at50331648
def tight : Replay.Frame := ⟨-178,-187,368,363,3⟩

def empty (s : State) (w b : Int) (width height : Nat) : Bool :=
  (List.range width).all fun i => (List.range height).all fun j =>
    decide (s.symbols (w+i,b+j) = 0)

theorem empty.off {s : State} {w b : Int} {u v : Nat} {z : Cell}
    (ok : empty s w b u v = true) (nz : s.symbols z ≠ 0) :
    ¬ (w ≤ z.1 ∧ z.1 < w+u ∧ b ≤ z.2 ∧ z.2 < b+v) := by
  intro h
  have row := List.all_eq_true.mp ok (z.1-w).toNat (List.mem_range.mpr (by omega))
  have zero := of_decide_eq_true (List.all_eq_true.mp row (z.2-b).toNat
    (List.mem_range.mpr (by omega)))
  rw [show (w+(z.1-w).toNat,b+(z.2-b).toNat) = z from Prod.ext (by omega) (by omega)] at zero
  exact nz zero

private theorem left : empty saved (-184) (-192) 6 368 = true := by decide +kernel
private theorem right : empty saved 190 (-192) 10 368 = true := by decide +kernel
private theorem bottom : empty saved (-178) (-192) 368 5 = true := by decide +kernel

theorem reduced : ∃ b, saved = decode tight b := by
  have old := Balance.fits_decode grid at50331648
  refine (Balance.encodable_iff tight saved).mpr ⟨?_,old.2⟩
  intro z nz
  have region : -184 ≤ z.1 ∧ z.1 < 200 ∧ -192 ≤ z.2 ∧ z.2 < 176 := old.1 z nz
  have a := empty.off left nz
  have b := empty.off right nz
  have c := empty.off bottom nz
  simp only [Replay.Frame.Inside,tight]
  omega

theorem limits : GainFour.Limits saved tight :=
  ⟨⟨38,by decide +kernel⟩,⟨32,by decide +kernel⟩,
   ⟨37,by decide +kernel⟩,⟨30,by decide +kernel⟩⟩

theorem possible (f : Replay.Frame) :
    (∃ b, saved = decode f b) ↔
    (f.west ≤ -178 ∧ 189 < f.west+f.width ∧ f.south ≤ -187 ∧ 175 < f.south+f.height) ∧
      3 ≤ f.bits := by
  obtain ⟨b,h⟩ := reduced
  have high : 2^2 ≤ saved.symbols (31,-185) := by decide +kernel
  rw [GainEight.encodings (k := 2) h limits (by decide) high]
  simp only [Octa.Repack.contains,tight]
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot}
    (eq : saved = decode f a) (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    368 ≤ f.width ∧ 368 ≤ f.height ∧ 3 ≤ f.bits := by
  have bounds := (possible f).mp ⟨a,eq⟩
  omega

def origins : List Cell :=
  (List.range 6).map (fun j : Nat => (-178,(j:Int)-192))

def placements : List Cell := [(-178,-188),(-178,-187)]

theorem optimal_origins :
    origins.Nodup ∧ origins.length = 6 ∧
    ∀ o, o ∈ origins ↔ ∃ b, saved = decode (candidate o) b := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible]
  simp only [origins,List.mem_map,List.mem_range,Prod.mk.injEq,candidate]
  constructor
  · rintro ⟨j,h,_,_⟩
    omega
  · intro h
    exact ⟨(y+192).toNat,by omega,by omega,by omega⟩

theorem compatible : placements.Nodup ∧ placements.length = 2 ∧
    ∀ o, o ∈ placements ↔ (∃ b, saved = decode (candidate o) b) ∧ Single (candidate o) := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible,alignment]
  simp only [placements,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
    candidate,Replay.Frame.Inside]
  omega

/-- Both can grow by one tile on each side to meet the forecast
rectangle and single-lookup requirement. The forecast is conditional. -/
theorem extendible (o : Cell) : o ∈ placements ↔
    (∃ b, saved = decode (candidate o) b) ∧ ∃ p, p.source = candidate o ∧ Plan p := by
  rw [compatible.2.2]
  apply and_congr_right
  rintro ⟨b,eq⟩
  have bounds := (possible _).mp ⟨b,eq⟩
  simp only [candidate] at bounds
  constructor
  · intro yes
    refine ⟨⟨o.1,o.2,23,23,1,1,1,1,3⟩,rfl,?_⟩
    have h := (compatible.2.2 o).mpr ⟨⟨b,eq⟩,yes⟩
    simp only [placements,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;>
      simp only [Plan,alignment,Continue.Padding.target,Continue.Padding.width,
        Continue.Padding.height,Replay.Frame.Inside] <;> decide
  · rintro ⟨p,same,ok⟩
    simp only [candidate,Continue.Padding.source,Replay.Frame.mk.injEq] at same
    simp only [Plan,alignment,candidate,Continue.Padding.target,Continue.Padding.width,
      Continue.Padding.height,Replay.Frame.Inside] at ok ⊢
    omega

end AtlasFrontier.GainFortyEight
