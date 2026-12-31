import Bridge172.Blocks

/-! Classify the seeded path and connect it to the blank path given one checkpoint equality. -/
namespace AtlasFrontier.Bridge172
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band clock)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem queries : (window.targets band).length = 1375 := by decide +kernel

theorem cutoff : window.finished band = true := by decide +kernel

theorem match_all : Handoff.test row window grid (cut 152 (by decide)) = true := by decide +kernel

theorem neighbors :
    Handoff.test row window grid (cut 151 (by decide)) = false ∧
    Handoff.test row window grid (cut 153 (by decide)) = false := by decide +kernel

theorem valid_seed : Valid (ant band) (decode grid at100384768) := by
  intro z
  change read grid at100384768.board z < 2^grid.bits
  unfold SparseReplay.read
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

/-- Unconditional classification of the specific finite seed. The local
clock at this starting state is zero. -/
theorem seeded : Classified band (decode grid at100384768) 8344 172 1 true :=
  Handoff.classify_seed (r := row) (suffix 152 (by decide)) valid_seed (by decide) cutoff match_all

/-- Missing obligation. This is equality on the whole infinite tape, the
heading and the position. It does not assume any earlier bounding box. -/
abbrev Prior := walk (ant band) blank 100384768 = decode grid at100384768

attribute [local irreducible] walk
variable (pre : Prior)
include pre

theorem atCut (i : Nat) (hi : i ≤ 1024) :
    walk (ant band) blank (100392960+i) = decode grid (cut i hi) := by
  rw [show 100392960+i = 100384768+(8192+i) by omega]
  exact Handoff.reach pre (suffix i hi)

theorem entered : row.Hit :=
  Handoff.hit_of_endpoint (r := row) (atCut pre 152 (by decide)) (by decide) cutoff match_all

theorem classified : Classified band blank 100393112 172 1 true :=
  row.from_blank (entered pre)

end AtlasFrontier.Bridge172
