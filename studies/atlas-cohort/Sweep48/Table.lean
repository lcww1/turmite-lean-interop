import Sweep27.Check

namespace AtlasFrontier.SwitchGuard.Loss48
open Events TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

def r50332095 : Loss := ⟨true, true, (125,599), 3, 50332095, (125,599), (126,599)⟩
def r50332251 : Loss := ⟨true, true, (121,621), 3, 50332251, (121,621), (122,621)⟩
def r50334568 : Loss := ⟨false, true, (-288,621), 3, 50334568, (-288,621), (-288,622)⟩
def r50334832 : Loss := ⟨false, true, (-302,579), 3, 50334832, (-302,579), (-302,580)⟩
def r50335396 : Loss := ⟨false, true, (-392,575), 3, 50335396, (-392,575), (-392,576)⟩
def r50336072 : Loss := ⟨false, true, (-486,527), 3, 50336072, (-486,527), (-486,528)⟩
def r50336152 : Loss := ⟨false, true, (-492,513), 3, 50336152, (-492,513), (-492,514)⟩
def r50336264 : Loss := ⟨false, true, (-498,499), 3, 50336264, (-498,499), (-498,500)⟩
def r50337752 : Loss := ⟨false, true, (-500,249), 3, 50337752, (-500,249), (-500,250)⟩
def r50340237 : Loss := ⟨false, false, (-500,-156), 3, 50340237, (-500,-156), (-501,-156)⟩
def r50340925 : Loss := ⟨false, false, (-482,-262), 3, 50340925, (-482,-262), (-483,-262)⟩
def r50342245 : Loss := ⟨false, false, (-472,-476), 3, 50342245, (-472,-476), (-473,-476)⟩
def r50347942 : Loss := ⟨true, false, (475,-476), 3, 50347942, (475,-476), (475,-477)⟩
def r50352046 : Loss := ⟨true, false, (477,210), 3, 50352046, (477,210), (477,209)⟩
def r50352062 : Loss := ⟨true, false, (479,212), 3, 50352062, (479,212), (479,211)⟩
def r50352078 : Loss := ⟨true, false, (481,214), 3, 50352078, (481,214), (481,213)⟩
def r50352142 : Loss := ⟨true, false, (483,224), 3, 50352142, (483,224), (483,223)⟩
def r52330140 : Loss := ⟨true, false, (496,295), 3, 52330140, (496,295), (496,294)⟩
def r52330452 : Loss := ⟨true, false, (498,349), 3, 52330452, (498,349), (498,348)⟩
def r52330488 : Loss := ⟨true, false, (500,353), 3, 52330488, (500,353), (500,352)⟩
def r52330504 : Loss := ⟨true, false, (502,355), 3, 52330504, (502,355), (502,354)⟩
def r52330520 : Loss := ⟨true, false, (504,357), 3, 52330520, (504,357), (504,356)⟩
def r52330584 : Loss := ⟨true, false, (506,367), 3, 52330584, (506,367), (506,366)⟩
def r52330600 : Loss := ⟨true, false, (508,369), 3, 52330600, (508,369), (508,368)⟩
def r52330616 : Loss := ⟨true, false, (510,371), 3, 52330616, (510,371), (510,370)⟩
def r52330632 : Loss := ⟨true, false, (512,373), 3, 52330632, (512,373), (512,372)⟩
def r52330648 : Loss := ⟨true, false, (514,375), 3, 52330648, (514,375), (514,374)⟩
def r52330664 : Loss := ⟨true, false, (516,377), 3, 52330664, (516,377), (516,376)⟩
def r52331445 : Loss := ⟨true, true, (516,506), 3, 52331445, (516,506), (517,506)⟩
def r52332429 : Loss := ⟨true, true, (362,520), 3, 52332429, (362,520), (363,520)⟩
def r52332729 : Loss := ⟨true, true, (358,566), 3, 52332729, (358,566), (359,566)⟩

def rows : List Loss := [
  r50332095,
  r50332251,
  r50334568,
  r50334832,
  r50335396,
  r50336072,
  r50336152,
  r50336264,
  r50337752,
  r50340237,
  r50340925,
  r50342245,
  r50347942,
  r50352046,
  r50352062,
  r50352078,
  r50352142,
  r52330140,
  r52330452,
  r52330488,
  r52330504,
  r52330520,
  r52330584,
  r52330600,
  r52330616,
  r52330632,
  r52330648,
  r52330664,
  r52331445,
  r52332429,
  r52332729]

/-- The proposed alternatives are no blocker, or a visit at lag 6 or 14.
The proofs check the positions and the entire ray independently. -/
def lag (r : Loss) : Nat :=
  if ([50337752, 50352046, 52330488] : List Nat).contains r.time then 14
  else if ([50352062, 50352078, 50352142, 52330452, 52330504, 52330520, 52330584, 52330600, 52330616, 52330632, 52330648, 52330664] :
    List Nat).contains r.time then 6 else 0

def pair (r : Loss) : Bool := lag r == 0

end AtlasFrontier.SwitchGuard.Loss48
