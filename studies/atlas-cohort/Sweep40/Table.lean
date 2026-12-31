import Sweep27.Check

namespace AtlasFrontier.SwitchGuard.Loss40
open Events TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

def r44048792 : Loss := ⟨false, true, (-290,567), 3, 44048792, (-290,567), (-290,568)⟩
def r44049356 : Loss := ⟨false, true, (-380,563), 3, 44049356, (-380,563), (-380,564)⟩
def r44050032 : Loss := ⟨false, true, (-474,515), 3, 44050032, (-474,515), (-474,516)⟩
def r44050112 : Loss := ⟨false, true, (-480,501), 3, 44050112, (-480,501), (-480,502)⟩
def r44050224 : Loss := ⟨false, true, (-486,487), 3, 44050224, (-486,487), (-486,488)⟩
def r44051712 : Loss := ⟨false, true, (-488,237), 3, 44051712, (-488,237), (-488,238)⟩
def r44054053 : Loss := ⟨false, false, (-488,-144), 3, 44054053, (-488,-144), (-489,-144)⟩
def r44054741 : Loss := ⟨false, false, (-470,-250), 3, 44054741, (-470,-250), (-471,-250)⟩
def r44056061 : Loss := ⟨false, false, (-460,-464), 3, 44056061, (-460,-464), (-461,-464)⟩
def r44061614 : Loss := ⟨true, false, (463,-464), 3, 44061614, (463,-464), (463,-465)⟩
def r44065718 : Loss := ⟨true, false, (465,222), 3, 44065718, (465,222), (465,221)⟩
def r44065734 : Loss := ⟨true, false, (467,224), 3, 44065734, (467,224), (467,223)⟩
def r44065750 : Loss := ⟨true, false, (469,226), 3, 44065750, (469,226), (469,225)⟩
def r44065814 : Loss := ⟨true, false, (471,236), 3, 44065814, (471,236), (471,235)⟩
def r44066422 : Loss := ⟨true, false, (481,310), 3, 44066422, (481,310), (481,309)⟩
def r44066766 : Loss := ⟨true, false, (483,364), 3, 44066766, (483,364), (483,363)⟩
def r44066786 : Loss := ⟨true, false, (485,368), 3, 44066786, (485,368), (485,367)⟩
def r44066802 : Loss := ⟨true, false, (487,370), 3, 44066802, (487,370), (487,369)⟩
def r44066818 : Loss := ⟨true, false, (489,372), 3, 44066818, (489,372), (489,371)⟩
def r44066882 : Loss := ⟨true, false, (491,382), 3, 44066882, (491,382), (491,381)⟩
def r44066898 : Loss := ⟨true, false, (493,384), 3, 44066898, (493,384), (493,383)⟩
def r44066914 : Loss := ⟨true, false, (495,386), 3, 44066914, (495,386), (495,385)⟩
def r44066930 : Loss := ⟨true, false, (497,388), 3, 44066930, (497,388), (497,387)⟩
def r44066946 : Loss := ⟨true, false, (499,390), 3, 44066946, (499,390), (499,389)⟩
def r44066962 : Loss := ⟨true, false, (501,392), 3, 44066962, (501,392), (501,391)⟩
def r44067555 : Loss := ⟨true, true, (501,491), 3, 44067555, (501,491), (502,491)⟩
def r44068571 : Loss := ⟨true, true, (347,505), 3, 44068571, (347,505), (348,505)⟩
def r44068855 : Loss := ⟨true, true, (343,551), 3, 44068855, (343,551), (344,551)⟩
def r44070451 : Loss := ⟨true, true, (111,585), 3, 44070451, (111,585), (112,585)⟩
def r44070607 : Loss := ⟨true, true, (107,607), 3, 44070607, (107,607), (108,607)⟩
def r44072756 : Loss := ⟨false, true, (-274,607), 3, 44072756, (-274,607), (-274,608)⟩

def rows : List Loss := [
  r44048792,
  r44049356,
  r44050032,
  r44050112,
  r44050224,
  r44051712,
  r44054053,
  r44054741,
  r44056061,
  r44061614,
  r44065718,
  r44065734,
  r44065750,
  r44065814,
  r44066422,
  r44066766,
  r44066786,
  r44066802,
  r44066818,
  r44066882,
  r44066898,
  r44066914,
  r44066930,
  r44066946,
  r44066962,
  r44067555,
  r44068571,
  r44068855,
  r44070451,
  r44070607,
  r44072756]

/-- The proposed alternatives are no blocker, or a visit at lag 6 or 14.
The proofs check the positions and the entire ray independently. -/
def lag (r : Loss) : Nat :=
  if ([44051712, 44065718, 44066766, 44066882] : List Nat).contains r.time then 14
  else if ([44065734, 44065750, 44065814, 44066786, 44066802, 44066818, 44066898, 44066914, 44066930, 44066946, 44066962] :
    List Nat).contains r.time then 6 else 0

def pair (r : Loss) : Bool := lag r == 0

end AtlasFrontier.SwitchGuard.Loss40
