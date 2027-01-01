import Sweep48.Local

namespace AtlasFrontier.SwitchGuard.Loss56
open Events TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

def r58724958 : Loss := ⟨true, false, (513,278), 3, 58724958, (513,278), (513,277)⟩
def r58725302 : Loss := ⟨true, false, (515,332), 3, 58725302, (515,332), (515,331)⟩
def r58725322 : Loss := ⟨true, false, (517,336), 3, 58725322, (517,336), (517,335)⟩
def r58725338 : Loss := ⟨true, false, (519,338), 3, 58725338, (519,338), (519,337)⟩
def r58725354 : Loss := ⟨true, false, (521,340), 3, 58725354, (521,340), (521,339)⟩
def r58725418 : Loss := ⟨true, false, (523,350), 3, 58725418, (523,350), (523,349)⟩
def r58725434 : Loss := ⟨true, false, (525,352), 3, 58725434, (525,352), (525,351)⟩
def r58725450 : Loss := ⟨true, false, (527,354), 3, 58725450, (527,354), (527,353)⟩
def r58725466 : Loss := ⟨true, false, (529,356), 3, 58725466, (529,356), (529,355)⟩
def r58725482 : Loss := ⟨true, false, (531,358), 3, 58725482, (531,358), (531,357)⟩
def r58725498 : Loss := ⟨true, false, (533,360), 3, 58725498, (533,360), (533,359)⟩
def r58726475 : Loss := ⟨true, true, (533,523), 3, 58726475, (533,523), (534,523)⟩
def r58727491 : Loss := ⟨true, true, (379,537), 3, 58727491, (379,537), (380,537)⟩
def r58727775 : Loss := ⟨true, true, (375,583), 3, 58727775, (375,583), (376,583)⟩
def r58729371 : Loss := ⟨true, true, (143,617), 3, 58729371, (143,617), (144,617)⟩
def r58729527 : Loss := ⟨true, true, (139,639), 3, 58729527, (139,639), (140,639)⟩
def r58732060 : Loss := ⟨false, true, (-306,639), 3, 58732060, (-306,639), (-306,640)⟩
def r58732216 : Loss := ⟨false, true, (-309,602), 1, 58732216, (-310,601), (-310,602)⟩
def r58732292 : Loss := ⟨false, true, (-324,601), 3, 58732292, (-324,601), (-324,602)⟩
def r58732856 : Loss := ⟨false, true, (-414,597), 3, 58732856, (-414,597), (-414,598)⟩
def r58733532 : Loss := ⟨false, true, (-508,549), 3, 58733532, (-508,549), (-508,550)⟩
def r58733612 : Loss := ⟨false, true, (-514,535), 3, 58733612, (-514,535), (-514,536)⟩
def r58733724 : Loss := ⟨false, true, (-520,521), 3, 58733724, (-520,521), (-520,522)⟩
def r58735212 : Loss := ⟨false, true, (-522,271), 3, 58735212, (-522,271), (-522,272)⟩
def r58737961 : Loss := ⟨false, false, (-522,-178), 3, 58737961, (-522,-178), (-523,-178)⟩
def r58738649 : Loss := ⟨false, false, (-504,-284), 3, 58738649, (-504,-284), (-505,-284)⟩
def r58739969 : Loss := ⟨false, false, (-494,-498), 3, 58739969, (-494,-498), (-495,-498)⟩
def r58745930 : Loss := ⟨true, false, (497,-498), 3, 58745930, (497,-498), (497,-499)⟩
def r58750034 : Loss := ⟨true, false, (499,188), 3, 58750034, (499,188), (499,187)⟩
def r58750050 : Loss := ⟨true, false, (501,190), 3, 58750050, (501,190), (501,189)⟩
def r58750066 : Loss := ⟨true, false, (503,192), 3, 58750066, (503,192), (503,191)⟩
def r58750130 : Loss := ⟨true, false, (505,202), 3, 58750130, (505,202), (505,201)⟩

def rows : List Loss :=
  [r58724958,r58725302,r58725322,r58725338,r58725354,
   r58725418,r58725434,r58725450,r58725466,r58725482,
   r58725498,r58726475,r58727491,r58727775,r58729371,
   r58729527,r58732060,r58732216,r58732292,r58732856,
   r58733532,r58733612,r58733724,r58735212,r58737961,
   r58738649,r58739969,r58745930,r58750034,r58750050,
   r58750066,r58750130]

/-- For the 31 departures use the same witness test as in Sweep48.
The remote landing is checked directly and is excluded from the test. -/
def lag (r : Loss) : Nat :=
  if ([58725302, 58725418, 58735212, 58750034] : List Nat).contains r.time then 14
  else if ([58725322, 58725338, 58725354, 58725434, 58725450, 58725466, 58725482, 58725498, 58750050, 58750066, 58750130] : List Nat).contains r.time then 6
  else 0

def pair (r : Loss) : Bool := r.time != 58732216 && PanelTest.paired lag r

end AtlasFrontier.SwitchGuard.Loss56
