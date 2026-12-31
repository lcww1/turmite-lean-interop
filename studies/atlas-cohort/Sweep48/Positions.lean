import TurmiteInterop.CornerInterval

/-! A proposed description for every instant between losses 17 and 18.
We keep track of positions. The rank of an extreme need not stay fixed. -/
namespace AtlasFrontier.SwitchGuard.Gap48
open TurmiteInterop
set_option autoImplicit false

def ne : List Cell := [(516,506),(122,622),(362,520),(358,566),(126,600)]
def sw : List Cell := [(-501,-157),(-473,-477),(-483,-263)]
def nw : List Cell :=
  [(-501,250),(-289,622),(-499,500),(-493,514),(-487,528),(-393,576),(-303,580)]
def se : List Cell :=
  [(476,-477),(516,377),(496,295),(478,209),(480,211),(482,213),
   (498,349),(500,353),(502,355),(504,357),(506,367),(508,369),(510,371),(512,373),(514,375)]

def west (t : Nat) :=
  if t < 51667423 then nw else (-290,581) :: nw

def low := (484,223) :: se

/-- The eastward excursions on row 294 end at column 495 before
the displacement at 52,330,140. -/
def tip (t : Nat) : Int :=
  if t < 52330093 then 488 else if t < 52330112 then 489 else
  if t < 52330113 then 490 else if t < 52330116 then 491 else
  if t < 52330117 then 492 else if t < 52330136 then 493 else
  if t < 52330137 then 494 else 495

def east (t : Nat) : List Cell :=
  if t = 50352142 then (483,223) :: se else
  if t < 52330092 then low else (tip t,294) :: low

def sites (t : Nat) : Bool → Bool → List Cell
  | true, true => ne
  | false, false => sw
  | false, true => west t
  | true, false => east t

end AtlasFrontier.SwitchGuard.Gap48
