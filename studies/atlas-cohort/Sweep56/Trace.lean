import Sweep56.Block58736640

/-! A table of readings and poses spanning the northwest losses.
The replay and the comparison of translated intervals are separate. -/
namespace AtlasFrontier.SwitchGuard.Row56
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

abbrev Sample := Cell × Side × Nat
def sample (s : State) : Sample := (s.cell, s.heading, s.read)

def samples : List Sample :=
  [((-308,600),.south,7),((-309,600),.west,7),((-309,601),.north,5),((-310,601),.west,3),
   ((-310,602),.north,0),((-311,602),.west,0),((-311,601),.south,3),((-312,601),.west,3),
   ((-312,602),.north,0),((-313,602),.west,0),((-313,601),.south,1),((-312,601),.east,4),
   ((-312,602),.north,1),((-313,602),.west,1),((-313,601),.south,2),((-312,601),.east,5),
   ((-312,602),.north,2),((-313,602),.west,2),((-313,601),.south,3),((-314,601),.west,1),
   ((-314,600),.south,4),((-313,600),.east,4),((-313,601),.north,4),((-314,601),.west,2),
   ((-314,600),.south,5),((-313,600),.east,5),((-313,601),.north,5),((-314,601),.west,3),
   ((-314,602),.north,0),((-315,602),.west,0),((-315,601),.south,3),((-316,601),.west,3),
   ((-316,602),.north,0),((-317,602),.west,0),((-317,601),.south,1),((-316,601),.east,4),
   ((-316,602),.north,1),((-317,602),.west,1),((-317,601),.south,2),((-316,601),.east,5),
   ((-316,602),.north,2),((-317,602),.west,2),((-317,601),.south,3),((-318,601),.west,1),
   ((-318,600),.south,4),((-317,600),.east,4),((-317,601),.north,4),((-318,601),.west,2),
   ((-318,600),.south,5),((-317,600),.east,5),((-317,601),.north,5),((-318,601),.west,3),
   ((-318,602),.north,0),((-319,602),.west,0),((-319,601),.south,3),((-320,601),.west,3),
   ((-320,602),.north,0),((-321,602),.west,0),((-321,601),.south,1),((-320,601),.east,4),
   ((-320,602),.north,1),((-321,602),.west,1),((-321,601),.south,2),((-320,601),.east,5),
   ((-320,602),.north,2),((-321,602),.west,2),((-321,601),.south,3),((-322,601),.west,1),
   ((-322,600),.south,4),((-321,600),.east,4),((-321,601),.north,4),((-322,601),.west,2),
   ((-322,600),.south,5),((-321,600),.east,5),((-321,601),.north,5),((-322,601),.west,3),
   ((-322,602),.north,0),((-323,602),.west,0),((-323,601),.south,3),((-324,601),.west,3),
   ((-324,602),.north,0),((-325,602),.west,0),((-325,601),.south,0),((-324,601),.east,4),
   ((-324,602),.north,1),((-325,602),.west,1),((-325,601),.south,1),((-324,601),.east,5),
   ((-324,602),.north,2),((-325,602),.west,2),((-325,601),.south,2),((-324,601),.east,6)]

def atIndex (i : Nat) := samples[i]?.getD ((0,0),.north,0)
def agrees (s : State) : Bool :=
  (List.range 92).all fun i => decide (sample (walk word s i) = atIndex i)

private def test (a : Snapshot) : Bool :=
  match MovingReplay.run thin word 692 a with
  | none => false
  | some b => agrees (decode thin b)

theorem checked : test LastSouth.at58731520 = true := by decide +kernel

attribute [local irreducible] walk

def Exact := ∀ i : Nat, i < 92 → sample (walk word blank (58732212+i)) = atIndex i

theorem read (start : walk word blank 58731520 = decode thin LastSouth.at58731520) :
    Exact := by
  have ok := checked
  unfold test at ok
  cases done : MovingReplay.run thin word 692 LastSouth.at58731520 with
  | none => simp [done] at ok
  | some b =>
    simp only [done] at ok
    rw [MovingReplay.run_eq] at done
    have atStart : walk word blank 58732212 = decode thin b := by
      rw [show 58732212 = 58731520+692 by decide,← join,start,(run_sound done).destination]
    intro i hi
    rw [← join,atStart]
    exact of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

end AtlasFrontier.SwitchGuard.Row56
