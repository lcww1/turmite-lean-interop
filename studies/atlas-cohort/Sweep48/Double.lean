import Switch16.Column
import Sweep48.Edits52332729
import TurmiteInterop.DoubleLoss

/-! Two consecutive northwest pairs. Each landing is at the corner
of the two sites it replaces. The second reaches 42 cells north of
the site first entered during the long interval. -/
namespace AtlasFrontier.SwitchGuard.Gap48
open Extension (at52337057 at52337058 at52337059)
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def marks : Marks :=
  [((-501,250),3),((-289,622),3),((-288,623),1),((-290,581),2),
   ((-499,500),3),((-493,514),3),((-487,528),3),((-393,576),3),((-303,580),3)]

theorem panel : marks.verify false true thin at52337057 = true :=
  by decide +kernel

theorem approach : Segment thin word LastEast.at52332729 at52337057 4328 :=
  ((to52333753.append to52334777).append (to52335801.append to52336825)).append to52337057

theorem extra : Segment thin word LastEast.at52332729 at52337059 4330 :=
  approach.append (to52337058.append to52337059)

attribute [local irreducible] walk

def First := Joint word false true (-288,623) (-289,622) 52337057
def Second := Joint word false true (-290,581) (-289,623) 52337058

theorem doubles (p : walk word blank 52332729 = decode thin LastEast.at52332729) :
    First ∧ Second ∧
    rank (pos word blank) (-288,623) 52337057 = 1 ∧
    rank (pos word blank) (-289,622) 52337057 = 3 ∧
    rank (pos word blank) (-290,581) 52337058 = 2 ∧
    rank (pos word blank) (-289,623) 52337058 = 0 := by
  have a : walk word blank 52337057 = decode thin at52337057 := by
    rw [show 52337057 = 52332729+4328 by decide,← join,p,approach.destination]
  have b : walk word blank 52337058 = decode thin at52337058 := by
    rw [show 52337058 = 52337057+1 by decide,← join,a,to52337058.destination]
  have c : walk word blank 52337059 = decode thin at52337059 := by
    rw [show 52337059 = 52337058+1 by decide,← join,b,to52337059.destination]
  have h := Marks.history marks false true thin Landing.first_three a panel
  obtain ⟨x,xn⟩ := (h (-288,623) 1).mp (by decide +kernel)
  obtain ⟨y,yn⟩ := (h (-289,622) 3).mp (by decide +kernel)
  have first : First := by
    refine ⟨x,y,x.loss_iff.mpr ?_,y.loss_iff.mpr ?_⟩ <;>
      rw [pos,b] <;> decide +kernel
  have on : pos word blank 52337058 = (-289,623) := by rw [pos,b]; rfl
  have u : Extreme false true (Reached word 52337058) (-290,581) :=
    (Joint.update first (by decide) _).mpr
      (.inr ⟨((h _ 2).mp (by decide +kernel)).1,by decide,by decide⟩)
  have v : Extreme false true (Reached word 52337058) (-289,623) :=
    (Joint.update first (by decide) _).mpr (.inl on.symm)
  refine ⟨first,⟨u,v,u.loss_iff.mpr ?_,v.loss_iff.mpr ?_⟩,xn,yn,?_,?_⟩
  · rw [pos,c]; decide +kernel
  · rw [pos,c]; decide +kernel
  · rw [(Landing.first_three.local_count u.exposed).1,ink,b]; decide +kernel
  · rw [(Landing.first_three.local_count v.exposed).1,ink,b]; decide +kernel

end AtlasFrontier.SwitchGuard.Gap48
