import Short350.Intervals
import Short62.Diagnostics

/-! Piecewise verification of long translating blocks.
For each short piece, certify the exact hull, a conflict-free sweep, and
the number of visits to one proposed translation class. The lists of
actual positions are existential witnesses. Later checks see only the
summaries. -/
namespace AtlasFrontier.Short350.Pieces
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.Replay TurmiteInterop.Itinerary
open LastFailure Rectangle Short62 Intervals
set_option autoImplicit false


variable {c : Claim} {k : Cell} {l i j n m : Nat} {r : Profile} {A C : List Profile}

def Scan (c : Claim) (k : Cell) (i j n : Nat) (parts : List Profile) : Prop :=
  i ≤ j ∧ Tight c.word c.obs parts ∧ ∃ xs,
    Path c.word (c.obs+i) (j-i) xs ∧ (xs.map (driftKey c.drift)).count k = n

theorem merge (a : Scan c k l i m A) (b : Scan c k i j n C) :
    Scan c k l j (m+n) (A ++ C) := by
  obtain ⟨la,ta,xs,⟨nx,px⟩,cx⟩ := a
  obtain ⟨lb,tb,ys,⟨ny,py⟩,cy⟩ := b
  refine ⟨by omega,?_,xs ++ ys,⟨by rw [List.length_append];omega,?_⟩,?_⟩
  · intro z mem
    rcases List.mem_append.mp mem with h|h
    · exact ta _ h
    exact tb _ h
  · intro t ht
    by_cases left : t < xs.length
    · rw [List.getElem_append_left left,px]
    rw [List.getElem_append_right (by omega),py]
    rw [show c.obs+i+(t-xs.length) = c.obs+l+t by omega]
  rw [List.map_append,List.count_append,cx,cy]

def same (a b : Panel) := decide (a.west=b.west ∧ a.south=b.south ∧
  a.width=b.width ∧ a.height=b.height)

theorem one {f : Frame} {a : Snapshot} {xs : List Cell}
    (seg : f.Segment (ant c.band) initial a (c.obs+r.lo)) (positive : r.lo < r.stop)
    (steps : trace c.band f (r.stop-r.lo) a = some xs)
    (hull : same (box xs) r.box = true)
    (count : (xs.map (driftKey c.drift)).count k = n) :
    Scan c k r.lo r.stop n [r] := by
  have walk := trace_sound seg steps
  refine ⟨by omega,?_,xs,walk,count⟩
  intro z hz
  rw [List.mem_singleton.mp hz]
  have eq {a b : Panel} (s : same a b = true) : a=b := by
    cases a; cases b; simpa [same] using s
  rw [← eq hull]
  exact box_sound (by omega) walk

def safe (c : Claim) (B : Panel) (D : List Cell) (a : Profile) :=
  sub a.box B && decide (height D a.box c.drift = 0)

theorem guarded {B : Panel} {D xs : List Cell}
    (hd : c.drift ≠ (0,0)) (walk : Path c.word c.obs c.lag xs)
    (tight : Tight c.word c.obs A) (cover : chain c.lag 0 A = true)
    (ok : A.all (safe c B D) = true) :
    (xs.all fun x => decide (B.Inside x ∧ height D (single x) c.drift = 0)) = true := by
  rw [List.all_eq_true]
  intro z mem
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
  have := walk.1
  obtain ⟨v,m,hit⟩ := at_index cover (Nat.zero_le i) (by omega)
  unfold member at hit
  have insideV : v.box.Inside xs[i] := by
    rw [walk.2,show c.obs+i = c.obs+v.lo+(i-v.lo) by omega]
    exact (tight _ m).cover _ (by omega)
  obtain ⟨fit,none⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok v m)
  rw [decide_eq_true_eq] at none ⊢
  refine ⟨inside fit insideV,Nat.eq_zero_of_not_pos ?_⟩
  intro bad
  obtain ⟨x,hx,k,hk,backward⟩ := (height_spec hd D 0).mp bad
  have eq : back c.drift k x = xs[i] := by
    simp only [Panel.Inside,single] at backward
    apply Prod.ext <;> omega
  have bad := (height_spec (W:=v.box) hd D 0).mpr ⟨x,hx,k,hk,by rw [eq]; exact insideV⟩
  omega

/-- A drift coordinate excludes odd copy numbers. One mismatched
half-period displacement then excludes all even copy numbers. -/
def evenCopies (d : Cell) (p : Nat) :=
  decide (∀ k : Fin (copyLimit d + 1), 1 < k.val → p % k.val = 0 →
    d.1.natAbs % k.val = 0 → k.val % 2 = 0)

namespace Test
open TurmiteInterop

theorem least {w : TurmiteInterop.Word} {s : TurmiteInterop.State}
    {d : TurmiteInterop.Cell} {N p : Nat}
    (valid : Valid w s) (hp : 0 < p) (hd : d ≠ (0,0))
    (tr : Translates w s N p d)
    (even : evenCopies d p = true)
    (nohalf : 2*((pos w s (N+p/2)).1-(pos w s N).1) ≠ d.1) :
    LeastLag (PosPeriod w s) p := by
  obtain ⟨h⟩ := plan_exists valid ⟨N,p,d,hp,hd,tr⟩
  obtain ⟨k,hk,period,disp⟩ := h.multiples hp tr
  have bound : k ≤ copyLimit d := disp.symm ▸ copyLimit_bound h.moves hk
  suffices k = 1 by
    rw [this,Nat.mul_one] at period
    exact ⟨⟨hp,d,hd,N,tr⟩,fun r hr => period ▸ h.minimal r hr⟩
  apply Classical.byContradiction
  intro ne
  have div : p % k = 0 := by rw [period,Nat.mul_mod_left]
  have divX : d.1.natAbs % k = 0 := by
    rw [disp];simp [scale,Int.natAbs_mul]
  have parity : k % 2 = 0 :=
    of_decide_eq_true even ⟨k,by omega⟩ (by dsimp;omega) div divX
  let j := k / 2
  have twice : k = 2*j := by unfold j;omega
  have half : p / 2 = h.p*j := by
    rw [period,twice,Nat.mul_left_comm,Nat.mul_div_cancel_left _ (by decide)]
  have step := iterate (pullback_translation tr hp h.tr) j N (by omega)
  apply nohalf
  rw [half,step,disp]
  have drop (x y : Int) : x+y-x=y := by omega
  simp only [TurmiteInterop.shift,scale,drop]
  rw [← Int.mul_assoc,twice]
  simp


theorem classify {b : Zone} {T p m : Nat} {xs : List TurmiteLean.Cell}
    (ev : Translation.Events b.word b.drift p T)
    (hp : 0 < p) (hd : b.drift ≠ (0,0)) (walk : Path b.word T p xs)
    (even : evenCopies b.drift p = true)
    (test : 2*((orbit b.word (T+p/2)).cell.1-(orbit b.word T).cell.1) ≠ b.drift.1)
    (count : checkMinimum (xs.reverse.map (driftKey b.drift)) m = true)
    (rot : rotationTest (ant b) m = true) : Classified b blank T p m true := by
  have leg : b.Tail p (TurmiteLean.Highways.orbit b.word T) := by
    refine ⟨hp,hd,?_⟩
    intro k j _
    rw [run_orbit,run_orbit,Nat.add_comm (p*k),← Nat.add_assoc]
    exact repeat_observe ev _ (by omega) k
  have link (i : Nat) : runFrom b.word TurmiteLean.Highways.blank i =
      TurmiteLean.Highways.orbit b.word i := by
    have e := run_orbit b.word 0 i
    rw [Nat.zero_add] at e
    exact e
  rw [← link] at leg
  have tr : Translates (ant b) blank T p b.drift := AtlasFrontier.translation leg
  have eq : xs = (List.range p).map fun i => pos (ant b) blank (T+i) := by
    apply List.ext_getElem
    · simp [walk.1]
    intro i h _
    rw [List.getElem_map,List.getElem_range,walk.2]
    exact (congrArg TurmiteLean.Highways.State.cell (link _)).symm.trans
      (physical b.word TurmiteLean.Highways.blank _).symm
  have least := Test.least (valid_blank _) hp hd tr even (by
    have coord (i : Nat) : pos (ant b) blank i = (orbit b.word i).cell := by
      exact (physical b.word TurmiteLean.Highways.blank _).trans
        (congrArg TurmiteLean.Highways.State.cell (link _))
    rw [coord,coord]
    exact test)
  let h : Plan (ant b) blank := ⟨T,p,b.drift,valid_blank _,hp,hd,tr,least.2⟩
  have ok : checkMinimum h.keys m = true := by rw [eq] at count; exact count
  refine ⟨tr,least,⟨h,rfl,rfl,rfl,fun _ c => h.minimum_of_check c ok⟩,?_⟩
  obtain ⟨_,clear⟩ := h.clear_exists
  have f := (h.rotation_iff (fun _ _ _ => rfl) (h.minimum_of_check clear ok)).mpr rot
  have len := PowerTransfer.alphabet b.word
  exact ⟨h.all_multiples len clear f,h.aperiodic len clear f⟩

end Test

/-- In the minimum-one case, checking one class suffices. The half-period
test is used only for displacements satisfying `evenCopies`. -/
theorem certify {B start : Panel} {D : List Cell} {plan : List Profile}
    (hp : 0 < c.lag) (hd : c.drift ≠ (0,0))
    (primitive : AtlasCohort.primitive c.word.turns = true) (alt : checkAlt c = true)
    (bd : Boundary c.band c.lag c.pos c.obs)
    (scan : Scan c k 0 c.lag 1 A)
    (inv : Inventory c.word c.obs c.lag c.drift B D)
    (pose : Aligned c.band c.lag c.obs ∧ SameHead c.band c.lag c.obs)
    (coverage : chain c.lag 0 A = true)
    (ok : A.all (safe c B D) = true)
    (even : evenCopies c.drift c.lag = true)
    (nohalf : 2*((orbit c.word (c.obs+c.lag/2)).cell.1-(orbit c.word c.obs).cell.1) ≠ c.drift.1)
    (visits : c.visits = 1)
    (all : chain (c.lag+c.lag) 0 (twice A c.lag c.drift) = true)
    (steps : chain c.lag 0 plan = true)
    (fits : plan.all (check B c.lag (twice A c.lag c.drift)) = true)
    (n : 1 + (plan.map (charge (panelAt B plan))).sum = c.boxes)
    (initial : panelAt B plan 0 = start)
    (step : (compile c.drift D plan).all (stepAt c.lag c.delay) = true) :
    Proved c ∧ Hull c.word c.obs c.lag start := by
  obtain ⟨_,tight,xs,walk,count⟩ := scan
  have ev := events hp hd walk inv pose (guarded hd walk tight coverage ok)
  obtain ⟨profile,runs,first⟩ := collect ev hp hd inv tight all steps fits n initial
  have a := alt_sound alt
  have rot := (rotationTest_iff (ant c.band) c.visits).mpr ⟨c.alt,a.1,a.2.1,a.2.2.1⟩
  have minimum : checkMinimum (xs.reverse.map (driftKey c.drift)) c.visits = true := by
    rw [visits,List.map_reverse,checkMinimum_iff]
    refine ⟨fun _ h => List.count_pos_iff.mpr h,k,?_,?_⟩
    · exact List.count_pos_iff.mp (by rw [List.count_reverse,count]; decide)
    rw [List.count_reverse,count]
  exact ⟨⟨hp,hd,primitive,a,Test.classify ev hp hd walk even nohalf minimum rot,
    bd,ev,final_interval profile step,runs⟩,first⟩

def record {a b : Snapshot} {f : Frame} {start : Panel}
    (e : Proved c ∧ Hull c.word c.obs c.lag start) (h : Side)
    (prev : f.Segment (ant c.band) initial a (c.obs-1))
    (beginAt : f.Segment (ant c.band) initial b c.obs)
    (head : PowerTransfer.side h = b.heading) : Record := by
  have same {a b : Side} (eq : PowerTransfer.side a = PowerTransfer.side b) : a = b := by
    cases a <;> cases b <;> first | rfl | contradiction
  exact ⟨c,a.cell,h,start,e.1,(Comparison.state_at prev).1,
    same ((Comparison.state_at beginAt).2.1.trans head.symm),e.2⟩

end AtlasFrontier.Short350.Pieces
