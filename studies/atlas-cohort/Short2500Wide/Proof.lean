import Short2500Wide.Rolling
import Short2500Wide.Scan

/-! Classify a long period without storing its departure list. A finite set
of divisors need only hit each possible nonunit copy count. One mismatched
scaled displacement per divisor excludes every multiple of that divisor. -/
namespace AtlasFrontier.Short2500Wide
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle Short62 Short350.Intervals TurmiteInterop.Itinerary
set_option autoImplicit false

def covered (d : Cell) (p : Nat) (probes : List Nat) :=
  (List.range (copyLimit d+1)).all fun k =>
    decide (1 < k ∧ p % k = 0 ∧ d.1.natAbs % k = 0 ∧ d.2.natAbs % k = 0) == false ||
    probes.any fun q => decide (0 < q ∧ k % q = 0)

namespace Test
open TurmiteInterop

theorem least {w : TurmiteInterop.Word} {s : TurmiteInterop.State}
    {d : TurmiteInterop.Cell} {N p : Nat} {probes : List Nat}
    (valid : Valid w s) (hp : 0 < p) (hd : d ≠ (0,0))
    (tr : Translates w s N p d)
    (all : covered d p probes = true)
    (exclude : ∀ q ∈ probes, (q : Int)*((pos w s (N+p/q)).1-(pos w s N).1) ≠ d.1) :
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
  have divY : d.2.natAbs % k = 0 := by
    rw [disp];simp [scale,Int.natAbs_mul]
  have hit := List.all_eq_true.mp all k (List.mem_range.mpr (Nat.lt_succ_of_le bound))
  simp [show 1 < k by omega,div,divX,divY,List.any_eq_true] at hit
  obtain ⟨q,mem,posQ,divQ⟩ := hit
  obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero divQ
  have part : p/q=h.p*j := by
    rw [period,Nat.mul_left_comm,Nat.mul_div_cancel_left _ posQ]
  have step := iterate (pullback_translation tr hp h.tr) j N (by omega)
  apply exclude q mem
  rw [part,step,disp]
  have drop (x y : Int) : x+y-x=y := by omega
  simp only [TurmiteInterop.shift,scale,drop]
  rw [← Int.mul_assoc,Int.natCast_mul]

theorem classify {b : Zone} {T p m : Nat} {xs : List TurmiteLean.Cell}
    (ev : Translation.Events b.word b.drift p T)
    (hp : 0 < p) (hd : b.drift ≠ (0,0)) (walk : Path b.word T p xs)
    {probes : List Nat} (all : covered b.drift p probes = true)
    (test : ∀ q ∈ probes, (q : Int)*((orbit b.word (T+p/q)).cell.1-
      (orbit b.word T).cell.1) ≠ b.drift.1)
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
  have least := Test.least (valid_blank _) hp hd tr all (by
    intro q mem
    have coord (i : Nat) : pos (ant b) blank i = (orbit b.word i).cell := by
      exact (physical b.word TurmiteLean.Highways.blank _).trans
        (congrArg TurmiteLean.Highways.State.cell (link _))
    rw [coord,coord]
    exact test q mem)
  let h : Plan (ant b) blank := ⟨T,p,b.drift,valid_blank _,hp,hd,tr,least.2⟩
  have ok : checkMinimum h.keys m = true := by rw [eq] at count; exact count
  refine ⟨tr,least,⟨h,rfl,rfl,rfl,fun _ c => h.minimum_of_check c ok⟩,?_⟩
  obtain ⟨_,clear⟩ := h.clear_exists
  have f := (h.rotation_iff (fun _ _ _ => rfl) (h.minimum_of_check clear ok)).mpr rot
  have len := PowerTransfer.alphabet b.word
  exact ⟨h.all_multiples len clear f,h.aperiodic len clear f⟩

end Test

/-- One singleton visit witnesses the minimum. The kernel checks the
geometric tests on the rolling pieces and the count along the same path. -/
theorem certify {c : Claim} {B : Panel} {D : List Cell} {rs : List Rolling.Run}
    {k : Cell} {probes : List Nat}
    (hp : 0 < c.lag) (hd : c.drift ≠ (0,0))
    (primitive : AtlasCohort.primitive c.word.turns = true) (alt : checkAlt c = true)
    (bd : Boundary c.band c.lag c.pos c.obs)
    (scan : Short350.Pieces.Scan c k 0 c.lag 1 (Rolling.parts rs))
    (inv : Inventory c.word c.obs c.lag c.drift B D)
    (pose : Aligned c.band c.lag c.obs ∧ SameHead c.band c.lag c.obs)
    (coverage : chain c.lag 0 (Rolling.parts rs) = true)
    (ok : (Rolling.parts rs).all (Short350.Pieces.safe c B D) = true)
    (all : covered c.drift c.lag probes = true)
    (exclude : ∀ q ∈ probes, (q : Int)*((orbit c.word (c.obs+c.lag/q)).cell.1-
      (orbit c.word c.obs).cell.1) ≠ c.drift.1)
    (visits : c.visits = 1)
    (steps : chain c.lag 0 (Rolling.plan rs) = true)
    (rolling : Rolling.valid B c.drift Hulls.empty rs = true)
    (jumps : 1 + Rolling.jumps Hulls.empty (Rolling.plan rs) = c.boxes)
    (step : (compile c.drift D (Rolling.plan rs)).all (stepAt c.lag c.delay) = true) :
    Proved c ∧ Hull c.word c.obs c.lag (panelAt B (Rolling.plan rs) 0) := by
  obtain ⟨_,tight,xs,walk,count⟩ := scan
  have ev := events hp hd walk inv pose (Short350.Pieces.guarded hd walk tight coverage ok)
  obtain ⟨profile,runs,first⟩ := Rolling.collect ev hp hd inv tight steps rolling jumps
  have a := alt_sound alt
  have rot := (rotationTest_iff (ant c.band) c.visits).mpr ⟨c.alt,a.1,a.2.1,a.2.2.1⟩
  have minimum : checkMinimum (xs.reverse.map (driftKey c.drift)) c.visits = true := by
    rw [visits,List.map_reverse,checkMinimum_iff]
    refine ⟨fun _ h => List.count_pos_iff.mpr h,k,?_,?_⟩
    · exact List.count_pos_iff.mp (by rw [List.count_reverse,count]; decide)
    rw [List.count_reverse,count]
  exact ⟨⟨hp,hd,primitive,a,Test.classify ev hp hd walk all exclude minimum rot,
    bd,ev,final_interval profile step,runs⟩,first⟩

end AtlasFrontier.Short2500Wide
