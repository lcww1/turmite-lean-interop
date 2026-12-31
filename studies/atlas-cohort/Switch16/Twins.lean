import Switch16.Checkpoint
import Switch16.Sixteenth

/-! Local observations in the two passages. Index 9 is the top-right
cell of the square, times 16,329,024 and 62,357,126 respectively.
The second passage requires the still missing middle. -/
namespace AtlasFrontier.SwitchGuard.Twins
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open Sixteenth Approach
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

abbrev Reading := Cell × Side × Nat
def view (s : State) : Reading := (s.cell,s.heading,s.read)
def actual (t : Nat) := view (walk word blank t)
def record (s : State) (count : Nat) :=
  (List.range count).map fun i => view (walk word s i)
def fetch (xs : List Reading) (i : Nat) : Reading := xs[i]?.getD ((0,0),.north,0)

private theorem recorded (s : State) {i n : Nat} (hi : i < n) :
    fetch (record s n) i = view (walk word s i) := by
  simp [fetch,record,hi]

private theorem replay {f : Replay.Frame} {a : Snapshot} {m n : Nat} {data : List Reading}
    (ok : (MovingReplay.run f word m a).map
      (fun b => record (decode f b) n) = some data) {i : Nat} (hi : i < n) :
    view (walk word (decode f a) (m+i)) = fetch data i := by
  cases h : MovingReplay.run f word m a with
  | none => simp [h] at ok
  | some b =>
    simp only [h,Option.map_some,Option.some.injEq] at ok
    rw [MovingReplay.run_eq] at h
    rw [← join,(run_sound h).destination,← ok,recorded _ hi]

private theorem agree {R : Cell → Prop} {s t : State} (h : Agree R s t)
    (inR : R s.cell) : view t = view s := by
  have rd := (h.field _ inR).trans (congrArg t.symbols h.cell)
  exact Prod.ext h.cell.symm (Prod.ext h.heading.symm rd.symm)

def early : List Reading :=
  [((374,347),.east,7),((374,346),.south,8),((375,346),.east,6),
   ((375,345),.south,7),((374,345),.west,10),((374,344),.south,8),
   ((375,344),.east,7),((375,343),.south,4),((376,343),.east,7),
   ((376,342),.south,3),((375,342),.west,1),((375,341),.south,0),
   ((376,341),.east,0),((376,342),.north,4),((375,342),.west,2),
   ((375,341),.south,1),((376,341),.east,1),((376,342),.north,5),
   ((375,342),.west,3),((375,343),.north,5),((374,343),.west,4),
   ((374,342),.south,2),((375,342),.east,4),((375,343),.north,6),
   ((376,343),.east,8),((376,344),.north,4),((375,344),.west,8),
   ((375,343),.south,7),((374,343),.west,5),((374,342),.south,3)]

def pre : List Reading :=
  [((541,306),.east,10),((541,307),.north,7),((542,307),.east,7)]

def post : List Reading :=
  [((542,306),.south,7),((541,306),.west,11),((541,305),.south,9),
   ((542,305),.east,7),((542,304),.south,4),((543,304),.east,7),
   ((543,303),.south,3),((542,303),.west,1),((542,302),.south,0),
   ((543,302),.east,0),((543,303),.north,4),((542,303),.west,2),
   ((542,302),.south,1),((543,302),.east,1),((543,303),.north,5),
   ((542,303),.west,3),((542,304),.north,5),((541,304),.west,5),
   ((541,303),.south,1),((542,303),.east,4),((542,304),.north,6),
   ((543,304),.east,8),((543,305),.north,4),((542,305),.west,8),
   ((542,304),.south,7),((541,304),.west,6),((541,305),.north,10)]

theorem earlier : Segment thin word at15728640 at16328704 600064 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append block15745024 block15761408) (Segment.append block15777792 (Segment.append block15794176 block15810560))) (Segment.append (Segment.append block15826944 (Segment.append block15843328 block15859712)) (Segment.append block15876096 (Segment.append block15892480 block15908864)))) (Segment.append (Segment.append (Segment.append block15925248 (Segment.append block15941632 block15958016)) (Segment.append block15974400 (Segment.append block15990784 block16007168))) (Segment.append (Segment.append block16023552 (Segment.append block16039936 block16056320)) (Segment.append block16072704 (Segment.append block16089088 block16105472))))) (Segment.append (Segment.append (Segment.append (Segment.append block16121856 block16138240) (Segment.append block16154624 (Segment.append block16171008 block16187392))) (Segment.append (Segment.append block16203776 (Segment.append block16220160 block16236544)) (Segment.append block16252928 (Segment.append block16269312 block16285696)))) (Segment.append (Segment.append (Segment.append block16302080 (Segment.append block16318464 part16319488)) (Segment.append part16320512 (Segment.append part16321536 part16322560))) (Segment.append (Segment.append part16323584 (Segment.append part16324608 part16325632)) (Segment.append part16326656 (Segment.append part16327680 part16328704))))))

theorem later : Guarded avoid grid word at61587456 at62356480 769024 :=
  (Guarded.append (Guarded.append (Guarded.append (Guarded.append (Guarded.append (Guarded.append block61603840 block61620224) (Guarded.append block61636608 block61652992)) (Guarded.append (Guarded.append block61669376 block61685760) (Guarded.append block61702144 block61718528))) (Guarded.append (Guarded.append (Guarded.append block61734912 block61751296) (Guarded.append block61767680 block61784064)) (Guarded.append (Guarded.append block61800448 block61816832) (Guarded.append block61833216 block61849600)))) (Guarded.append (Guarded.append (Guarded.append (Guarded.append block61865984 block61882368) (Guarded.append block61898752 block61915136)) (Guarded.append (Guarded.append block61931520 block61947904) (Guarded.append block61964288 block61980672))) (Guarded.append (Guarded.append (Guarded.append block61997056 block62013440) (Guarded.append block62029824 block62046208)) (Guarded.append (Guarded.append block62062592 block62078976) (Guarded.append block62095360 block62111744))))) (Guarded.append (Guarded.append (Guarded.append (Guarded.append (Guarded.append block62128128 block62144512) (Guarded.append block62160896 block62177280)) (Guarded.append (Guarded.append block62193664 block62210048) (Guarded.append block62226432 block62242816))) (Guarded.append (Guarded.append (Guarded.append block62259200 block62275584) (Guarded.append block62291968 block62308352)) (Guarded.append (Guarded.append block62324736 block62341120) (Guarded.append part62342144 part62343168)))) (Guarded.append (Guarded.append (Guarded.append (Guarded.append part62344192 part62345216) (Guarded.append part62346240 part62347264)) (Guarded.append (Guarded.append part62348288 part62348544) (Guarded.append part62348800 part62349056))) (Guarded.append (Guarded.append (Guarded.append part62349312 part62350336) (Guarded.append part62351360 part62352384)) (Guarded.append (Guarded.append part62353408 part62354432) (Guarded.append part62355456 part62356480))))))

theorem sample (i : Nat) (hi : i < 30) :
    view (walk word (decode thin at16328704) (311+i)) = fetch early i :=
  replay (by decide +kernel) hi

private theorem before (i : Nat) (hi : i < 3) :
    view (walk word (decode grid at62356480) (637+i)) = fetch pre i :=
  replay (by decide +kernel) hi

private theorem after (i : Nat) (hi : i < 27) :
    view (walk word Landing.projected i) = fetch post i := by
  rw [show post = record Landing.projected 27 by decide +kernel,recorded _ hi]

attribute [local irreducible] walk

theorem first (e : walk word blank 15728640 = decode thin at15728640)
    (i : Nat) (hi : i < 30) : actual (16329015+i) = fetch early i := by
  unfold actual
  rw [show 16329015+i = 15728640+(600064+(311+i)) by omega,
    ← join,e,← join,earlier.destination,sample _ hi]

def late (i : Nat) := if i < 3 then fetch pre i else fetch post (i-3)

theorem second (h : Middle) (i : Nat) (hi : i < 30) :
    actual (62357117+i) = late i := by
  have ready : Landing.Ready 61587456 := at_cut.mp h
  unfold actual late
  split
  next lt =>
    have input : Agree (region avoid grid) (decode grid at61587456) (walk word blank 61587456) :=
      ⟨ready.2.cell,ready.2.heading,fun z hz =>
        ready.2.field _ ⟨hz.1,(Bool.and_eq_true_iff.mp hz.2).1⟩⟩
    have safe (j : Nat) (hj : j < 640) :
        region avoid grid (pos word (decode grid at62356480) j) :=
      ⟨part62357120.segment.bounded _ hj,part62357120.inside _ hj⟩
    rw [show 62357117+i = 61587456+769024+(637+i) by omega,← join,← join _ 61587456 769024]
    exact (agree ((later.transfer input).1.walk (w:=word) (n:=637+i)
      (fun j hj => safe j (by omega))) (safe _ (by omega))).trans (before i lt)
  next ge =>
    rw [show 62357117+i = 61587456+769664+(i-3) by omega,← join]
    exact (agree ((Landing.matched Approach.checked ready).walk (w:=word) (n:=i-3)
      (fun j hj => (Landing.local_trace j (by omega)).1))
      (Landing.local_trace (i-3) (by omega)).1).trans (after _ (by omega))

def shift (z : Cell) : Cell := (z.1+167,z.2-39)
def translated (a : Reading) : Reading := (shift a.1,a.2)

def pattern (i : Nat) (a b : Reading) : Prop :=
  (1 ≤ i → i < 29 → shift a.1 = b.1) ∧
  (i = 0 ∨ i = 29 → shift a.1 ≠ b.1) ∧
  (2 ≤ i → i < 29 → a.2.1 = b.2.1) ∧
  (6 ≤ i → i < 20 → translated a = b) ∧
  (i = 5 ∨ i = 20 → a.2.2 ≠ b.2.2)

instance (i : Nat) (a b : Reading) : Decidable (pattern i a b) := by
  unfold pattern
  infer_instance

/-- In this alignment the common position window has length 28, the
common location/heading/phase window through the laps has length 14.
Both windows have checked mismatches on the two adjacent steps. -/
theorem comparison (e : walk word blank 15728640 = decode thin at15728640)
    (h : Middle) (i : Nat) (hi : i < 30) :
    pattern i (actual (16329015+i)) (actual (62357117+i)) := by
  have ok : ((List.range 30).all fun j =>
    decide (pattern j (fetch early j) (late j))) = true := by decide +kernel
  rw [first e _ hi,second h _ hi]
  exact of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

theorem marks (e : walk word blank 15728640 = decode thin at15728640) :
    pos word blank 16329027 = (376,341) ∧ pos word blank 16329031 = (376,341) :=
  ⟨congrArg Prod.fst (first e 12 (by decide)),congrArg Prod.fst (first e 16 (by decide))⟩

end AtlasFrontier.SwitchGuard.Twins
