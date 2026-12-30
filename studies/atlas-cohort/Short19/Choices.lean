import Short19.VisitPhases
import Short19.LLLLLLLLLLLRL

/-! Phase choices on two boundaries of one translating strip.
Use the counts of *all* visits in a drift class, retaining both parities.
The choices refer to alternative initial tapes that preserve the entire
blank-start position sequence. The rank calculation and drift classes
use the work of Atharva Jillhewar and Tim McNamara cited in NOTICE.md. -/
namespace AtlasFrontier.Short19
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option Elab.async false

namespace Choices
open LLLLLLLLLLLRL
abbrev w := ant band
abbrev X := pos w blank
def diagonal (z : Cell) := z.1+z.2
abbrev strip (z : Cell) := -28 ≤ diagonal z ∧ diagonal z ≤ -18

def plan : Plan w blank :=
  ⟨245516,676,(2,-2),valid_blank _,by decide,by decide,
    proved.classified.translates,proved.classified.least.2⟩

private theorem walk :
    path = (List.range 676).map fun i => X (245516+i) := by
  have h : LastFailure.Path band.word 245516 676 path :=
    LastFailure.trace_sound seg245516 (by decide +kernel)
  have link (i : Nat) :
      TurmiteLean.Highways.Frontier.runFrom band.word TurmiteLean.Highways.blank i =
      TurmiteLean.Highways.orbit band.word i := by
    have e := TurmiteLean.Highways.Frontier.run_orbit band.word 0 i
    rw [Nat.zero_add] at e
    exact e
  apply List.ext_getElem
  · simp only [h.1,List.length_map,List.length_range]
  intro i hi _
  rw [List.getElem_map,List.getElem_range,h.2]
  exact (congrArg TurmiteLean.Highways.State.cell (link _)).symm.trans
    (physical band.word TurmiteLean.Highways.blank _).symm

private theorem first {t : Nat} (lo : 245516 ≤ t) (hi : t < 245516 + 676) :
    18 ≤ (X t).1 ∧ (X t).1 ≤ 27 ∧ strip (X t) := by
  have chk : (path.all fun z => decide
      (18 ≤ z.1 ∧ z.1 ≤ 27 ∧ -28 ≤ diagonal z ∧ diagonal z ≤ -18)) = true :=
    by decide +kernel
  rw [walk] at chk
  refine of_decide_eq_true (List.all_eq_true.mp chk _ ?_)
  exact List.mem_map.mpr ⟨t-245516,List.mem_range.mpr (by omega),congrArg X (by omega)⟩

private theorem move (d t : Nat) (ht : 245516 ≤ t) :
    X (t+676*d) = ((X t).1+2*d,(X t).2-2*d) := by
  have e := iterate plan.tr d t ht
  change X (t+676*d) = shift (scale (2,-2) d) (X t) at e
  rw [e]
  apply Prod.ext <;> simp [scale,shift] <;> omega

theorem tail {t : Nat} (ht : 245516 ≤ t) :
    let k : Int := ↑((t-245516)/676)
    18+2*k ≤ (X t).1 ∧ (X t).1 ≤ 27+2*k ∧ strip (X t) := by
  let i := 245516+(t-245516)%676
  have a := first (t:=i) (by unfold i; omega) (by unfold i; omega)
  have h : X t = ((X i).1+2*(↑((t-245516)/676):Int),
                   (X i).2-2*(↑((t-245516)/676):Int)) := by
    rw [← move _ _ (by unfold i; omega)]
    exact congrArg X (by unfold i; omega)
  simp only [h,strip,diagonal] at a ⊢
  omega

private theorem early {t : Nat} (ht : t < 245516) : (X t).1 < 36 := by
  have h := seg245516.bounded t ht
  rw [Replay.Frame.start] at h
  exact h.2.1

theorem clear : plan.Clear 251600 := by
  refine ⟨by decide,fun t late u hu e => ?_⟩
  change u ≤ 245516+676 at hu
  change X u = X t at e
  have h := tail (t:=t) (by omega)
  by_cases pre : u < 245516
  · have b := early pre
    rw [e] at b
    omega
  · have b := tail (t:=u) (by omega)
    rw [e] at b
    omega

/-- Indexed by x+y+28, separately for either parity of x. -/
def counts : List Nat := [10,21,33,45,51,52,37,28,27,23,11]
def visits (d : Int) := counts[(d+28).toNat]?.getD 0
def key (d r : Int) : Cell := (r,d-r)
def permits (d : Int) (a : Nat) := a = 0 ∨
  (d = -28 ∧ (a = 1 ∨ a = 12)) ∨ (d = -18 ∧ a = 12)
instance (d : Int) (a : Nat) : Decidable (permits d a) := by unfold permits; infer_instance

private theorem key_eq (z : Cell) :
    driftKey plan.v z = key (diagonal z) (z.1%2) := by
  change driftKey (2,-2) z = _
  apply Prod.ext <;> simp [driftKey,copyIndex,key,diagonal] <;> omega

private def keys := path.reverse.map (driftKey (2,-2))

private theorem keys_eq : plan.keys = keys := by
  unfold keys
  rw [walk]
  rfl

theorem profile (z : Cell) (hs : strip z) :
    0 < visits (diagonal z) ∧ plan.keys.count (driftKey plan.v z) = visits (diagonal z) := by
  have chk : ∀ i : Fin 11, ∀ r : Fin 2,
      let d : Int := (i.val : Int)-28
      0 < visits d ∧ keys.count (key d r.val) = visits d := by decide +kernel
  rw [keys_eq,key_eq]
  unfold strip at hs
  have h := chk ⟨(diagonal z+28).toNat,by omega⟩ ⟨(z.1%2).toNat,by omega⟩
  simpa only [show (↑(diagonal z+28).toNat:Int)-28 = diagonal z by omega,
    show (↑(z.1%2).toNat:Int) = z.1%2 by omega] using h

private theorem permitted (z : Cell) (hs : strip z) {a : Nat} (ha : a < 13) :
    Agrees w (visits (diagonal z)) a ↔ permits (diagonal z) a := by
  have chk : ∀ i : Fin 11, ∀ r : Fin 13,
      let d : Int := (i.val : Int)-28
      Short62.phase band (visits d) r.val = true ↔ permits d r.val := by decide +kernel
  unfold strip at hs
  have h := chk ⟨(diagonal z+28).toNat,by omega⟩ ⟨a,ha⟩
  rw [← Short62.phase_iff]
  simpa only [show (↑(diagonal z+28).toNat:Int)-28 = diagonal z by omega] using h

/-- Every point of this clipped strip is actually visited. -/
theorem reached (z : Cell) (east : 46 ≤ z.1) (hs : strip z) :
    ∃ t, 251600 ≤ t ∧ X t = z := by
  obtain ⟨gt,count⟩ := profile z hs
  obtain ⟨i,lo,hi,e⟩ := (plan.mem_keys (Nat.le_refl _)).mp
    (List.count_pos_iff.mp (count.symm ▸ gt : 0 < plan.keys.count (driftKey plan.v z)))
  change 245516 ≤ i at lo
  change i < 245516+676 at hi
  change driftKey plan.v (X i) = driftKey plan.v z at e
  have a := first lo hi
  let k := (z.1/2 - (X i).1/2).toNat
  have enough : 9 ≤ k := by unfold k; omega
  refine ⟨i+676*k, by omega, ?_⟩
  change pos w blank (i+plan.p*k) = z
  rw [iterate plan.tr k i lo]
  apply key_index_inj (v:=plan.v)
  · rwa [driftKey_shift plan.moves]
  · rw [copyIndex_shift plan.moves]
    change copyIndex (2,-2) (X i) + ↑k = copyIndex (2,-2) z
    simp only [copyIndex,show ¬ ((2:Int) = 0) by decide,ite_false,k]
    omega

/-- The ranks realised by departures from a given site are precisely
the indices below its entry in the count table. -/
theorem frequency (z : Cell) (east : 46 ≤ z.1) (hs : strip z) (j : Nat) :
    (∃ u, X u = z ∧ rank X z u = j) ↔ j < visits (diagonal z) := by
  obtain ⟨t,late,e⟩ := reached z east hs
  subst z
  rw [← (profile _ hs).2]
  exact ranks plan clear late j

/-- Every compatible initial symbol, including all 13 alternatives
off the strip where there are no visits. -/
theorem exact_phase (z : Cell) (east : 46 ≤ z.1) (a : Nat) :
    Fits w blank z a ↔ a < 13 ∧ (strip z → permits (diagonal z) a) := by
  by_cases hs : strip z
  · obtain ⟨t,late,e⟩ := reached z east hs
    subst z
    rw [fits_count plan clear late,(profile _ hs).2]
    constructor
    · exact fun h => ⟨h.1,fun _ => (permitted _ hs h.1).mp h.2⟩
    · exact fun h => ⟨h.1,(permitted _ hs h.1).mpr (h.2 hs)⟩
  · refine ⟨fun h => ⟨h.1,fun hi => (hs hi).elim⟩,fun h => ⟨h.1,?_⟩⟩
    intro t e
    change X t = z at e
    subst z
    by_cases pre : t < 245516
    · have := early pre
      omega
    · exact (hs (tail (by omega)).2.2).elim

/-- With the original pose, the left half of the tape blank and all
phases in range, these independent conditions are necessary and sufficient. -/
theorem fixed_path (r : State) (ok : Valid w r) (start : r.cell = blank.cell)
    (face : r.heading = blank.heading) (west : ∀ z : Cell, z.1 < 46 → r.symbols z = 0) :
    Follows w blank r ↔ ∀ z : Cell, 46 ≤ z.1 → strip z → permits (diagonal z) (r.symbols z) := by
  rw [follows_iff ok start face]
  constructor
  · intro fits z hz
    exact ((exact_phase z hz _).mp (fits z)).2
  intro allows z
  by_cases hz : 46 ≤ z.1
  · exact (exact_phase z hz _).mpr ⟨ok z,allows z hz⟩
  rw [west z (by omega)]
  exact reference (valid_blank _) z

/-- Two consecutive columns, each with two variable boundary sites. -/
structure Packet where
  lowEven : Nat
  lowOdd : Nat
  highEven : Nat
  highOdd : Nat
  deriving DecidableEq

def letters : List Packet :=
  [0,1,12].flatMap fun a =>
    [0,1,12].flatMap fun b =>
      [0,12].flatMap fun c =>
        [0,12].map fun d => ⟨a,b,c,d⟩

theorem size : letters.length = 36 ∧ letters.Nodup := by decide +kernel

private theorem allowed (u : Packet) :
    u ∈ letters ↔
    (u.lowEven = 0 ∨ u.lowEven = 1 ∨ u.lowEven = 12) ∧
    (u.lowOdd = 0 ∨ u.lowOdd = 1 ∨ u.lowOdd = 12) ∧
    (u.highEven = 0 ∨ u.highEven = 12) ∧ (u.highOdd = 0 ∨ u.highOdd = 12) := by
  obtain ⟨a,b,c,d⟩ := u
  simp only [letters,List.mem_map,List.mem_flatMap,List.mem_cons,List.not_mem_nil,
    or_false,Packet.mk.injEq]
  constructor
  · rintro ⟨_,ha,_,hb,_,hc,_,hd,rfl,rfl,rfl,rfl⟩
    exact ⟨ha,hb,hc,hd⟩
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨a,ha,b,hb,c,hc,d,hd,rfl,rfl,rfl,rfl⟩

def point (i : Nat) (r d : Int) : Cell := (46+2*i+r,d-(46+2*i+r))
def packet (board : State) (i : Nat) : Packet :=
  ⟨board.symbols (point i 0 (-28)),board.symbols (point i 1 (-28)),
   board.symbols (point i 0 (-18)),board.symbols (point i 1 (-18))⟩

variable {board : State}

theorem constrained (ok : Valid w board) (path : Follows w blank board)
    (z : Cell) (east : 46 ≤ z.1) (hs : strip z) :
    permits (diagonal z) (board.symbols z) :=
  ((exact_phase z east _).mp ((follows_iff ok (congrFun path.2 0) path.1).mp path z)).2 hs

theorem allowed_packet (ok : Valid w board) (h : Follows w blank board) (i : Nat) :
    packet board i ∈ letters := by
  rw [allowed]
  have law (r d : Int) (hr : 0 ≤ r) (hd : d = -28 ∨ d = -18) :
      permits d (board.symbols (point i r d)) := by
    have e : diagonal (point i r d) = d := by simp only [point,diagonal]; omega
    simpa only [e] using constrained ok h (point i r d)
      (by simp only [point]; omega) (by unfold strip; rw [e]; omega)
  have low (r : Int) (hr : 0 ≤ r) := law r (-28) hr (.inl rfl)
  have high (r : Int) (hr : 0 ≤ r) := law r (-18) hr (.inr rfl)
  simpa [packet,permits] using
    And.intro (low 0 (by decide)) (And.intro (low 1 (by decide))
      (And.intro (high 0 (by decide)) (high 1 (by decide))))

def emit (u : Packet) (r d : Int) :=
  if d = -28 then if r = 0 then u.lowEven else u.lowOdd
  else if d = -18 then if r = 0 then u.highEven else u.highOdd
  else 0

def column (z : Cell) := (z.1-46).toNat/2

def paint (f : Nat → Packet) : State :=
  { blank with symbols := fun z => if z.1 < 46 then 0 else emit (f (column z)) (z.1%2) (diagonal z) }

private theorem in_range {u : Packet} (h : u ∈ letters) (r d : Int) :
    emit u r d < 13 ∧ permits d (emit u r d) := by
  have a := (allowed _).mp h
  unfold emit permits
  split <;> split <;> first | omega | (split <;> omega)

theorem recover (f : Nat → Packet) (i : Nat) : packet (paint f) i = f i := by
  have get (r d : Int) (hr : r = 0 ∨ r = 1) :
      (paint f).symbols (point i r d) = emit (f i) r d := by
    have a : ¬(point i r d).1 < 46 := by unfold point; omega
    have b : column (point i r d) = i := by unfold column point; omega
    have c : (point i r d).1%2 = r := by unfold point; omega
    have e : diagonal (point i r d) = d := by simp only [point,diagonal]; omega
    simp only [paint,a,ite_false,b,c,e]
  unfold packet
  rw [get _ _ (.inl rfl),get _ _ (.inr rfl),get _ _ (.inl rfl),get _ _ (.inr rfl)]
  rfl

theorem realize (f : Nat → Packet) (h : ∀ i, f i ∈ letters) :
    Valid w (paint f) ∧ Follows w blank (paint f) ∧ packet (paint f) = f := by
  have ok : Valid w (paint f) := by
    intro z
    change (paint f).symbols z < 13
    simp only [paint]
    split
    · decide
    · exact (in_range (h _) _ _).1
  refine ⟨ok,(fixed_path _ ok rfl rfl (fun z h => by simp [paint,h])).mpr ?_,funext (recover f)⟩
  intro z east _
  simp only [paint,ite_eq_right (show ¬z.1 < 46 by omega)]
  exact (in_range (h _) _ _).2

/-- Once inside the strip, every admissible tape is determined by the packets. -/
theorem stored (ok : Valid w board) (h : Follows w blank board)
    (z : Cell) (east : 46 ≤ z.1) (hs : strip z) :
    board.symbols z = emit (packet board (column z)) (z.1%2) (diagonal z) := by
  have e : point (column z) (z.1%2) (diagonal z) = z := by
    apply Prod.ext <;> simp only [point,column,diagonal] <;> omega
  have law := constrained ok h z east hs
  simp only [emit,packet]
  have get (d : Int) (hd : diagonal z = d) :
      board.symbols z = if z.1%2 = 0 then board.symbols (point (column z) 0 d)
        else board.symbols (point (column z) 1 d) := by
    rw [hd] at e
    split
    · next even => rw [even] at e; rw [e]
    · next odd => rw [show z.1%2 = 1 by omega] at e; rw [e]
  split
  · exact get _ ‹_›
  split
  · exact get _ ‹_›
  unfold permits at law
  omega

def Period (f : Nat → Packet) (d : Nat) := ∃ Q, ∀ i, Q ≤ i → f (i+d) = f i

theorem periods (ok : Valid w board) (h : Follows w blank board) (d : Nat) :
    plan.InitialPeriod board d ↔ Period (packet board) d := by
  constructor
  · rintro ⟨A,same⟩
    refine ⟨A,fun i hi => ?_⟩
    have samePoint (r y : Int) (hr : 0 ≤ r) (hy : y = -28 ∨ y = -18) :
        board.symbols (point (i+d) r y) = board.symbols (point i r y) := by
      obtain ⟨t,late,e⟩ := reached (point i r y) (by unfold point; omega)
        (by simp [point,strip,diagonal]; omega)
      have bound := (tail (t:=t) (by omega)).2.1
      rw [e] at bound
      simp only [point] at bound
      have past : A ≤ t := by omega
      have both : board.symbols (X (t+676*d)) = board.symbols (X t) := same t past
      have shift : X (t+676*d) = point (i+d) r y := by
        rw [move _ _ (by omega),e]
        apply Prod.ext <;> simp only [point] <;> omega
      rwa [shift,e] at both
    simp only [packet,samePoint 0 (-28) (by decide) (.inl rfl),
      samePoint 1 (-28) (by decide) (.inl rfl),samePoint 0 (-18) (by decide) (.inr rfl),
      samePoint 1 (-18) (by decide) (.inr rfl)]
  · rintro ⟨Q,same⟩
    refine ⟨245516+676*(Q+14),fun t ht => ?_⟩
    change board.symbols (X (t+676*d)) = board.symbols (X t)
    obtain ⟨west,_,inside⟩ := tail (t:=t) (by omega)
    have east : 46 ≤ (X t).1 := by omega
    have pos : Q ≤ column (X t) := by unfold column; omega
    have shifted := move d t (by omega)
    have east' : 46 ≤ (X (t+676*d)).1 := by rw [shifted]; omega
    have col : column (X (t+676*d)) = column (X t)+d := by
      rw [shifted]
      simp only [column]
      omega
    have diag : diagonal (X (t+676*d)) = diagonal (X t) := by
      rw [shifted]
      simp only [diagonal]
      omega
    have parity : (X (t+676*d)).1%2 = (X t).1%2 := by rw [shifted]; omega
    have ins' := (tail (t:=t+676*d) (by omega)).2.2
    rw [stored ok h _ east' ins',stored ok h _ east inside,col,same _ pos,diag,parity]

/-- Every positive observational lag on any compatible tape is detected
by the sequence of four boundary phases, two in each adjacent column. -/
theorem spectrum (ok : Valid w board) (h : Follows w blank board) (q : Nat) :
    ObsPeriod (machine w 12) (encode board 12) q ↔
      ∃ d, 0 < d ∧ q = 676*d ∧ Period (packet board) d := by
  rw [plan.lag_iff (show w.turns.length = 12+1 by decide) ok h]
  simp only [periods ok h]
  rfl

/-- The same equivalence with the drift vector retained. -/
theorem displacement (ok : Valid w board) (h : Follows w blank board)
    {q : Nat} (positive : 0 < q) (v : Cell) :
    Observed (machine w 12) (encode board 12) q (TurmiteInterop.point v) ↔
      ∃ d, 0 < d ∧ q = 676*d ∧ v = scale (2,-2) d ∧ Period (packet board) d := by
  rw [plan.spectrum (show w.turns.length = 12+1 by decide) ok h positive]
  simp only [periods ok h]
  rfl

theorem painted_spectrum (f : Nat → Packet) (h : ∀ i, f i ∈ letters) (q : Nat) :
    ObsPeriod (machine w 12) (encode (paint f) 12) q ↔
      ∃ d, 0 < d ∧ q = 676*d ∧ Period f d := by
  obtain ⟨ok,path,eq⟩ := realize f h
  rw [spectrum ok path,eq]

def alternate (a b : Packet) (i : Nat) := if i%2 = 0 then a else b

/-- Alternating any two distinct allowed packets doubles the least
observational lag, preserving the whole path by `realize`. -/
theorem alternating {a b : Packet} (ha : a ∈ letters) (hb : b ∈ letters) (ne : a ≠ b) :
    let obs := ObsPeriod (machine w 12) (encode (paint (alternate a b)) 12)
    obs 1352 ∧ ∀ q, obs q → 1352 ≤ q := by
  have allowed (i : Nat) : alternate a b i ∈ letters := by
    unfold alternate
    split <;> assumption
  constructor
  · apply (painted_spectrum _ allowed _).mpr
    refine ⟨2,by decide,rfl,0,fun i _ => ?_⟩
    rw [alternate,alternate,show (i+2)%2 = i%2 by omega]
  · intro q h
    obtain ⟨d,hd,e,N,same⟩ := (painted_spectrum _ allowed _).mp h
    by_cases le : 2 ≤ d
    · omega
    have eq := same (2*N) (by omega)
    rw [alternate,alternate,ite_eq_right (show ¬(2*N+d)%2 = 0 by omega),
      ite_eq_left (show (2*N)%2 = 0 by omega)] at eq
    exact (ne eq.symm).elim

end Choices
end AtlasFrontier.Short19
