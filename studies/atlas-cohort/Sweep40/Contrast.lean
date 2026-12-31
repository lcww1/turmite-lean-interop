import Sweep40.Local

/-! A blocker 55 cells away. Reuse the opening from SwitchGuard
through the checkpoint just before the first visit to the quadrant. -/
namespace AtlasFrontier.SwitchGuard.Contrast
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay Events Sweep22
open Fourth (at3739648 at3740672)
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

private theorem start : Guarded permit grid word initial at3739648 3739648 :=
  (Guarded.append (Guarded.append (Guarded.append (Guarded.append (Guarded.append (Opening.checked.append Second.checked) Third.checked) (Guarded.append
    Fourth.block3162112 (Guarded.append
    Fourth.block3178496
    Fourth.block3194880))) (Guarded.append (Guarded.append
    Fourth.block3211264 (Guarded.append
    Fourth.block3227648
    Fourth.block3244032)) (Guarded.append
    Fourth.block3260416 (Guarded.append
    Fourth.block3276800
    Fourth.block3293184)))) (Guarded.append (Guarded.append (Guarded.append
    Fourth.block3309568
    Fourth.block3325952) (Guarded.append
    Fourth.block3342336 (Guarded.append
    Fourth.block3358720
    Fourth.block3375104))) (Guarded.append (Guarded.append
    Fourth.block3391488 (Guarded.append
    Fourth.block3407872
    Fourth.block3424256)) (Guarded.append
    Fourth.block3440640 (Guarded.append
    Fourth.block3457024
    Fourth.block3473408))))) (Guarded.append (Guarded.append (Guarded.append (Guarded.append
    Fourth.block3489792
    Fourth.block3506176) (Guarded.append
    Fourth.block3522560 (Guarded.append
    Fourth.block3538944
    Fourth.block3555328))) (Guarded.append (Guarded.append
    Fourth.block3571712 (Guarded.append
    Fourth.block3588096
    Fourth.block3604480)) (Guarded.append
    Fourth.block3620864 (Guarded.append
    Fourth.block3637248
    Fourth.block3653632)))) (Guarded.append (Guarded.append (Guarded.append
    Fourth.block3670016 (Guarded.append
    Fourth.block3686400
    Fourth.block3702784)) (Guarded.append
    Fourth.block3719168 (Guarded.append
    Fourth.block3735552 Fourth.part3735808))) (Guarded.append (Guarded.append Fourth.part3736064 (Guarded.append Fourth.part3736320 Fourth.part3736576)) (Guarded.append Fourth.part3737600 (Guarded.append Fourth.part3738624 Fourth.part3739648))))))

private def tip : Cell := (-172,-18)
private def roof := canopy false true tip 1024
private theorem roof_ok :
    roof.covers false true (0,0) = true ∧
    roof.covers false true at3739648.cell = true ∧
    roof.tiles false true grid at3739648.board = true ∧
    tip ≠ (0,0) ∧ tip ≠ at3739648.cell ∧ (decode grid at3739648).symbols tip = 0 :=
  by decide +kernel

private def away (z : Cell) : Bool := decide (z.1 = -172 → z.2 < -18 ∨ 36 ≤ z.2)
private theorem avoided :
    (loop away grid word 1046 (MovingReplay.Cursor.start at3739648)).isSome = true :=
  by decide +kernel

private theorem blocker_ok :
    ((MovingReplay.run grid word 668 at3739648).map Snapshot.cell) = some (-172,36) :=
  by decide +kernel

private def r : Loss := ⟨false,true,(-173,-20),3,3740694,(-173,-20),(-173,-19)⟩
private theorem loss_ok : r.test grid word at3740672 21 = true := by decide +kernel

def Square (s : State) (i : Nat) (x y : Int) : Prop :=
  pos word s (i+0) = (x+2,y+1) ∧ old word s (i+0) = 0 ∧
  pos word s (i+1) = (x+1,y+1) ∧ old word s (i+1) = 0 ∧
  pos word s (i+2) = (x+1,y) ∧ old word s (i+2) = 3 ∧
  pos word s (i+3) = (x,y) ∧ old word s (i+3) = 3 ∧
  pos word s (i+4) = (x,y+1)

private theorem approach : Square (decode grid at3740672) 18 (-173) (-20) := by
  unfold Square
  decide +kernel

attribute [local irreducible] walk

private theorem before (z : Cell) (seen : Reached word 3739648 z) :
    ¬ Beyond false true tip z := by
  intro over
  obtain ⟨y,v,b⟩ := ((beyond_closed false true tip).history_iff
    Landing.first_three.mixed 3739648).mp ⟨z,seen,over⟩
  rw [start.from_blank.1] at v
  obtain ⟨origin,head,tiles,no0,noHead,empty⟩ := roof_ok
  rcases v with v|v|v
  · subst y
    exact no0 (pinned b (Marks.beyond_of_cover _ _ _ _ origin)).symm
  · subst y
    exact noHead (pinned b (Marks.beyond_of_cover _ _ _ _ head)).symm
  · exact v ((pinned b (Marks.tiled _ _ _ _ _ tiles _ v)).symm ▸ empty)

theorem gap (k : Int) (lo : 1 ≤ k) (hi : k ≤ 54) :
    ¬ Reached word 3740693 (-172,-19+k) := by
  rintro ⟨i,le,hit⟩
  by_cases early : i ≤ 3739648
  · exact before _ ⟨i,early,hit⟩ (by simp [Beyond,orient,tip]; omega)
  have ok := avoided
  cases h : loop away grid word 1046 (MovingReplay.Cursor.start at3739648) with
  | none => simp [h] at ok
  | some b =>
    have a := (checked h).inside (i-3739648) (by omega)
    rw [← start.from_blank.1,pos,join,show 3739648+(i-3739648) = i by omega] at a
    change away (pos word blank i) = true at a
    rw [hit] at a
    simp [away] at a
    omega

theorem blocker : pos word blank 3740316 = (-172,36) := by
  have ok := blocker_ok
  cases h : MovingReplay.run grid word 668 at3739648 with
  | none => simp [h] at ok
  | some b =>
    simp only [h,Option.map_some,Option.some.injEq] at ok
    rw [MovingReplay.run_eq] at h
    rw [pos,show 3740316 = 3739648+668 by decide,← join,start.from_blank.1,
      (run_sound h).destination]
    exact ok

private theorem saved : walk word blank 3740672 = decode grid at3740672 :=
  (start.append Fourth.part3740672).from_blank.1

theorem square : Square blank 3740690 (-173) (-20) := by
  have eq (n : Nat) : walk word blank (3740690+n) =
      walk word (decode grid at3740672) (18+n) := by
    rw [← saved,join]
    congr 1
    omega
  have h := approach
  unfold Square at *
  simp only [pos,old,eq]
  exact h

theorem single (z : Cell) :
    (Extreme false true (Reached word 3740693) z ∧ ¬ Extreme false true (Reached word 3740694) z) ↔
      z = (-173,-20) := by
  have e : Extreme false true (Reached word 3740693) (-173,-20) :=
    (Loss.witness Landing.first_three saved loss_ok rfl).1
  have seen : Reached word 3740693 (-172,-19) := ⟨3740691,by decide,square.2.2.1⟩
  have g : Flank false true (-173,-20) (-173,-19) (-172,-19) := by decide
  have land : pos word blank (3740693+1) = (-173,-19) := square.2.2.2.2.2.2.2.2
  rw [g.losses e seen land]
  refine ⟨?_,Or.inl⟩
  rintro (same|⟨_,free⟩)
  · exact same
  · exact False.elim (free (-172,36) (by decide) ⟨3740316,by decide,blocker⟩)

/-! Two northwest landings with indistinguishable local tapes. -/

open Opening (at458752)

private theorem earlier : Guarded permit grid word initial at458752 458752 :=
  (Guarded.append (Guarded.append (Guarded.append (Guarded.append Opening.block16384
    (Guarded.append Opening.block32768
    Opening.block49152))
    (Guarded.append (Guarded.append Opening.block65536
    Opening.block81920)
    (Guarded.append Opening.block98304
    Opening.block114688)))
    (Guarded.append (Guarded.append Opening.block131072
    (Guarded.append Opening.block147456
    Opening.block163840))
    (Guarded.append (Guarded.append Opening.block180224
    Opening.block196608)
    (Guarded.append Opening.block212992
    Opening.block229376))))
    (Guarded.append (Guarded.append (Guarded.append Opening.block245760
    (Guarded.append Opening.block262144
    Opening.block278528))
    (Guarded.append (Guarded.append Opening.block294912
    Opening.block311296)
    (Guarded.append Opening.block327680
    Opening.block344064)))
    (Guarded.append (Guarded.append Opening.block360448
    (Guarded.append Opening.block376832
    Opening.block393216))
    (Guarded.append (Guarded.append Opening.block409600
    Opening.block425984)
    (Guarded.append Opening.block442368
    Opening.block458752)))))

private def c : Loss := ⟨false,true,(-66,85),3,459604,(-66,85),(-66,86)⟩
private def a : Loss := ⟨false,true,(-65,86),1,459604,(-66,85),(-66,86)⟩

private theorem both_ok :
    c.test grid word at458752 851 = true ∧ a.test grid word at458752 851 = true := by
  decide +kernel

private theorem at_pair :
    Extreme false true (Reached word 459603) (-66,85) ∧
    Extreme false true (Reached word 459603) (-65,86) ∧
    pos word blank 459604 = (-66,86) :=
  ⟨(Loss.witness Landing.first_three earlier.from_blank.1 both_ok.1 rfl).1,
   (Loss.witness Landing.first_three earlier.from_blank.1 both_ok.2 rfl).1,
   (Loss.witness Landing.first_three earlier.from_blank.1 both_ok.1 rfl).2.2.2.1⟩

theorem double (z : Cell) :
    (Extreme false true (Reached word 459603) z ∧ ¬ Extreme false true (Reached word 459604) z) ↔
      z = (-66,85) ∨ z = (-65,86) := by
  obtain ⟨e,f,l⟩ := at_pair
  have g : Flank false true (-66,85) (-66,86) (-65,86) := by decide
  have free := (g.clear e f.1).mp f
  have eq := g.losses e f.1 (show pos word blank (459603+1) = _ from l) z
  exact ⟨fun h => (eq.mp h).imp_right And.left,
    fun h => eq.mpr (h.imp_right fun p => ⟨p,free⟩)⟩

/-- The incoming heading and 81 phases centred on the head. North is up. -/
def window (s : State) : Side × List (List Nat) :=
  (s.heading, (List.range 9).map fun (j : Nat) => (List.range 9).map fun (i : Nat) =>
    s.symbols (s.cell.1 + (i : Int) - 4, s.cell.2 + 4 - (j : Int)))

def pattern : Side × List (List Nat) := (.west,[
    [0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,1,1,1],
    [0,0,0,0,3,4,4,4,4],
    [0,0,0,0,3,7,7,7,7],
    [0,0,0,0,3,6,10,10,9],
    [0,0,0,0,3,6,8,10,11],
    [0,0,0,0,3,6,6,8,12]])

private def view (u : Snapshot) (n : Nat) : Option (Side × List (List Nat)) :=
  (MovingReplay.run grid word n u).map fun b => window (decode grid b)

private theorem early_view : view at458752 851 = some pattern := by decide +kernel
private theorem late_view : view at3740672 21 = some pattern := by decide +kernel

private theorem view_sound {u : Snapshot} {t n : Nat}
    (eq : walk word blank t = decode grid u) (h : view u n = some pattern) :
    window (walk word blank (t+n)) = pattern := by
  unfold view at h
  cases ok : MovingReplay.run grid word n u with
  | none => simp [ok] at h
  | some b =>
    simp only [ok,Option.map_some,Option.some.injEq] at h
    rw [MovingReplay.run_eq] at ok
    rw [← join,eq,(run_sound ok).destination]
    exact h

theorem identical :
    window (walk word blank 459603) = pattern ∧
    window (walk word blank 3740693) = pattern :=
  ⟨view_sound earlier.from_blank.1 early_view,view_sound saved late_view⟩

private def checkSquare (u : Snapshot) : Bool :=
  match MovingReplay.run grid word 848 u with
  | none => false
  | some b =>
    let s := decode grid b
    decide (pos word s 0 = (-64,86) ∧ old word s 0 = 0 ∧
      pos word s 1 = (-65,86) ∧ old word s 1 = 0 ∧
      pos word s 2 = (-65,85) ∧ old word s 2 = 3 ∧
      pos word s 3 = (-66,85) ∧ old word s 3 = 3 ∧
      pos word s 4 = (-66,86))

private theorem route : checkSquare at458752 = true := by decide +kernel

theorem square_pair : Square blank 459600 (-66) 85 := by
  have ok := route
  unfold checkSquare at ok
  cases h : MovingReplay.run grid word 848 at458752 with
  | none => simp [h] at ok
  | some b =>
    simp only [h,decide_eq_true_eq] at ok
    rw [MovingReplay.run_eq] at h
    have s : walk word blank 459600 = decode grid b := by
      rw [show 459600 = 458752+848 by decide,← join,earlier.from_blank.1,(run_sound h).destination]
    have eq (n : Nat) : walk word blank (459600+n) =
        walk word (decode grid b) n := by rw [← join,s]
    unfold Square
    simp only [pos,old,eq]
    exact ok

/-- Even the first 54 membership queries north of A agree. -/
theorem same_ray (k : Int) (lo : 1 ≤ k) (hi : k ≤ 54) :
    ¬ Reached word 459603 (-65,86+k) ∧ ¬ Reached word 3740693 (-172,-19+k) := by
  have f := at_pair.2.1
  refine ⟨fun r => ?_,gap k lo hi⟩
  have p := f.2 _ r (by simp [Beyond,orient]; omega)
  simp [Prod.ext_iff] at p
  omega

/-- The first 54 history queries along the ray north of A. -/
def probes (t : Nat) (x y : Int) (i : Fin 54) : Prop :=
  Reached word t (x+1,y+1+((i.val : Int)+1))

/-- No predicate of the local phases, heading and these 54 history bits
can decide the loss of A, even restricted to this one blank walk, this
orientation and this particular sequence of positions and reads. -/
theorem no_window :
    ¬ ∃ test : (Side × List (List Nat)) → (Fin 54 → Prop) → Prop,
      ∀ (i : Nat) (x y : Int), Square blank i x y →
        Extreme false true (Reached word (i+3)) (x,y) →
        (test (window (walk word blank (i+3))) (probes (i+3) x y) ↔
          (Extreme false true (Reached word (i+3)) (x+1,y+1) ∧
           ¬ Extreme false true (Reached word (i+4)) (x+1,y+1))) := by
  rintro ⟨test,h⟩
  have eq : probes 459603 (-66) 85 = probes 3740693 (-173) (-20) := by
    funext i
    apply propext
    obtain ⟨l,r⟩ := same_ray ((i.val : Int)+1) (by omega) (by omega)
    exact iff_of_false l r
  have hit : test (window (walk word blank 459603)) (probes 459603 (-66) 85) :=
    (h 459600 (-66) 85 square_pair at_pair.1).mpr ((double _).mpr (Or.inr rfl))
  rw [identical.1,← identical.2,eq] at hit
  have miss := h 3740690 (-173) (-20) square (((single _).mpr rfl).1)
  have impossible : (-172,-19) = ((-173,-20) : Cell) := (single _).mp (miss.mp hit)
  exact (by decide : ((-172,-19) : Cell) ≠ (-173,-20)) impossible

end AtlasFrontier.SwitchGuard.Contrast
