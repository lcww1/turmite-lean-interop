import Short2500Wide.Sparse

/-! Replay a checkpoint interval once. Keep no list of departures in the
exported theorem. The only trace data crossing the checkpoint are the
exact hull of each piece and the total number of visits to one class. -/
namespace AtlasFrontier.Short2500Wide.Scan
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.SparseReplay (Snapshot Segment initial run_sound)
open TurmiteInterop.MovingReplay (Cursor)
open LastFailure Rectangle Short62 Short350.Intervals Short350.Pieces
set_option autoImplicit false
attribute [local irreducible] orbit

variable (f : TurmiteInterop.Replay.Frame) (c : Claim)

def leg : Nat → Cursor → Option (Cursor × List Cell)
  | 0,u => some (u,[])
  | n+1,u => do
    let v ← TurmiteInterop.MovingReplay.advance f (ant c.band) u
    let (z,xs) ← leg n v
    return (z,u.cell :: xs)

def run (k : Cell) : List Profile → Cursor → Option (Cursor × Nat)
  | [],u => some (u,0)
  | r::rs,u => do
    let (v,xs) ← leg f c (r.stop-r.lo) u
    if same (box xs) r.box then
      let (z,n) ← run k rs v
      return (z,(xs.map (TurmiteInterop.Itinerary.driftKey c.drift)).count k+n)
    else none

def check (k : Cell) (i j n : Nat) (parts : List Profile) (a b : Snapshot) :=
  chain j i parts &&
    decide ((run f c k parts (Cursor.start a)).map (fun q => (q.1.save,q.2)) = some (b,n))

variable {f c} {a b : Snapshot} {u v : Cursor} {k : Cell} {i j n : Nat}
  {parts : List Profile} {xs : List Cell}

theorem trace (h : leg f c n u = some (v,xs)) :
    Segment f (ant c.band) u.save v.save n ∧
    ∀ t, Segment f (ant c.band) initial u.save t → Path c.word t n xs := by
  induction n generalizing u xs with
  | zero =>
    simp [leg] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨⟨rfl,by intro i hi;omega⟩,?_⟩
    simp [Path]
  | succ n ih =>
    cases ha : TurmiteInterop.MovingReplay.advance f (ant c.band) u with
    | none => simp [leg,ha] at h
    | some y =>
      cases hb : leg f c n y with
      | none => simp [leg,ha,hb] at h
      | some pair =>
        obtain ⟨z,ys⟩ := pair
        simp [leg,ha,hb] at h
        obtain ⟨rfl,rfl⟩ := h
        have one : Segment f (ant c.band) u.save y.save 1 := by
          apply run_sound
          have step := TurmiteInterop.MovingReplay.advance_eq f (ant c.band) u
          rw [ha] at step
          simp [TurmiteInterop.SparseReplay.run,← step]
        obtain ⟨tail,walk⟩ := ih hb
        refine ⟨by rw [Nat.add_comm]; exact one.append tail,?_⟩
        intro t start
        obtain ⟨len,body⟩ := walk (t+1) (start.append one)
        refine ⟨by simp [len],?_⟩
        intro r hr
        cases r with
        | zero => exact (Sparse.state_at start).1.symm
        | succ r =>
          rw [List.getElem_cons_succ,body,show t+1+r=t+r.succ by omega]

theorem sound (seq : chain j i parts = true) (h : run f c k parts u = some (v,n)) :
    Segment f (ant c.band) u.save v.save (j-i) ∧
    ∀ _ : Segment f (ant c.band) initial u.save (c.obs+i),
      Short350.Pieces.Scan c k i j n parts := by
  induction parts generalizing i n u with
  | nil =>
    simp [chain] at seq
    simp [run] at h
    obtain ⟨rfl,rfl⟩ := h
    subst i
    rw [Nat.sub_self]
    refine ⟨⟨rfl,by intro r hr;omega⟩,fun _ => ⟨Nat.le_refl _,?_,[],?_⟩⟩
    · simp [Tight]
    simp [Path]
  | cons r rs ih =>
    rw [chain,Bool.and_eq_true,decide_eq_true_eq] at seq
    obtain ⟨⟨rfl,lt⟩,rest⟩ := seq
    cases ha : leg f c (r.stop-r.lo) u with
    | none => simp [run,ha] at h
    | some pair =>
      obtain ⟨y,ys⟩ := pair
      by_cases sameBox : same (box ys) r.box = true
      · cases hb : run f c k rs y with
        | none => simp [run,ha,sameBox,hb] at h
        | some pair =>
          obtain ⟨z,m⟩ := pair
          simp [run,ha,sameBox,hb] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨head,walk⟩ := trace ha
          obtain ⟨tail,scan⟩ := ih rest hb
          have bound := (bounds (rows:=r::rs) (i:=r.lo) (j:=j)
            (by simp [chain,lt,rest]) (r:=r) (by simp)).2
          refine ⟨by rw [show j-r.lo=r.stop-r.lo+(j-r.stop) by omega];exact head.append tail,?_⟩
          intro start
          have next := start.append head
          rw [show c.obs+r.lo+(r.stop-r.lo) = c.obs+r.stop by omega] at next
          have first : Short350.Pieces.Scan c k r.lo r.stop
              ((ys.map (TurmiteInterop.Itinerary.driftKey c.drift)).count k) [r] := by
            refine ⟨by omega,?_,ys,walk _ start,rfl⟩
            intro g hg
            rw [List.mem_singleton.mp hg]
            have eq {a b : Panel} (s : same a b = true) : a=b := by
              cases a; cases b; simpa [same] using s
            rw [← eq sameBox]
            exact box_sound (by omega) (walk _ start)
          exact merge first (scan next)
      simp [run,ha,sameBox] at h

structure Checked (f : TurmiteInterop.Replay.Frame) (c : Claim) (k : Cell)
    (i j n : Nat) (parts : List Profile) (a b : Snapshot) : Prop where
  segment : Segment f (ant c.band) a b (j-i)
  summary : Segment f (ant c.band) initial a (c.obs+i) → Short350.Pieces.Scan c k i j n parts

theorem certify (ok : check f c k i j n parts a b = true) :
    Checked f c k i j n parts a b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  cases h : run f c k parts (Cursor.start a) with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨z,m⟩ := pair
    obtain ⟨seq,eq⟩ := ok
    simp [h] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨seg,proof⟩ := sound seq h
    exact ⟨seg,proof⟩

end AtlasFrontier.Short2500Wide.Scan
