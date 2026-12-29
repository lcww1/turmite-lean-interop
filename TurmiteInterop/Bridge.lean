module

public import TurmiteInterop.Model
public import TurmiteInterop.Periods

/-! The two models agree at every physical step and have identical period sets. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop

variable {w : Word} {s : State} {n : Nat}

namespace Steady
theorem shift_dir (x y : Int) : shift (sq x y) (dir 0) = sq x (y + 1) ∧ shift (sq x y) (dir 1) = sq (x + 1) y ∧
    shift (sq x y) (dir 2) = sq x (y - 1) ∧ shift (sq x y) (dir 3) = sq (x - 1) y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (funext i; revert i; simp [Fin.forall_fin_two, shift, sq, dir]; try omega)

end Steady

theorem pair_point (z : Cell) : pair (point z) = z := rfl

theorem point_pair (u : Steady.Pos 2) : point (pair u) = u := by
  funext i
  revert i
  simp [Fin.forall_fin_two, point, pair, Steady.sq]

theorem point_shift (v z : Cell) :
    point (shift v z) = Steady.shift (point z) (point v) := by
  funext i
  revert i
  simp [Fin.forall_fin_two, point, shift, Steady.sq, Steady.shift]

private theorem move (z : Cell) (d : Side) :
    point (neighbour z d) = Steady.shift (point z) (Steady.dir (heading d)) := by
  rcases Steady.shift_dir z.1 z.2 with ⟨a,b,c,e⟩
  cases d
  all_goals first | exact a.symm | exact b.symm | exact c.symm | exact e.symm

private theorem turn (d : Side) (a : Rotor) :
    heading (Parity.turn a d) =
      (if (match a with | .left => false | .right => true) = true
       then heading d + 1 else heading d + 3) := by
  cases a <;> cases d <;> rfl

/-- The modulo in encode loses no information on a valid tape. -/
theorem reading (len : w.turns.length = n+1) (ok : Valid w s) :
    (encode s n).read.val = s.read := by
  change (s.read % (n+1)) = _
  exact Nat.mod_eq_of_lt (len ▸ ok s.cell)

private theorem increment (i : Fin (n+1)) : (i+1).val = (i.val+1) % (n+1) := by
  rw [Fin.val_add]
  change (i.val + 1 % (n+1)) % (n+1) = _
  rw [Nat.add_mod_mod]

/-- No time shift, reflection, or restriction to reachable blank states. -/
theorem one_step (len : w.turns.length = n+1) (ok : Valid w s) :
    Steady.step (machine w n) (encode s n) = encode (step w s) n := by
  have hr := reading len ok
  have rot : (machine w n).next (encode s n).state (encode s n).read =
      heading (step w s).heading := by
    simp only [machine, Steady.ant, right, hr]
    exact (turn s.heading (letter w s.read)).symm
  have loc : Steady.shift (encode s n).pos
      ((machine w n).move (encode s n).state (encode s n).read) =
      point (step w s).cell := by
    change Steady.shift (point s.cell) (Steady.dir
      ((machine w n).next (encode s n).state (encode s n).read)) = _
    rw [rot]
    exact (move s.cell (step w s).heading).symm
  unfold Steady.step
  rw [loc, rot]
  congr 1
  funext u
  have eq : u = (encode s n).pos ↔ pair u = s.cell :=
    ⟨fun h => h ▸ pair_point s.cell, fun h => (point_pair u).symm.trans (congrArg point h)⟩
  rw [eq]
  split
  · rename_i hit
    apply Fin.ext
    change ((encode s n).read + 1).val = ((step w s).symbols (pair u)) % (n+1)
    rw [increment, hr, hit]
    simp [step, len]
  · rename_i miss
    simp [encode, step, miss]

/-- The whole encoded configuration agrees at each physical time, even with infinite paint. -/
theorem run_eq (len : w.turns.length = n+1) (ok : Valid w s) (t : Nat) :
    Steady.run (machine w n) (encode s n) t = encode (walk w s t) n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Steady.run, ih, walk, one_step len (valid_walk ok t)]

/-- Equivalence for the specified lag and vector, including nonminimal periods.
The two existential thresholds need not agree. -/
theorem fixed_period_iff (len : w.turns.length = n+1) (ok : Valid w s)
    (paint : Painted s) {p : Nat} {v : Cell} (hp : 0 < p) (hv : v ≠ (0,0)) :
    (∃ N, Translates w s N p v) ↔ Observed (machine w n) (encode s n) p (point v) := by
  constructor
  · intro h
    obtain ⟨A,r⟩ := (period_iff paint hp hv).mp h
    refine ⟨A, fun t ht => ?_⟩
    obtain ⟨z,d,a⟩ := r t ht
    rw [run_eq len ok,run_eq len ok]
    refine ⟨congrArg heading d, Fin.ext ?_, ?_⟩
    · rw [reading len (valid_walk ok _),reading len (valid_walk ok _)]
      exact a
    · exact (congrArg point z).trans (point_shift v _)
  · rintro ⟨T,r⟩
    refine ⟨T,fun t ht => ?_⟩
    have z := (r t ht).2.2
    rw [run_eq len ok, run_eq len ok] at z
    change point (pos w s (t+p)) = Steady.shift (point (pos w s t)) (point v) at z
    rw [← point_shift] at z
    exact congrArg pair z

/-- All candidate lags agree, after quantifying over nonzero drifts. -/
theorem period_sets {w : Word} {s : State} {n : Nat} (len : w.turns.length = n+1)
    (ok : Valid w s) (paint : Painted s) :
    PosPeriod w s = ObsPeriod (machine w n) (encode s n) := by
  funext p
  apply propext
  constructor
  · rintro ⟨hp,v,hv,r⟩
    refine ⟨hp,point v,?_,(fixed_period_iff len ok paint hp hv).mp r⟩
    by_cases h : v.1 = 0
    · exact ⟨1, fun k => hv (Prod.ext h k)⟩
    · exact ⟨0, h⟩
  · rintro ⟨hp,u,⟨i,hi⟩,r⟩
    have hv : pair u ≠ (0,0) := by
      intro e
      have h := point_pair u
      rw [e] at h
      apply hi
      rw [← h]
      revert i
      simp [Fin.forall_fin_two, point, Steady.sq]
    exact ⟨hp,pair u,hv,(fixed_period_iff len ok paint hp hv).mpr (by rw [point_pair]; exact r)⟩

/-- The least positive lag transfers without changing its value. -/
theorem least_period_iff {w : Word} {s : State} {n : Nat} (len : w.turns.length = n+1)
    (ok : Valid w s) (paint : Painted s) (p : Nat) :
    LeastLag (PosPeriod w s) p ↔ LeastLag (ObsPeriod (machine w n) (encode s n)) p := by
  rw [period_sets len ok paint]

/-- Existence of a translating tail transfers between models. -/
theorem highway_iff (len : w.turns.length = n+1) (ok : Valid w s)
    (paint : Painted s) :
    Highway w s ↔ Steady.Highway (machine w n) (encode s n) := by
  constructor
  · rintro ⟨N,p,v,hp,hv,h⟩
    have e : PosPeriod w s p := ⟨hp,v,hv,N,h⟩
    rw [period_sets len ok paint] at e
    obtain ⟨_,u,hu,T,r⟩ := e
    exact ⟨T,p,u,hp,hu,r⟩
  · rintro ⟨T,p,u,hp,hu,h⟩
    have e : ObsPeriod (machine w n) (encode s n) p := ⟨hp,u,hu,T,h⟩
    rw [← period_sets len ok paint] at e
    obtain ⟨_,v,hv,N,r⟩ := e
    exact ⟨N,p,v,hp,hv,r⟩

private theorem box (l : List Cell) :
    ∃ R : Int, ∀ z ∈ l, -R ≤ z.1 ∧ z.1 ≤ R ∧ -R ≤ z.2 ∧ z.2 ≤ R := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons z l ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨max r (max (max z.1 (-z.1)) (max z.2 (-z.2))), fun y h => ?_⟩
    rcases List.mem_cons.mp h with e|e
    · subst y; omega
    · have := hr y e; omega

/-- Finite support on the word tape gives the box condition on the encoded board. -/
theorem finite_paint (paint : Painted s) (n : Nat) :
    Steady.FinitelyMany (encode s n) 0 := by
  obtain ⟨cs,hcs⟩ := paint
  obtain ⟨r,hr⟩ := box cs
  refine ⟨r,fun u outside => ?_⟩
  have miss : pair u ∉ cs := by
    intro h
    have inside := hr _ h
    simp only [pair] at inside
    obtain ⟨i,hi⟩ := outside
    have both : i = 0 ∨ i = 1 := by omega
    rcases both with e|e <;> subst i <;> omega
  simp [encode,hcs _ miss]

/-- Every phase of a decoded board is in range for a word with the same alphabet. -/
theorem valid_decode (len : w.turns.length = n+1) (c : Steady.Config 2 4 (n+1)) :
    Valid w (decode c) := by
  intro z
  rw [len]
  exact (c.board (point z)).isLt

/-- Encoding, then decoding, is lossless on every valid state. -/
@[simp] theorem decode_encode (len : w.turns.length = n+1) (ok : Valid w s) :
    decode (encode s n) = s := by
  have h : side (heading s.heading) = s.heading := by cases s.heading <;> rfl
  have b : (fun z => (Fin.ofNat (n+1) (s.symbols (pair (point z)))).val) = s.symbols := by
    funext z
    rw [pair_point, Fin.val_ofNat, Nat.mod_eq_of_lt (len ▸ ok z)]
  unfold decode encode
  dsimp only
  rw [pair_point, h, b]

/-- Every four-heading configuration is the encoding of its decoded state. -/
@[simp] theorem encode_decode (c : Steady.Config 2 4 (n+1)) :
    encode (decode c) n = c := by
  have h : ∀ d, heading (side d) = d := by decide
  have b : (fun u => Fin.ofNat (n+1) (c.board (point (pair u))).val) = c.board := by
    funext u
    rw [point_pair]
    apply Fin.ext
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (c.board u).isLt]
  unfold encode decode
  dsimp only
  rw [point_pair, h, b]

/-- The control table and alphabet length determine how to read an arbitrary machine start. -/
theorem run_decode (len : w.turns.length = n+1) (c : Steady.Config 2 4 (n+1)) (t : Nat) :
    decode (Steady.run (machine w n) c t) = walk w (decode c) t := by
  have valid := valid_decode len c
  have h := run_eq len valid t
  rw [encode_decode] at h
  rw [h, decode_encode len (valid_walk valid t)]

private theorem interval (r : Int) :
    ∃ xs : List Int, ∀ x : Int, -r ≤ x → x ≤ r → x ∈ xs := by
  refine ⟨(List.range (2*r.natAbs+1)).map (fun i : Nat => (i : Int) - r), ?_⟩
  intro x lo hi
  exact List.mem_map.mpr ⟨(x+r).toNat, List.mem_range.mpr (by omega), by omega⟩

/-- Machine-side finite support gives a finite list of possible marked cells. -/
theorem painted_decode {c : Steady.Config 2 4 (n+1)} (h : Steady.FinitelyMany c 0) :
    Painted (decode c) := by
  obtain ⟨r, outside⟩ := h
  obtain ⟨xs, mem⟩ := interval r
  refine ⟨xs.flatMap (fun x => xs.map (fun y => (x,y))), fun z miss => ?_⟩
  have out : ∃ i, r < point z i ∨ point z i < -r := by
    by_cases x : r < z.1 ∨ z.1 < -r
    · exact ⟨0,x⟩
    by_cases y : r < z.2 ∨ z.2 < -r
    · exact ⟨1,y⟩
    exact False.elim (miss (List.mem_flatMap.mpr ⟨z.1, mem _ (by omega) (by omega),
      List.mem_map.mpr ⟨z.2, mem _ (by omega) (by omega), rfl⟩⟩))
  exact congrArg Fin.val (outside _ out)

/-- Apply the highway equivalence directly to a machine-side start. -/
theorem highway_decode_iff (len : w.turns.length = n+1) {c : Steady.Config 2 4 (n+1)}
    (h : Steady.FinitelyMany c 0) : Highway w (decode c) ↔ Steady.Highway (machine w n) c := by
  simpa only [encode_decode] using highway_iff len (valid_decode len c) (painted_decode h)

end TurmiteInterop
