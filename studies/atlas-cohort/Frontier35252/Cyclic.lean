import Frontier35252.Residue

/-! How much of this classification survives a cyclic shift of the spelling?
The comparison concerns distinct prepared paths, one for each literal word.
It does not change the word while keeping an assigned tape fixed. -/
namespace AtlasFrontier.Short.Through35252.Cyclic
open TurmiteLean.Highways.Frontier TurmiteInterop
open Through1296 (offsets)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

abbrev Spelling := List TurmiteLean.Rotor

def words (flex : Bool) := (group flex).map Record.spelling

/-- A necessary condition for membership. Two words with equal codes
could only add candidates. The reverse implication below uses literal words. -/
private def mask : List Spelling → Nat
  | [] => 0
  | w :: ws => (1 <<< AtlasCohort.code w) ||| mask ws

private theorem marked {w : Spelling} {ws : List Spelling} (mem : w ∈ ws) :
    (mask ws).testBit (AtlasCohort.code w) = true := by
  induction ws with
  | nil => simp at mem
  | cons a ws ih =>
    rw [mask,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
    rcases List.mem_cons.mp mem with rfl|h
    · simp
    · simp [ih h]

private def candidates := (words false).flatMap fun w =>
  ((List.range w.length).filter fun i =>
    (mask (words true)).testBit (AtlasCohort.code (w.rotateLeft i))).map fun i => (w,i)

private theorem possible :
    candidates = [(LLLRLLRLRLRR.band.word.turns,4),(LLLRLRRLLRRLRRLR.band.word.turns,1)] :=
  by decide +kernel

/-- Exhaustive in the 886-record frontier, with the rigid spelling first.
The shift is normalized to a number in the range of indices of that word. -/
theorem mixed_iff (u v : Spelling) (i : Nat) :
    (u ∈ words false ∧ v ∈ words true ∧ i < u.length ∧ u.rotateLeft i = v) ↔
      (u = LLLRLLRLRLRR.band.word.turns ∧ i = 4 ∧ v = LLRLRLRRLLLR.band.word.turns) ∨
      (u = LLLRLRRLLRRLRRLR.band.word.turns ∧ i = 1 ∧ v = LLRLRRLLRRLRRLRL.band.word.turns) := by
  constructor
  · rintro ⟨hu,hv,hi,rfl⟩
    have hit : (u,i) ∈ candidates :=
      List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr
        ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,marked hv⟩,rfl⟩⟩
    rw [possible] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl,by decide +kernel⟩
    · exact .inr ⟨rfl,rfl,by decide +kernel⟩
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> decide +kernel

def entry (w : Spelling) (p : Nat) (v : Cell) (m : Nat) (os : List Nat) := (w,p,v,m,os)

def summary (r : Record) :=
  entry r.spelling r.period r.band.drift r.minimum (offsets (ant r.band) r.minimum)

/-- The two rotations change the least positional lag, reverse the drift
and allow positive offsets at a lower minimum. -/
theorem witnesses :
    let rigid := (group false).map summary
    let flexible := (group true).map summary
    entry LLLRLLRLRLRR.band.word.turns 368 (-2,2) 3 [] ∈ rigid ∧
    entry LLRLRLRRLLLR.band.word.turns 260 (2,-2) 2 [8,9] ∈ flexible ∧
    entry LLLRLRRLLRRLRRLR.band.word.turns 272 (2,2) 3 [] ∈ rigid ∧
    entry LLRLRRLLRRLRRLRL.band.word.turns 164 (-2,-2) 1 [1,3,6,7,10,13,15] ∈ flexible := by
  simp only [← List.contains_iff_mem]
  decide +kernel

/-- The two largest sets of positive offsets also belong to cyclically
related words. Both of these prepared paths are flexible. -/
theorem most_offsets :
    let u := LLLLLLLRLLLLLLRL.band.word.turns
    let v := LLLLLRLLLLLLRLLL.band.word.turns
    u.rotateLeft 2 = v ∧
    (combined.filter fun r => 13 ≤ (offsets (ant r.band) r.minimum).length).map
        (fun r => (r.spelling,r.period,r.band.drift,r.minimum,r.flex)) =
      [(u,1276,(-6,6),1,true),(v,9324,(16,16),1,true)] := by decide +kernel


/-- A positive left shift and its corresponding record. The bit set skips
absent words, while the filter checks the literal spelling of every hit. -/
def related (r : Record) : List (Nat × Record) :=
  (List.range r.spelling.length).flatMap fun i =>
    let v := r.spelling.rotateLeft i
    if 0 < i ∧ (mask (combined.map Record.spelling)).testBit (AtlasCohort.code v) then
      (combined.filter fun t => AtlasCohort.code t.spelling == AtlasCohort.code v && t.spelling == v).map fun t => (i,t)
    else []

theorem related_iff {r t : Record} {i : Nat} :
    (i,t) ∈ related r ↔
      0 < i ∧ i < r.spelling.length ∧ t ∈ combined ∧ t.spelling = r.spelling.rotateLeft i := by
  constructor
  · intro mem
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp mem
    dsimp only at h
    split at h
    next hi =>
      obtain ⟨u,hu,e⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨mem',eq⟩ := List.mem_filter.mp hu
      exact ⟨hi.1,List.mem_range.mp hj,mem',eq_of_beq (Bool.and_eq_true_iff.mp eq).2⟩
    next => contradiction
  · rintro ⟨p,l,mem,eq⟩
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr l,?_⟩
    dsimp only
    have mark := marked (List.mem_map_of_mem (f:=Record.spelling) mem)
    rw [eq] at mark
    rw [ite_eq_left ⟨p,mark⟩]
    exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨mem,by simp [eq]⟩,rfl⟩

def directed (rs : List Record) := rs.flatMap fun r => (related r).map fun p => (r,p)
def shifts := directed combined

/- Reduce the peak cost by computing this census in short parts. -/
private abbrev Counts := Nat × Nat × Nat × Nat × Nat × Bool
private def stats (rs : List Record) : Counts :=
  let xs := directed rs
  (xs.length,
   xs.countP (fun p => p.1.flex && p.2.2.flex),
   xs.countP (fun p => !p.1.flex && p.2.2.flex),
   xs.countP (fun p => p.1.flex && !p.2.2.flex),
   xs.countP (fun p => !p.1.flex && !p.2.2.flex),
   xs.all (fun p => p.1.period != p.2.2.period))

private def add (a b : Counts) : Counts :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2.1+b.2.2.2.1,
   a.2.2.2.2.1+b.2.2.2.2.1,a.2.2.2.2.2 && b.2.2.2.2.2)

private theorem split (xs ys : List Record) : stats (xs ++ ys) = add (stats xs) (stats ys) := by
  simp only [stats,directed,List.flatMap_append, List.length_append, List.countP_append, List.all_append, add]

private theorem at0 : stats ((combined.drop 0).take 100) = (20,17,2,1,0,true) :=
  by decide +kernel
private theorem at100 : stats ((combined.drop 100).take 100) = (26,26,0,0,0,true) :=
  by decide +kernel
private theorem at200 : stats ((combined.drop 200).take 100) = (21,21,0,0,0,true) :=
  by decide +kernel
private theorem at300 : stats ((combined.drop 300).take 100) = (21,20,0,1,0,true) :=
  by decide +kernel
private theorem at400 : stats ((combined.drop 400).take 100) = (30,30,0,0,0,true) :=
  by decide +kernel
private theorem at500 : stats ((combined.drop 500).take 100) = (24,24,0,0,0,true) :=
  by decide +kernel
private theorem at600 : stats ((combined.drop 600).take 100) = (22,22,0,0,0,true) :=
  by decide +kernel
private theorem at700 : stats ((combined.drop 700).take 100) = (23,23,0,0,0,true) :=
  by decide +kernel
private theorem at800 : stats ((combined.drop 800).take 100) = (17,17,0,0,0,true) :=
  by decide +kernel

private theorem census : stats combined = (204,200,2,2,0,true) := by
  have eq : combined =
      ((combined.drop 0).take 100) ++
      ((combined.drop 100).take 100) ++
      ((combined.drop 200).take 100) ++
      ((combined.drop 300).take 100) ++
      ((combined.drop 400).take 100) ++
      ((combined.drop 500).take 100) ++
      ((combined.drop 600).take 100) ++
      ((combined.drop 700).take 100) ++
      ((combined.drop 800).take 100) := by rfl
  rw [eq]
  simp only [split,at0,at100,at200,at300,at400,at500,at600,at700,at800]
  rfl

/-- Directed shifts, each recorded once for its source spelling and shift. -/
theorem shift_counts :
    shifts.length = 204 ∧
    shifts.countP (fun p => p.1.flex && p.2.2.flex) = 200 ∧
    shifts.countP (fun p => !p.1.flex && p.2.2.flex) = 2 ∧
    shifts.countP (fun p => p.1.flex && !p.2.2.flex) = 2 ∧
    shifts.countP (fun p => !p.1.flex && !p.2.2.flex) = 0 ∧
    shifts.all (fun p => p.1.period != p.2.2.period) = true := by
  have h := census
  simp only [stats,Prod.mk.injEq] at h
  exact h

/-- Every positive shift that stays in the roster changes the least positional lag. -/
theorem period_changes {r t : Record} (hr : r ∈ combined) (ht : t ∈ combined)
    {i : Nat} (p : 0 < i) (l : i < r.spelling.length)
    (eq : t.spelling = r.spelling.rotateLeft i) : r.period ≠ t.period := by
  have mem : (r,i,t) ∈ shifts :=
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr
      ⟨(i,t),related_iff.mpr ⟨p,l,ht,eq⟩,rfl⟩⟩
  simpa only [bne_iff_ne] using
    List.all_eq_true.mp shift_counts.2.2.2.2.2 _ mem

end AtlasFrontier.Short.Through35252.Cyclic
