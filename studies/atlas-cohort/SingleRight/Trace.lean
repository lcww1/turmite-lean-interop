import SingleRight.Certificate

/-! The two complementary phase strings of §4, Lemma 2, in Gajardo,
Lutfalla and Rao, *Ants on the highway*. We use k for the number of
left turns, so their even exponent 2r becomes k. These are old phases
in chronological order. No comparison of the unused tape is asserted. -/
namespace AtlasFrontier.SingleRight
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Op
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

/-- Concatenate the lists obtained by adding 0 through n−1 to every entry. -/
def rounds (v : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => rounds v n ++ v.map (· + n)

theorem rounds_size (v : List Nat) (n : Nat) : (rounds v n).length = n*v.length := by
  induction n with
  | zero => simp [rounds]
  | succ n ih => simp [rounds,ih,Nat.succ_mul]

theorem lap_reads {k : Nat} (p : Pose) (a : Paint) (n : Nat)
    (ok : ∀ z ∈ square p, a z + n ≤ k) :
    reads k (start p a) (4*n) = rounds ((square p).map a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have bound : ∀ z ∈ square p, a z + n ≤ k := fun z hz => by have := ok z hz; omega
    have ready : ∀ z ∈ square p, add a (square p) n z < k := by
      intro z hz
      rw [add,ite_eq_left hz]
      exact ok z hz
    rw [Nat.mul_succ,reads_add,(laps _ _ _ bound).1,ih bound,
        (lap _ _ ready).2.2,rounds,List.map_map]
    exact congrArg (_ ++ ·) (List.map_congr_left fun z hz => ite_eq_left hz)

abbrev Chunk := Aff × List Aff

def chunk (s : Config) : Op → Chunk
  | .spin n => (n,(square s.pose).map s.tape)
  | _ => (one,[s.tape s.pose.z])

def traceCode : Config → Code → List Chunk
  | _, [] => []
  | s, a::xs => chunk s a :: traceCode (a.go s) xs

def expand (u : Nat) (c : Chunk) : List Nat :=
  rounds (c.2.map (·.val u)) (c.1.val u)

private theorem one_read {s : Config} {k : Aff} {a : Op} (ok : a.guard k s = true) (u : Nat) :
    reads (k.val u) (s.atN u) (a.ticks.val u) = expand u (chunk s a) := by
  cases a with
  | spin n =>
    simp only [chunk,expand,List.map_map,Function.comp_def,ticks,Aff.product,Config.atN]
    exact lap_reads s.pose (fun z => (s.tape z).val u) (n.val u)
      (fun z hz => by simpa using Aff.bound (List.all_eq_true.mp ok z hz) u)
  | l | r => simp only [reads,ticks,chunk,expand,val_one]; rfl

theorem trace_sound {s : Config} {k : Aff} {xs : Code} (ok : safe k s xs = true) (u : Nat) :
    reads (k.val u) (s.atN u) ((duration xs).val u) =
      (traceCode s xs).flatMap (expand u) := by
  induction xs generalizing s with
  | nil => simp [reads,duration,traceCode]
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    rw [duration,Aff.sum,reads_add,one_read ha,(Op.sound ha u).1,ih hb,traceCode,List.flatMap_cons]

/-- The published almost-highway phase string in our exponent convention. -/
def piece (k i : Nat) :=
  rounds [0,0,0,0] k ++ [k] ++ rounds [i,0,0,0] (k-i) ++ [k] ++
  rounds [i+1,i-1,i,0] (k-i-1) ++ [k,k,k-i,k]

theorem piece_size (k i : Nat) (hi : i < k) : (piece k i).length = 12*k-8*i+2 := by
  simp [piece,rounds_size]
  omega

/-- Rotate to the first fresh four-cell square, three moves past E.
The first piece's third square occurs zero times. -/
def aligned := finish gate [r,l,r]
def pair : Code :=
  [spin K,r,spin one,r,r,r,l,r,
   spin K,r,spin ⟨2,1⟩,r,spin ⟨1,1⟩,r,r,l,r]

private def solo (x : Aff) : Chunk := (one,[x])
private def fresh : Chunk := (K,[zero,zero,zero,zero])

private theorem signature : traceCode aligned pair =
    [fresh,solo K,(one,[⟨2,1⟩,zero,zero,zero]),solo K,solo K,solo K,solo one,solo K,
     fresh,solo K,(⟨2,1⟩,[one,zero,zero,zero]),solo K,(⟨1,1⟩,[⟨2,0⟩,zero,one,zero]),
     solo K,solo K,solo ⟨2,1⟩,solo K] := by decide +kernel

theorem phase_word (u : Nat) :
    reads (u+3) (track (u+3) (entry (u+3)+3)) (period (u+3)) =
      piece (u+3) (u+2) ++ piece (u+3) 1 := by
  have a := during (xs := [r,l,r]) (a := 3) (t := 0) (by decide +kernel) (by decide +kernel) u
  rw [Nat.zero_mul,Nat.add_zero] at a
  have h := trace_sound (s := aligned) (xs := pair) (k := K) (by decide +kernel) u
  rw [signature,k_val,show duration pair = ⟨52,16⟩ by decide +kernel] at h
  have p : period (u+3) = (Aff.mk 52 16).val u := by simp only [period,Aff.val]; omega
  rw [a,p]
  refine h.trans ?_
  have e : u+3-(u+2) = 1 := by omega
  simp only [piece,e,List.flatMap_cons,List.flatMap_nil,fresh,solo,expand,
    List.map_cons,List.map_nil,k_val,val_zero,val_one,
    show (Aff.mk 2 1).val u = u+2 by simp [Aff.val,Nat.add_comm],
    show (Aff.mk 1 1).val u = u+1 by simp [Aff.val,Nat.add_comm],
    show (Aff.mk 2 0).val u = 2 by simp [Aff.val],
    show u+3-1 = u+2 by omega,show u+2-1 = u+1 by omega,
    List.append_assoc]
  rfl

end AtlasFrontier.SingleRight

namespace AtlasFrontier.SingleRight
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
attribute [local irreducible] orbit

def phases (k t p : Nat) : List Nat :=
  (List.range p).map (fun j => (track k (t+j)).read)

/-- The exact phase word at every aligned period boundary, including
both parities of k. The program computes the first word from blank.
The rectangle supplies all later copies. -/
theorem trace (k : Nat) (hk : 3 ≤ k) (n : Nat) :
    phases k (entry k+3+period k*n) (period k) =
      piece k (k-1) ++ piece k 1 := by
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at h
  subst k
  induction n with
  | zero =>
    simpa only [reads,track,run_orbit,phases,Nat.mul_zero,Nat.add_zero,show u+3-1 = u+2 by omega] using phase_word u
  | succ n ih =>
    refine Eq.trans ?_ ih
    apply List.map_congr_left
    intro j _
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm _ (period (u+3)) j]
    exact congrArg Reading.symbol ((rectangle u).readings _ (by omega))

end AtlasFrontier.SingleRight
