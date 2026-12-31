import GainForty.Records

/-! A fixed horizon can discard records dominated by later records.
Certify all horizons by testing just zero and the instant after each
listed departure. Count points, allowing completely artificial lists
in the competing summaries. -/
namespace AtlasFrontier.GainForty.Records
open TurmiteInterop
set_option autoImplicit false

variable {p : Nat → Cell} {limit n m k : Nat} {cut : Int} {xs : Log} {zs ys : List Cell}

def nw (u v : Cell) : Bool := decide (u.1 ≤ v.1 ∧ v.2 ≤ u.2)

def Answer (zs : List Cell) (a : Cell) := ∃ z ∈ zs, z.1 ≤ a.1 ∧ a.2 ≤ z.2

/-- Require correctness only for this particular prefix length. -/
def Fixed (p : Nat → Cell) (n : Nat) (cut : Int) (zs : List Cell) :=
  ∀ a : Cell, a.1 ≤ cut → (Hits p n a ↔ Answer zs a)

def points (xs : Log) (n : Nat) : List Cell :=
  (xs.filter (fun e => decide (e.1 < n))).map Prod.snd

def skyline (zs : List Cell) :=
  zs.filter (fun z => zs.all fun y => decide (y.1 ≤ z.1 → z.2 ≤ y.2 → y=z))

def profile (xs : Log) (n : Nat) := skyline (points xs n)

def test (cut : Int) (k : Nat) (zs : List Cell) : Bool :=
  let front := skyline zs
  decide (front.length ≤ k ∧ front.Nodup) &&
    (front.all fun z => decide (z.1 ≤ cut)) &&
    (zs.all fun z => front.any fun y => nw y z)

def anchors (xs : Log) := 0 :: xs.map (fun e => e.1+1)

def check (cut : Int) (k : Nat) (xs : Log) :=
  (anchors xs).all fun n => test cut k (points xs n)

private theorem member {z : Cell} :
    z ∈ skyline zs ↔ z ∈ zs ∧ (∀ y ∈ zs, y.1 ≤ z.1 → z.2 ≤ y.2 → y=z) := by
  simp only [skyline,List.mem_filter,List.all_eq_true,decide_eq_true_eq]

theorem earlier (xs : Log) (n : Nat) :
    ∃ m ∈ anchors xs, m ≤ n ∧ ∀ e ∈ xs, (e.1 < n ↔ e.1 < m) := by
  induction xs with
  | nil => exact ⟨0,by simp [anchors],by omega,by simp⟩
  | cons a xs ih =>
    obtain ⟨m,mem,le,h⟩ := ih
    have sub : m ∈ anchors (a::xs) := by
      simp only [anchors,List.map_cons,List.mem_cons] at mem ⊢
      exact mem.imp_right Or.inr
    by_cases large : m ≤ a.1 ∧ a.1 < n
    · refine ⟨a.1+1,by simp [anchors],by omega,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|hs
      · omega
      have := h e hs
      omega
    refine ⟨m,sub,le,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|hs
    · omega
    exact h e hs

theorem points_congr (same : ∀ e ∈ xs, (e.1 < n ↔ e.1 < m)) :
    points xs n = points xs m := by
  unfold points
  congr 1
  apply List.filter_congr
  intro e he
  simp [same e he]

theorem check.at_prefix (h : check cut k xs = true) (n : Nat) :
    test cut k (points xs n) = true := by
  obtain ⟨m,mem,_,same⟩ := earlier xs n
  rw [points_congr same]
  exact List.all_eq_true.mp h m mem

theorem check.fixed (h : check cut k xs = true) (exactLog : Exact p limit cut xs)
    (le : n ≤ limit) : Fixed p n cut (profile xs n) := by
  intro a left
  rw [exactLog n le a left]
  have covered := (Bool.and_eq_true_iff.mp (check.at_prefix h n)).2
  constructor
  · rintro ⟨e,mem,lt,x,y⟩
    have atN : e.2 ∈ points xs n :=
      List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨mem,decide_eq_true lt⟩,rfl⟩
    obtain ⟨b,hb,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered _ atN)
    obtain ⟨u,v⟩ := of_decide_eq_true yes
    exact ⟨b,hb,by omega,by omega⟩
  rintro ⟨z,hz,x,y⟩
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp (member.mp hz).1
  obtain ⟨mem,lt⟩ := List.mem_filter.mp me
  exact ⟨e,mem,of_decide_eq_true lt,x,y⟩

/-- The profile is a minimum list for the fixed horizon. -/
theorem check.forced (h : check cut k xs = true) (exactLog : Exact p limit cut xs)
    (le : n ≤ limit) (other : Fixed p n cut ys) :
    profile xs n ⊆ ys ∧ (profile xs n).length ≤ ys.length ∧ (profile xs n).length ≤ k := by
  obtain ⟨bound,left⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (check.at_prefix h n)).1
  obtain ⟨width,nd⟩ := of_decide_eq_true bound
  have eq := check.fixed h exactLog le
  have sub : profile xs n ⊆ ys := by
    intro z hz
    have hx : z.1 ≤ cut := of_decide_eq_true (List.all_eq_true.mp left z hz)
    have own := (eq z hx).mpr ⟨z,hz,by omega,by omega⟩
    obtain ⟨y,hy,x,v⟩ := (other z hx).mp own
    have back := (other y (by omega)).mpr ⟨y,hy,by omega,by omega⟩
    obtain ⟨u,hu,d,b⟩ := (eq y (by omega)).mp back
    have same := (member.mp hz).2 u (member.mp hu).1 (by omega) (by omega)
    subst u
    have : y=z := Prod.ext (by omega) (by omega)
    exact this ▸ hy
  exact ⟨sub,nd.length_le_of_subset sub,width⟩

end AtlasFrontier.GainForty.Records
