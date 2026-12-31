module

public import Short19.VisitPhases

/-! Reading the initial tape transverse to a translating walk.
A section contains one site for each drift class visited in a period.
Its index increases by one under translation by the full displacement,
even when the two coordinates have a common factor. We use the drift
classes of Jillhewar and McNamara credited in NOTICE.md. -/
@[expose] public section
namespace AtlasFrontier.Short508.Sections
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

variable {w : Word} {s : State} {h : Plan w s} {C M i : Nat} {z k : Cell}

/-- At section i the copy index is C+i. Only keys in h.keys matter. -/
def site (h : Plan w s) (C i : Nat) (k : Cell) := shift (scale h.v (C+i)) k

theorem rebuild (idx : copyIndex h.v z = ↑(C+i)) : site h C i (driftKey h.v z) = z := by
  apply Prod.ext <;> simp [site,driftKey,shift,scale,idx]

/-- The cut clears the transient after M periods. Starting at section C,
all drift classes have reached this cut. -/
structure Ready (h : Plan w s) (C M : Nat) : Prop where
  clear : h.Clear (h.N+h.p*M)
  bound : ∀ t, h.N ≤ t → t < h.N+h.p → copyIndex h.v (pos w s t) + (M:Int) ≤ C

theorem Ready.reached (r : Ready h C M) (hk : k ∈ h.keys) (i : Nat) :
    ∃ t, h.N+h.p*M+i ≤ t ∧ pos w s t = site h C i k ∧
      copyIndex h.v (pos w s t) = ↑(C+i) ∧ driftKey h.v (pos w s t) = k := by
  obtain ⟨u,lo,hi,key⟩ := (h.mem_keys (Nat.le_refl _)).mp hk
  have b := r.bound _ lo hi
  let n := ((C+i:Nat)-copyIndex h.v (pos w s u) : Int).toNat
  have lower : M+i ≤ n := by unfold n; omega
  have mul := Nat.mul_le_mul_left h.p lower
  rw [Nat.mul_add] at mul
  have enough := Nat.le_mul_of_pos_left i h.positive
  have idx : copyIndex h.v (pos w s (u+h.p*n)) = ↑(C+i) := by
    rw [iterate h.tr n u lo,copyIndex_shift h.moves]
    unfold n
    omega
  have eq : driftKey h.v (pos w s (u+h.p*n)) = k := by
    rw [iterate h.tr n u lo,driftKey_shift h.moves,key]
  exact ⟨u+h.p*n,by omega,by rw [← eq,rebuild idx],idx,eq⟩

theorem Ready.address (r : Ready h C M) (hk : k ∈ h.keys) (i : Nat) :
    driftKey h.v (site h C i k) = k ∧ copyIndex h.v (site h C i k) = ↑(C+i) := by
  obtain ⟨_,_,e,a,b⟩ := r.reached hk i
  exact e ▸ And.intro b a

/-- For arbitrary reference tapes use the actual starting symbol. -/
theorem Ready.phases (r : Ready h C M) (hk : k ∈ h.keys) (i a : Nat) :
    a ∈ Short19.phases w (h.keys.count k) (s.symbols (site h C i k)) ↔
      Fits w s (site h C i k) a := by
  obtain ⟨t,late,e,_,key⟩ := r.reached hk i
  rw [← e,← Short19.mem_phases h r.clear (show h.N+h.p*M ≤ t by omega),key]

/-- Write one symbol per visited site of each section, retaining the
reference tape elsewhere. -/
def decorate (h : Plan w s) (C : Nat) (f : Nat → Cell → Nat) : State :=
  { s with symbols := fun z =>
    let n := copyIndex h.v z
    let k := driftKey h.v z
    if C ≤ n ∧ k ∈ h.keys then f (n-C).toNat k else s.symbols z }

theorem Ready.written (r : Ready h C M) (f : Nat → Cell → Nat)
    (hk : k ∈ h.keys) (i : Nat) :
    (decorate h C f).symbols (site h C i k) = f i k := by
  obtain ⟨key,idx⟩ := r.address hk i
  simp only [decorate,key,idx,hk,and_true,ite_eq_left (show (C:Int) ≤ ((C+i:Nat):Int) by omega),
    show (((C+i:Nat):Int)-C).toNat = i by omega]

/-- Independent choices on every section preserve the entire trajectory
exactly when each chosen symbol fits its own visits. -/
theorem Ready.decorate_iff (r : Ready h C M) (f : Nat → Cell → Nat) :
    Valid w (decorate h C f) ∧ Follows w s (decorate h C f) ↔
    ∀ i k, k ∈ h.keys → Fits w s (site h C i k) (f i k) := by
  constructor
  · rintro ⟨ok,path⟩ i k hk
    rw [← r.written f hk i]
    exact (follows_iff (s:=s) ok rfl rfl).mp path _
  intro all
  have fit (z : Cell) : Fits w s z ((decorate h C f).symbols z) := by
    simp only [decorate]
    split
    · next used =>
      let i := (copyIndex h.v z-C).toNat
      have e : site h C i (driftKey h.v z) = z := rebuild (by unfold i;omega)
      have law := all i _ used.2
      rw [e] at law
      exact law
    exact reference h.valid _
  have ok : Valid w (decorate h C f) := fun z => (fit z).1
  exact ⟨ok,(follows_iff (s:=s) ok rfl rfl).mpr fit⟩

theorem Ready.fits {p : Plan w blank} (r : Ready p C M) (hk : k ∈ p.keys) (i a : Nat) :
    Fits w blank (site p C i k) a ↔
      a < w.turns.length ∧ Agrees w (p.keys.count k) a := by
  obtain ⟨t,late,e,_,key⟩ := r.reached hk i
  rw [← e,Short19.fits_count p r.clear (show p.N+p.p*M ≤ t by omega),key]

theorem Ready.frequency (r : Ready h C M) (hk : k ∈ h.keys) (i j : Nat) :
    (∃ t, pos w s t = site h C i k ∧ rank (pos w s) (site h C i k) t = j) ↔
      j < h.keys.count k := by
  obtain ⟨t,late,e,_,key⟩ := r.reached hk i
  rw [← e,Short19.ranks h r.clear (show h.N+h.p*M ≤ t by omega),key]

private theorem lowerBound (f : Nat → Int) (n : Nat) :
    ∃ b : Nat, ∀ i < n, 0 ≤ f i + b := by
  induction n with
  | zero => exact ⟨0,fun _ i => by omega⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+(-f n).toNat,fun i hi => ?_⟩
    by_cases lt : i < n
    · have := hb i lt; omega
    rw [show i=n by omega];omega

/-- A late section always exists. A concrete path may have a much
smaller useful cut than this general construction provides. -/
theorem exists_ready (h : Plan w s) : ∃ C M, Ready h C M := by
  obtain ⟨b,hb⟩ := lowerBound (fun i => -copyIndex h.v (pos w s (h.N+i))) h.p
  let M := h.N+h.p+1
  refine ⟨b+M,M,?_,?_⟩
  · rw [Nat.mul_comm]
    exact h.clear_bound
  intro t lo hi
  have lim := hb (t-h.N) (by omega)
  rw [Nat.add_sub_of_le lo] at lim
  omega

theorem escapes (h : Plan w s) (B : Nat) :
    ∃ A, h.N ≤ A ∧ ∀ t, A ≤ t → (B:Int) ≤ copyIndex h.v (pos w s t) := by
  obtain ⟨b,hb⟩ := lowerBound (fun j => copyIndex h.v (pos w s (h.N+j))) h.p
  refine ⟨h.N+h.p*(B+b),by omega,fun t ht => ?_⟩
  have le : B+b ≤ (t-h.N)/h.p := by
    apply (Nat.le_div_iff_mul_le h.positive).mpr
    rw [Nat.mul_comm];omega
  have lim := hb (h.phase t) (h.phase_lt t)
  rw [h.index_at (by omega)]
  omega

/-- Compare initial symbols along a translated walk on two boards.
Eventual agreement at lag p*d is equivalent to eventual agreement
across all visited sites in each section at offset d. -/
theorem Ready.compare (r : Ready h C M) (a b : State) (d : Nat) :
    (∃ A, ∀ t, A ≤ t → a.symbols (pos w s (t+h.p*d)) = b.symbols (pos w s t)) ↔
      ∃ Q, ∀ i, Q ≤ i → ∀ k ∈ h.keys,
        a.symbols (site h C (i+d) k) = b.symbols (site h C i k) := by
  have next {t i : Nat} {k : Cell} (ht : h.N ≤ t) (idx : copyIndex h.v (pos w s t) = ↑(C+i))
      (key : driftKey h.v (pos w s t) = k) :
      pos w s (t+h.p*d) = site h C (i+d) k := by
    have after : copyIndex h.v (pos w s (t+h.p*d)) = ↑(C+(i+d)) := by
      rw [iterate h.tr d t ht,copyIndex_shift h.moves,idx]
      omega
    have same : driftKey h.v (pos w s (t+h.p*d)) = k := by
      rw [iterate h.tr d t ht,driftKey_shift h.moves,key]
    rw [← same,rebuild after]
  constructor
  · rintro ⟨A,same⟩
    refine ⟨A,fun i hi k hk => ?_⟩
    obtain ⟨t,late,e,idx,key⟩ := r.reached hk i
    rw [← next (t:=t) (by omega) idx key,← e]
    exact same _ (by omega)
  rintro ⟨Q,same⟩
  obtain ⟨A,lo,high⟩ := escapes h (C+Q)
  refine ⟨A,fun t late => ?_⟩
  have limit := high t late
  let i := (copyIndex h.v (pos w s t) - C).toNat
  have idx : copyIndex h.v (pos w s t) = ↑(C+i) := by unfold i;omega
  have hk : driftKey h.v (pos w s t) ∈ h.keys :=
    (h.mem_keys (K:=t) (by omega)).mpr ⟨t,Nat.le_refl _,by have := h.positive;omega,rfl⟩
  have test := same i (by unfold i;omega) _ hk
  rw [← next (t:=t) (by omega) idx rfl,rebuild idx] at test
  exact test

/-- On one board this gives a criterion for each initial phase period. -/
theorem Ready.period (r : Ready h C M) (board : State) (d : Nat) :
    h.InitialPeriod board d ↔
      ∃ Q, ∀ i, Q ≤ i → ∀ k ∈ h.keys,
        board.symbols (site h C (i+d) k) = board.symbols (site h C i k) :=
  r.compare board board d

/-- Compare observations on two different boards. Zero lag is allowed
here, so identical tails can be distinguished from shifted tails. -/
def Aligned (w : Word) (a b : State) (q : Nat) (v : Cell) : Prop :=
  ∃ A, ∀ t, A ≤ t → pos w a (t+q) = shift v (pos w b t) ∧
    dir w a (t+q) = dir w b t ∧ old w a (t+q) = old w b t

/-- For any two compatible tapes, positions determine all possible
alignments and the corresponding sections settle the readings exactly. -/
theorem Ready.aligned (r : Ready h C M) {a b : State}
    (va : Valid w a) (pa : Follows w s a) (vb : Valid w b) (pb : Follows w s b)
    (q : Nat) (v : Cell) :
    Aligned w a b q v ↔
      ∃ d, q = h.p*d ∧ v = scale h.v d ∧ ∃ Q, ∀ i, Q ≤ i → ∀ k ∈ h.keys,
        a.symbols (site h C (i+d) k) = b.symbols (site h C i k) := by
  have reads (t : Nat) (late : h.N+h.p*M ≤ t) (d : Nat) :
      old w a (t+h.p*d) = old w b t ↔
        a.symbols (pos w s (t+h.p*d)) = b.symbols (pos w s t) := by
    rw [read_rank va pa.2,read_rank vb pb.2,h.rank_blocks r.clear late]
    exact ⟨Plan.cancel_phase (va _) (vb _) _,fun e => by rw [e]⟩
  constructor
  · rintro ⟨A,agree⟩
    have tr : Translates w s A q v := by
      intro t ht
      have e := (agree t ht).1
      rw [pa.2,pb.2] at e
      exact e
    obtain ⟨d,rfl,rfl⟩ : ∃ d, q = h.p*d ∧ v = scale h.v d := by
      by_cases posq : 0 < q
      · obtain ⟨d,_,eq,move⟩ := h.multiples posq tr
        exact ⟨d,eq,move⟩
      have e := tr A (Nat.le_refl _)
      rw [show q = 0 by omega,Nat.add_zero] at e
      refine ⟨0,by omega,?_⟩
      have x := congrArg Prod.fst e
      have y := congrArg Prod.snd e
      simp only [shift] at x y
      apply Prod.ext <;> simp [scale] <;> omega
    refine ⟨d,rfl,rfl,(r.compare _ _ _).mp ?_⟩
    exact ⟨max A (h.N+h.p*M+1),fun t late =>
      (reads t (by omega) d).mp (agree t (by omega)).2.2⟩
  rintro ⟨d,rfl,rfl,same⟩
  obtain ⟨A,e⟩ := (r.compare _ _ _).mpr same
  refine ⟨max A (h.N+h.p*M+1),fun t late => ?_⟩
  rw [pa.2,pb.2,headings pa,headings pb]
  exact ⟨iterate h.tr d t (by omega),moved_heading (iterate h.tr d) (by omega),
    (reads t (by omega) d).mpr (e t (by omega))⟩

end AtlasFrontier.Short508.Sections
