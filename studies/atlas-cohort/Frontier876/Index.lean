import Frontier876.Link

/-! Retain the plans while checking the same endpoints and counts as Trail.
Each recorded pair must name a seed and a translated use of exactly the
same indexed certificate. The target times cover all hits in order. -/
namespace AtlasFrontier.Short.Through876
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.IntervalReplay
set_option autoImplicit false

abbrev Plans (w : Word) := List (List (Part w))

inductive Checked (w : Word) :
    Snapshot → Snapshot → Plans w → Nat → Nat → Nat → Nat → Nat → Prop where
  | one {a b : Snapshot} {p : List (Part w)}
      (ok : IntervalReplay.check wide w a 256 b p = true) :
      Checked w a b [p] 1 (seeded p) (hits p) (reused p) (if hits p > 0 then 1 else 0)
  | join {a b c : Snapshot} {p q : Plans w} {m n i j k l s t u v : Nat}
      (left : Checked w a b p m i j s u) (right : Checked w b c q n k l t v) :
      Checked w a c (p++q) (m+n) (i+k) (j+l) (s+t) (u+v)

variable {w : Word}

theorem Checked.trail {a b : Snapshot} {p : Plans w} {n i j k l : Nat}
    (checked : Checked w a b p n i j k l) : Trail w a b n i j k l := by
  induction checked with
  | one ok => exact Trail.interval ok
  | join _ _ left right => exact Trail.append left right

def locate (time : Nat) (ps : List (Part w)) : List (Nat × Part w) :=
  match ps with
  | [] => []
  | p :: rest => (time,p) :: locate (time+p.duration) rest

def times (plans : Plans w) : List Nat :=
  (locate 256 plans.flatten).filterMap fun (t,p) =>
    if p.hits == 1 then some t else none

def seedTimes (plans : Plans w) : List Nat :=
  (locate 256 plans.flatten).filterMap fun (t,p) =>
    if p.seeded == 1 then some t else none

def instruction (plans : Plans w) (t : Nat) : Option (Part w) :=
  let start := (t/256)*256
  let ps := plans[t/256-1]?.getD []
  ((locate start ps).find? (fun r => r.1 == t)).map Prod.snd

def Bound (plans : Plans w) (r : Translation w) : Prop :=
  ∃ x y xs, ∃ p : TurnReplay.Certificate w x y 16 xs,
    instruction plans r.earlier = some (.turnSeed p) ∧
    instruction plans r.later = some (.turnHit r.delta p) ∧ xs.length = r.sites

theorem bind_one {plans : Plans w} {r : Translation w} {x y : State}
    {xs : List TurnReplay.Entry} (p : TurnReplay.Certificate w x y 16 xs)
    (src : instruction plans r.earlier = some (.turnSeed p))
    (dst : instruction plans r.later = some (.turnHit r.delta p))
    (cells : xs.length = r.sites) : Bound plans r :=
  ⟨x,y,xs,p,src,dst,cells⟩

theorem bind_cons {plans : Plans w} {r : Translation w} {rs : List (Translation w)}
    (a : Bound plans r) (as : ∀ t ∈ rs, Bound plans t) :
    ∀ t ∈ r::rs, Bound plans t := by
  intro t ht
  rcases List.mem_cons.mp ht with h|h
  · exact h.symm ▸ a
  · exact as t h

/-- The accepted plan family itself witnesses every reported counter.
Every seed occurs as a logged source and every logged source is a seed. -/
def Indexed (l : Log) : Prop :=
  ∃ plans : Plans (ant l.track.row.band),
    Checked (ant l.track.row.band) l.track.start l.track.last plans 31
      l.track.sources l.track.hits l.track.reused l.track.active ∧
    plans.length = 31 ∧ times plans = l.blocks.map Translation.later ∧
    (seedTimes plans).length = l.track.sources ∧
    (l.blocks.map Translation.earlier).eraseDups.length = l.track.sources ∧
    (seedTimes plans).all (l.blocks.map Translation.earlier).contains = true ∧
    (l.blocks.map Translation.earlier).all (seedTimes plans).contains = true ∧
    ∀ r ∈ l.blocks, Bound plans r

theorem Indexed.sources {l : Log} (h : Indexed l) :
    (l.blocks.map Translation.earlier).eraseDups.length = l.track.sources := by
  obtain ⟨_,_,_,_,_,len,_⟩ := h
  exact len

end AtlasFrontier.Short.Through876
