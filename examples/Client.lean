module

public import TurmiteInterop.Seeds
public import TurmiteInterop.PrefixRecovery

/-! This file also builds in a separate Lake project depending only on the library. -/
@[expose] public section
namespace Client
open TurmiteInterop

def rl : Word := ⟨[.right, .left], by decide⟩
def start := seed rl (3,-5) .south [((3,-5), ⟨1, by decide⟩)]

example : old rl start 0 = 1 ∧ pos rl start 1 = (4,-5) := ⟨rfl, rfl⟩

/-- A proof about the positional trace suffices for the machine's richer trace. -/
theorem transfer {p : Nat} {v : Cell} (hp : 0 < p) (hv : v ≠ (0,0))
    (h : ∃ N, Translates rl start N p v) :
    Observed (machine rl 1) (encode start 1) p (point v) :=
  (fixed_period_iff rfl valid_seed painted_seed hp hv).mp h

/-- A result proved on the finite-control side can travel the other way. -/
theorem back {p : Nat} (h : LeastLag (ObsPeriod (machine rl 1) (encode start 1)) p) :
    LeastLag (PosPeriod rl start) p :=
  (least_period_iff rfl valid_seed painted_seed p).mpr h

/-- For arbitrary finite paint the competing starts may have any head. -/
example {H X A : Type} {m : SingleSite.Rule H X A} {c : SingleSite.Config H X A}
    (bg : X → A) (n : Nat)
    (inj : Function.Injective (SingleSite.step m)) (onto : Function.Surjective (SingleSite.step m))
    (two : ∀ a : A, ∃ b, b ≠ a) (paint : ∃ xs : List X, ∀ x, x ∉ xs → c.tape x = bg x) :
    SingleSite.RecoversIn m (fun b => ∃ xs : List X, ∀ x, x ∉ xs → b x = bg x) c n ↔
      SingleSite.Covered m c n :=
  SingleSite.prefix_recovery_in inj onto two (SingleSite.stable_finite bg) paint

end Client
