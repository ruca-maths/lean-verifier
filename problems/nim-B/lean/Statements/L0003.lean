import NimB.Defs

set_option autoImplicit false

namespace NimB

def L0003.Stmt : Prop :=
  ∀ (f : ℕ → Bool) (M T0 : ℕ),
    0 < T0 →
    (∀ n : ℕ, M ≤ n → f (n + T0) = f n) →
    (∃ n0 : ℕ, ∃ r : ℕ, 0 < r ∧ f n0 ≠ f (n0 + r * T0)) →
    ¬ IsPurelyPeriodic f

end NimB
