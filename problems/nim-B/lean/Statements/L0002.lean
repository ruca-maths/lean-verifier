import NimB.Defs

set_option autoImplicit false

namespace NimB

def L0002.Stmt : Prop :=
  ∀ (k N0 T0 : ℕ),
    1 ≤ k →
    k ≤ N0 →
    1 ≤ T0 →
    (∀ i : ℕ, i < k → label k (N0 - k + i + T0) = label k (N0 - k + i)) →
    (∀ n : ℕ, N0 - k ≤ n → label k (n + T0) = label k n) ∧
    (∀ n : ℕ, N0 - k ≤ n → win k (n + T0) = win k n)

end NimB
