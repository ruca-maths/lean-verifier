import NimD.Defs

set_option autoImplicit false

namespace NimD

def L0002.Stmt : Prop :=
  T0 1 = 1 ∧ ∀ k : ℕ, 5 ≤ k → k % 8 = 5 → T0 k = 2 * k + 3

end NimD
