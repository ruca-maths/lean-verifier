import NimD.Defs

set_option autoImplicit false

namespace NimD

def L0007.Stmt : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ →
    let k : ℕ := 2 ^ (2 * ℓ + 1) - 1
    k ∈ K1 ∧
    P0 k = 0 ∧
    T0 k = (ℓ + 1) * (k + 1) + 1 ∧
    ((Finset.Ico (P0 k) (P0 k + T0 k)).filter (fun n => W k n = true)).card = ℓ + 1

end NimD
