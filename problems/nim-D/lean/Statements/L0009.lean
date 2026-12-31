import NimD.Defs
import NimD.Statements.L0004a2
import NimD.Statements.L0006
import NimD.Statements.L0008

set_option autoImplicit false

namespace NimD

def L0009.Stmt : Prop :=
  ∀ (k : ℕ) (hk : 17 ≤ k),
    k % 32 = 17 →
    (∃ (Z : ℕ → (Fin k → Bool)) (rk : ℕ → ℕ),
      L0008.IsRunSeq k (by omega) Z rk) ∧
    (∀ (Z : ℕ → (Fin k → Bool)) (rk : ℕ → ℕ),
      L0008.IsRunSeq k (by omega) Z rk →
      ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t → rk t = 2)

end NimD
