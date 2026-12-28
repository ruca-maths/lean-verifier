import NimD.Defs

set_option autoImplicit false

namespace NimD

def L0003.Stmt : Prop :=
  ∃ K0 : ℕ, 2 ≤ K0 ∧
    ∀ k : ℕ, k ∈ K1 → K0 ≤ k →
      ∃ pk : ℕ,
        ∀ n1 n2 : ℕ,
          pk ≤ n1 →
          n1 < n2 →
          W k n1 = true →
          W k n2 = true →
          (∀ t : ℕ, n1 < t → t < n2 → W k t = false) →
          (n2 - n1 = k + 1 ∨ n2 - n1 = k + 2)

end NimD
