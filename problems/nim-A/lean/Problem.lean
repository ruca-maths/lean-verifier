import NimA.Defs

namespace NimA

/-- SPEC: 主張（問題 A）。
すべての k ∈ K_1 \ {1} に対し、前周期 P ∈ ℤ_{≥0} と周期 T ∈ ℤ_{≥1} が存在し、
- すべての n ≥ P で W_k(n + T) = W_k(n)
- ある n ≥ P で W_k(n) = 1
が成り立つ。 -/
def MainStatement : Prop :=
  ∀ k : ℕ, k ∈ K1 \ ({1} : Set ℕ) →
    ∃ P : ℕ, ∃ T : ℕ, 1 ≤ T ∧
      (∀ n : ℕ, n ≥ P → W k (n + T) = W k n) ∧
      (∃ n : ℕ, n ≥ P ∧ W k n = 1)

end NimA
