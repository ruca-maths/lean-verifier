import NimB.Defs

set_option autoImplicit false

namespace NimB

/-- 補題 L0001（元の穴 H-0001 / `mem_K1_55`）:
`55 ∈ ℤ_≥1`、`55 ≠ 1`、`v_2(55 + 1) ≡ 1 (mod 2)` が成り立つ（したがって `55 ∈ K_1 \ {1}`）。
`K1 := { k : ℕ | 1 ≤ k ∧ v2 (k + 1) % 2 = 1 }` の定義より、
`(55 : ℕ) ∈ K1 ∧ (55 : ℕ) ≠ 1` はこれらを過不足なく表す。 -/
def L0001.Stmt : Prop :=
  (55 : ℕ) ∈ K1 ∧ (55 : ℕ) ≠ 1

end NimB
