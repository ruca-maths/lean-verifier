import Defs

namespace NimD

/-- 主決定命題（問題 D1-a: 多項式上界、SPEC §問題 D1、AMB-01〜AMB-03 反映）。
`∃ C, d ∈ ℤ≥1, ∀ k ∈ K_1, T_0(k) ≤ C * k^d`。 -/
def MainStatement : Prop :=
  ∃ C d : ℕ, 0 < C ∧ 0 < d ∧ ∀ k ∈ K1, T0 k ≤ C * k ^ d

end NimD
