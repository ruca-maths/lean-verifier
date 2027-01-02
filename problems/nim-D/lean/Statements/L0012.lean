import NimD.Defs
import NimD.Statements.L0004a2
import NimD.Statements.L0006

set_option autoImplicit false

namespace NimD

/-- `r ≥ 2` および `q ≥ 1` から、`m := 2^(2r) * q` と `k := 2 * m - 1` について `m - 1 < k` が成り立つ。 -/
theorem L0012.m_sub_one_lt (r q : ℕ) (hr : 2 ≤ r) (hq : 1 ≤ q) :
    2 ^ (2 * r) * q - 1 < 2 * (2 ^ (2 * r) * q) - 1 := by
  have hpow : 16 ≤ 2 ^ (2 * r) :=
    Nat.le_trans (by decide : 16 ≤ 2 ^ 4)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hm : 1 ≤ 2 ^ (2 * r) * q :=
    Nat.le_trans (by decide : 1 ≤ 16 * 1) (Nat.mul_le_mul hpow hq)
  omega

/-- Ω_1 := L0006.InI。 -/
abbrev L0012.InOmega1 (k : ℕ) (S : Fin k → Bool) : Prop :=
  L0006.InI k S

/-- Ω_1^+ := { S ∈ Ω_1 : S(m) = 1 }（1-indexed の第 m 成分は 0-indexed の `m - 1`）。 -/
def L0012.InOmega1Plus (k m : ℕ) (S : Fin k → Bool) : Prop :=
  L0006.InI k S ∧ ∃ h : m - 1 < k, S ⟨m - 1, h⟩ = true

/-- L0012 の主張。 -/
noncomputable def L0012.Stmt : Prop :=
  ∀ (r p q s : ℕ),
    2 ≤ r →
    2 ≤ p → p % 2 = 0 →
    1 ≤ q → q % 2 = 1 →
    s % 2 = 1 → (s % 16 = 1 ∨ s % 16 = 3) →
    (2 ^ (2 * r + 1) - 3) * q + 1 = 2 ^ (2 * p - 1) * s →
    let m : ℕ := 2 ^ (2 * r) * q
    let k : ℕ := 2 * m - 1
    let T0Val : ℕ := (p + 1) * (k + 1) + p
    -- (1) k ∈ K_1 であり、v_2(k + 1) = 2r + 1 ≥ 5（奇数）
    (k ∈ K1 ∧
      padicValNat 2 (k + 1) = 2 * r + 1 ∧
      5 ≤ padicValNat 2 (k + 1) ∧
      padicValNat 2 (k + 1) % 2 = 1) ∧
    -- (2) S_0 ∈ Ω_1^+
    L0012.InOmega1Plus k m (L0006.S0 k) ∧
    -- (3) 任意の S ∈ Ω_1^+ に対し、0 ≤ j ≤ p - 1 で F_D^j(S)(m) = 1、F_D^p(S)(m) = 0、かつ F_E(F_D^p(S)) ∈ Ω_1^+
    (∀ S : Fin k → Bool,
      L0012.InOmega1Plus k m S →
        (∀ j : ℕ, j ≤ p - 1 →
          ∃ h : m - 1 < k, ((L0004a2.FD k)^[j] S) ⟨m - 1, h⟩ = true) ∧
        (∃ h : m - 1 < k, ((L0004a2.FD k)^[p] S) ⟨m - 1, h⟩ = false) ∧
        L0012.InOmega1Plus k m (L0004a2.FE k ((L0004a2.FD k)^[p] S))) ∧
    -- (4) 1-位置列 n_i の階差、純周期性、P_0(k)、T_0(k)、N(k)
    ((∀ n : ℕ → ℕ,
        StrictMono n →
        n 0 = 0 →
        (∀ x : ℕ, W k x = true ↔ ∃ i : ℕ, n i = x) →
        ∀ i : ℕ,
          (i % (p + 1) ≤ p - 1 → n (i + 1) - n i = k + 2) ∧
          (i % (p + 1) = p → n (i + 1) - n i = k + 1)) ∧
      IsPeriodFrom (W k) 0 T0Val ∧
      P0 k = 0 ∧
      T0 k = T0Val ∧
      L0006.N k = p + 1)

end NimD
