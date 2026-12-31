import NimD.Defs
import NimD.Statements.L0004a2
import NimD.Statements.L0006

set_option autoImplicit false

namespace NimD

def L0008.IsFirstZero (k : ℕ) (hk : 9 ≤ k) (s : Fin k → Bool) (r : ℕ) : Prop :=
  r ≤ (k - 1) / 2 ∧
  (∀ u : ℕ, u < r → ((L0004a2.FD k)^[u] s) ⟨(k + 1) / 2 - 1, by omega⟩ = true) ∧
  ((L0004a2.FD k)^[r] s) ⟨(k + 1) / 2 - 1, by omega⟩ = false

def L0008.IsRunSeq (k : ℕ) (hk : 9 ≤ k) (Z : ℕ → (Fin k → Bool)) (rk : ℕ → ℕ) : Prop :=
  Z 0 = L0006.S0 k ∧
  (∀ t : ℕ, L0008.IsFirstZero k hk (Z t) (rk t)) ∧
  (∀ t : ℕ, Z (t + 1) = L0004a2.FE k ((L0004a2.FD k)^[rk t] (Z t)))

noncomputable def L0008.Stmt : Prop :=
  ∀ (k : ℕ) (hk : 9 ≤ k), k % 8 = 1 →
    ∃ (Z : ℕ → (Fin k → Bool)) (rk : ℕ → ℕ),
      L0008.IsRunSeq k hk Z rk ∧
      (∃ p t : ℕ, 0 < t ∧ IsPeriodFrom rk p t) ∧
      0 < minPeriod rk ∧
      minPeriod rk ≤ L0006.N k ∧
      L0006.N k ≤
        (Finset.Ico (minPreperiod rk) (minPreperiod rk + minPeriod rk)).sum (fun t => rk t + 1) ∧
      (Finset.Ico (minPreperiod rk) (minPreperiod rk + minPeriod rk)).sum (fun t => rk t + 1) ≤
        ((k + 1) / 2) * minPeriod rk

end NimD
