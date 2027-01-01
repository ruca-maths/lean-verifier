import NimD.Defs
import NimD.Statements.L0004a2
import NimD.Statements.L0006
import NimD.Statements.L0008

set_option autoImplicit false

namespace NimD

/-- Omega_v(k) := { X ∈ {0, 1}^k | ∀ j ∈ {1, ..., k}, v_2(j) ≤ v → X(j) = 1 - (v_2(j) mod 2) }. -/
def L0011.InOmega (k v : ℕ) (X : Fin k → Bool) : Prop :=
  ∀ j : Fin k,
    padicValNat 2 (j.val + 1) ≤ v →
    (X j = true ↔ padicValNat 2 (j.val + 1) % 2 = 0)

noncomputable def L0011.Stmt : Prop :=
  ∀ (k : ℕ) (hk : 9 ≤ k),
    let B : ℕ := (3 * k + 5) / 4
    let v : ℕ := padicValNat 2 B
    let mIdx : Fin k := ⟨(k + 1) / 2 - 1, by omega⟩
    k % 32 = 9 →
    v % 2 = 0 →
    -- (1) S_0 ∈ Omega_v(k)
    L0011.InOmega k v (L0006.S0 k) ∧
    -- (2) ∀ X ∈ Omega_v(k), X(m) = 1 ∧ F_D(X)(m) = 0 ∧ R_1(X) ∈ Omega_v(k)
    (∀ X : Fin k → Bool,
      L0011.InOmega k v X →
      X mIdx = true ∧
      L0004a2.FD k X mIdx = false ∧
      L0011.InOmega k v (L0004a2.FE k (L0004a2.FD k X))) ∧
    -- (3) D-run length sequence existence and behavior
    (∃ (Z : ℕ → (Fin k → Bool)) (rk : ℕ → ℕ),
      L0008.IsRunSeq k hk Z rk) ∧
    (∀ (Z : ℕ → (Fin k → Bool)) (rk : ℕ → ℕ),
      L0008.IsRunSeq k hk Z rk →
      (∀ t : ℕ, L0011.InOmega k v (Z t) ∧ rk t = 1) ∧
      minPreperiod rk = 0 ∧
      minPeriod rk = 1)

end NimD
