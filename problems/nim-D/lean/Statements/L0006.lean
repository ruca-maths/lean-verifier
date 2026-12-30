import NimD.Defs
import NimD.Statements.L0004a2

set_option autoImplicit false

namespace NimD

def L0006.InI (k : ℕ) (S : Fin k → Bool) : Prop :=
  (∀ j : Fin k, (j.val + 1) % 2 = 1 → S j = true) ∧
  (∀ j : Fin k, (j.val + 1) % 4 = 2 → S j = false)

def L0006.S0 (k : ℕ) : Fin k → Bool :=
  fun j => decide (L k (j.val + 1) = Label.single (j.val + 1))

noncomputable def L0006.N (k : ℕ) : ℕ :=
  ((Finset.Ico (P0 k) (P0 k + T0 k)).filter (fun x : ℕ => W k x = true)).card

noncomputable def L0006.ESteps (k : ℕ) (hk : 3 ≤ k) (S : ℕ → (Fin k → Bool)) : ℕ :=
  ((Finset.Ico (minPreperiod S) (minPreperiod S + minPeriod S)).filter
    (fun i : ℕ => S i ⟨(k + 1) / 2 - 1, by omega⟩ = false)).card

noncomputable def L0006.Stmt : Prop :=
  (∀ (k : ℕ) (hk : 9 ≤ k), k % 8 = 1 →
    (∀ S : Fin k → Bool, L0006.InI k (L0004a2.FE k S)) ∧
    L0006.InI k (L0006.S0 k) ∧
    (∀ S : Fin k → Bool, L0006.InI k S →
      ∃ r : ℕ, r ≤ (k - 1) / 2 ∧
        (∀ t : ℕ, t < r →
          ((L0004a2.FD k)^[t] S) ⟨(k + 1) / 2 - 1, by omega⟩ = true) ∧
        ((L0004a2.FD k)^[r] S) ⟨(k + 1) / 2 - 1, by omega⟩ = false)) ∧
  (∀ (k : ℕ), 3 ≤ k → k % 2 = 1 →
    ∀ a b : ℕ,
      0 ≤ a → a < b →
      W k a = true → W k b = true →
      (∀ t : ℕ, a < t → t < b → W k t = false) →
      (b - a = k + 1 ∨ b - a = k + 2)) ∧
  (∀ (k : ℕ) (hk : 9 ≤ k), k % 8 = 1 →
    ∃ n : ℕ → ℕ,
      StrictMono n ∧
      (∀ x : ℕ, W k x = true ↔ ∃ i : ℕ, n i = x) ∧
      let S : ℕ → (Fin k → Bool) :=
        fun i idx => decide (L k (n i + (idx.val + 1)) = Label.single (idx.val + 1))
      (∀ i : ℕ,
        (S i ⟨(k + 1) / 2 - 1, by omega⟩ = true →
          n (i + 1) - n i = k + 2 ∧ S (i + 1) = L0004a2.FD k (S i)) ∧
        (S i ⟨(k + 1) / 2 - 1, by omega⟩ = false →
          n (i + 1) - n i = k + 1 ∧ S (i + 1) = L0004a2.FE k (S i))) ∧
      (∃ p t : ℕ, 0 < t ∧ IsPeriodFrom S p t) ∧
      1 ≤ L0006.ESteps k (by omega) S ∧
      L0006.N k ≤ minPeriod S ∧
      minPeriod S ≤ ((k + 1) / 2) * L0006.ESteps k (by omega) S)

end NimD
