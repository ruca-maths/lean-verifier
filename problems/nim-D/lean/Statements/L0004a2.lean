import NimD.Defs

set_option autoImplicit false

namespace NimD

def L0004a2.FDVal (k : ℕ) (S : Fin k → Bool) (n : ℕ) : Bool :=
  if h0 : n = 0 then false
  else
    let m := (k + 1) / 2
    if n = k then true
    else if n = m - 1 then false
    else if n % 2 = 1 then
      let idx := m + (n + 1) / 2
      if h : idx - 1 < k then !(S ⟨idx - 1, h⟩) else false
    else
      !(L0004a2.FDVal k S (n / 2))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)

def L0004a2.FEVal (k : ℕ) (S : Fin k → Bool) (n : ℕ) : Bool :=
  if h0 : n = 0 then false
  else if n % 2 = 1 then true
  else
    let idx := (k + 1) / 2 + n / 2
    if h : idx - 1 < k then
      (!(L0004a2.FEVal k S (n / 2))) && (!(S ⟨idx - 1, h⟩))
    else false
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)

def L0004a2.FD (k : ℕ) (S : Fin k → Bool) : Fin k → Bool :=
  fun idx => L0004a2.FDVal k S (idx.val + 1)

def L0004a2.FE (k : ℕ) (S : Fin k → Bool) : Fin k → Bool :=
  fun idx => L0004a2.FEVal k S (idx.val + 1)

noncomputable def L0004a2.Stmt : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k), k % 2 = 1 →
  ∀ pk : ℕ,
    (∀ a b : ℕ,
      pk ≤ a → a < b →
      W k a = true → W k b = true →
      (∀ t : ℕ, a < t → t < b → W k t = false) →
      (b - a = k + 1 ∨ b - a = k + 2)) →
    ∃ n : ℕ → ℕ,
      StrictMono n ∧
      (∀ x : ℕ, W k x = true ↔ ∃ i : ℕ, n i = x) ∧
      let S : ℕ → (Fin k → Bool) :=
        fun i idx => decide (L k (n i + (idx.val + 1)) = Label.single (idx.val + 1))
      (∀ i : ℕ, pk ≤ n i →
        (S i ⟨(k + 1) / 2 - 1, by omega⟩ = true →
          n (i + 1) - n i = k + 2 ∧ S (i + 1) = L0004a2.FD k (S i)) ∧
        (S i ⟨(k + 1) / 2 - 1, by omega⟩ = false →
          n (i + 1) - n i = k + 1 ∧ S (i + 1) = L0004a2.FE k (S i))) ∧
      (∃ p t : ℕ, 0 < t ∧ IsPeriodFrom S p t) ∧
      ((Finset.Ico (P0 k) (P0 k + T0 k)).filter (fun x : ℕ => W k x = true)).card ≤ minPeriod S

end NimD
