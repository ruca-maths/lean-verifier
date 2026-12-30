import NimD.Defs

set_option autoImplicit false

namespace NimD

def L0005.FDVal (k : ℕ) (S : Fin k → Bool) (n : ℕ) : Bool :=
  if h0 : n = 0 then false
  else
    let m := (k + 1) / 2
    if n = k then true
    else if n = m - 1 then false
    else if n % 2 = 1 then
      let idx := m + (n + 1) / 2
      if h : idx - 1 < k then !(S ⟨idx - 1, h⟩) else false
    else
      !(L0005.FDVal k S (n / 2))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)

def L0005.FEVal (k : ℕ) (S : Fin k → Bool) (n : ℕ) : Bool :=
  if h0 : n = 0 then false
  else if n % 2 = 1 then true
  else
    let idx := (k + 1) / 2 + n / 2
    if h : idx - 1 < k then
      (!(L0005.FEVal k S (n / 2))) && (!(S ⟨idx - 1, h⟩))
    else false
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)

def L0005.FD (k : ℕ) (S : Fin k → Bool) : Fin k → Bool :=
  fun idx => L0005.FDVal k S (idx.val + 1)

def L0005.FE (k : ℕ) (S : Fin k → Bool) : Fin k → Bool :=
  fun idx => L0005.FEVal k S (idx.val + 1)

def L0005.R (k r : ℕ) (S : Fin k → Bool) : Fin k → Bool :=
  L0005.FE k ((L0005.FD k)^[r] S)

def L0005.Ik (k : ℕ) (S : Fin k → Bool) : Prop :=
  (∀ idx : Fin k, (idx.val + 1) % 2 = 1 → S idx = true) ∧
  (∀ idx : Fin k, (idx.val + 1) % 4 = 2 → S idx = false)

def L0005.Uk (k : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun idx : Fin k => (idx.val + 1) % 4 = 0 ∧ (k + 1) / 2 ≤ idx.val + 1)

def L0005.dU (k : ℕ) (S S' : Fin k → Bool) : ℕ :=
  ((L0005.Uk k).filter (fun idx => S idx ≠ S' idx)).card

def L0005.Stmt : Prop :=
  ∀ k : ℕ, 9 ≤ k → k % 8 = 1 →
  ∀ r : ℕ, r ≤ (k - 1) / 2 →
  ∀ S S' : Fin k → Bool,
    L0005.Ik k S → L0005.Ik k S' →
    L0005.dU k (L0005.R k r S) (L0005.R k r S') ≤ L0005.dU k S S'

end NimD
