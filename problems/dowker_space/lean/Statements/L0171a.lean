import dowker_space.Defs
import Mathlib.Data.Nat.Pairing

namespace dowker_space
universe u

def L0171a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (A : ℕ → Set X),
    (∀ k, ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ A k = ⋂ n, G n) →
    ∃ H : ℕ → Set X, (∀ n, IsOpen (H n)) ∧ (⋂ k, A k) = ⋂ n, H n

end dowker_space
