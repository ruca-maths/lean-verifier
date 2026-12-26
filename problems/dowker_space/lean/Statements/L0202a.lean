import dowker_space.Defs

namespace dowker_space
universe u

def L0202a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (K : Set X) (S : ℕ → Set X),
    (∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → (∀ n, F (n + 1) ⊆ F n) →
      (∀ n, (K ∩ F n).Nonempty) → (K ∩ ⋂ n, F n).Nonempty) →
    (∀ n, IsClosed (S n)) → (∀ n, S (n + 1) ⊆ S n) →
    (∀ n, (K ∩ S n).Nonempty) →
    (K ∩ ⋂ n, S n).Nonempty

end dowker_space
