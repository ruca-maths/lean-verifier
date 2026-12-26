import dowker_space.Defs

namespace dowker_space
universe u

def L0179a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (K : Set X) (F : ℕ → Set X),
    (∀ E : ℕ → Set X, (∀ n, IsClosed (E n)) → (∀ n, E (n + 1) ⊆ E n) →
      (∀ n, (K ∩ E n).Nonempty) → (K ∩ ⋂ n, E n).Nonempty) →
    (∀ n, IsClosed (F n)) → (∀ n, F (n + 1) ⊆ F n) → (⋂ n, F n) = ∅ →
    ∃ N : ℕ, Disjoint K (F N)

end dowker_space
