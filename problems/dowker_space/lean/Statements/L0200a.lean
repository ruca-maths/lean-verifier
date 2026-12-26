import dowker_space.Defs

namespace dowker_space
universe u

def L0200a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (F W : ℕ → Set X) (O : ℕ → ℕ → Set X),
    (∀ n, IsOpen (W n)) → (∀ n, W (n + 1) ⊆ W n) → (⋂ n, W n) = ∅ →
    (∀ n k, IsOpen (O n k)) →
    (∀ k n, O (n + 1) k ⊆ O n k) →
    (∀ n k, F n \ W k ⊆ O n k) →
    (∀ k, (⋂ n, O n k \ W k) = ∅) →
    ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ (∀ n, F n ⊆ G n) ∧ (⋂ n, G n) = ∅

end dowker_space
