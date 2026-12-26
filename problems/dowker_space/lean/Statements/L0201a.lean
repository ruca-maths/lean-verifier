import dowker_space.Defs

namespace dowker_space
universe u

def L0201a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (S : Set X) (F G : ℕ → Set X) (H : ℕ → ℕ → Set X),
    (∀ k, IsOpen (G k)) → (∀ k, S ⊆ G k) → (⋂ k, closure (G k)) = S →
    (∀ n, Disjoint (F n) (closure (G n))) →
    (∀ n k, IsOpen (H n k)) → (∀ k n, H (n + 1) k ⊆ H n k) →
    (∀ n k, F n \ G k ⊆ H n k) →
    (∀ k, (⋂ n, H n k \ G k) = ∅) →
    ∃ O : ℕ → Set X, (∀ n, IsOpen (O n)) ∧ (∀ n, F n ⊆ O n) ∧ (⋂ n, O n) = ∅

end dowker_space
