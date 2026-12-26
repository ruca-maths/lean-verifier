import dowker_space.Defs

namespace dowker_space
universe u

def L0224a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (Y K : ℕ → Set X),
    (∀ n, IsClosed (Y n)) →
    (∀ a b, a ≤ b → Y b ⊆ Y a) →
    (∀ n, IsClosed (K n)) →
    (∀ n, K n ⊆ Y n) →
    closure (⋃ n, K n) \ (⋃ n, K n) ⊆ ⋂ n, Y n

end dowker_space
