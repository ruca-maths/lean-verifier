import dowker_space.Defs

namespace dowker_space
universe u

def L0224b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (Y K : ℕ → Set X),
    (∀ n, IsClosed (Y n)) →
    (∀ a b, a ≤ b → Y b ⊆ Y a) →
    (⋂ n, Y n) = ∅ →
    (∀ n, IsClosed (K n)) →
    (∀ n, K n ⊆ Y n) →
    IsClosed (⋃ n, K n)

end dowker_space
