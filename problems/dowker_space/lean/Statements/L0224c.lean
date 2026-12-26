import dowker_space.Defs

namespace dowker_space
universe u

def L0224c.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (K W : ℕ → Set X),
    (∀ n, IsOpen (W n)) →
    (∀ n, K n ⊆ W n) →
    (∀ m n, m ≠ n → Disjoint (W m) (W n)) →
    IsClosed (⋃ n, K n) →
    LocallyFinite K

end dowker_space
