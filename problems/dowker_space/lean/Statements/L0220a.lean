import dowker_space.Defs

namespace dowker_space
universe u

def L0220a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [RegularSpace X] (F : ℕ → Set X),
    (∀ n, IsClosed (F n)) →
    (⋂ n, F n) = ∅ →
    ∀ x : X, ∃ m : ℕ, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ Disjoint (closure W) (F m)

end dowker_space
