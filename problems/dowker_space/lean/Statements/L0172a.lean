import dowker_space.Defs

namespace dowker_space
universe u

def L0172a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (A B : Set X),
    (∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ A = ⋃ n, F n) →
    (∃ G : ℕ → Set X, (∀ n, IsClosed (G n)) ∧ B = ⋃ n, G n) →
    ∃ H : ℕ → Set X, (∀ n, IsClosed (H n)) ∧ (A ∪ B) = ⋃ n, H n

end dowker_space
