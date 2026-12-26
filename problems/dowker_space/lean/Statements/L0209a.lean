import dowker_space.Defs

namespace dowker_space
universe u

def L0209a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (A B : Set X) (F : ℕ → Set X),
    IsClosed A → IsClosed B → A ∪ B = Set.univ →
    (∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ (∀ n, F n ∩ A ⊆ V n) ∧ (⋂ n, V n ∩ A) = ∅) →
    (∃ W : ℕ → Set X, (∀ n, IsOpen (W n)) ∧ (∀ n, F n ∩ B ⊆ W n) ∧ (⋂ n, W n ∩ B) = ∅) →
    ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ (∀ n, F n ⊆ G n) ∧ (⋂ n, G n) = ∅

end dowker_space
