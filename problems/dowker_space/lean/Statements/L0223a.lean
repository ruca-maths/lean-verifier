import dowker_space.Defs

namespace dowker_space
universe u

def L0223a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (P : Set X → Prop),
    (∀ A B : Set X, IsClosed A → IsClosed B → A ∪ B = Set.univ → P A → P B → P Set.univ) →
    ¬ P Set.univ →
    ∀ Y : Set X,
      (∃ G : Set X, IsOpen G ∧ Y ⊆ G ∧ ¬ P Gᶜ) ∨
      (∀ G : Set X, IsOpen G → Y ⊆ G → ¬ P (closure G))

end dowker_space
