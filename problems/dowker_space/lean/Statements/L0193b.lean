import dowker_space.Defs

namespace dowker_space
universe u

def L0193b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (U K A B : Set X),
    IsOpen U → IsClopen K → A ⊆ U → B ⊆ U →
    (¬ ∃ V₁ V₂ : Set X, IsOpen V₁ ∧ IsOpen V₂ ∧ V₁ ⊆ U ∧ V₂ ⊆ U ∧ A ⊆ V₁ ∧ B ⊆ V₂ ∧ Disjoint V₁ V₂) →
    (∃ W₁ W₂ : Set X, IsOpen W₁ ∧ IsOpen W₂ ∧ W₁ ⊆ U ∧ W₂ ⊆ U ∧ A \ K ⊆ W₁ ∧ B \ K ⊆ W₂ ∧ Disjoint W₁ W₂) →
    ¬ ∃ V₁ V₂ : Set X, IsOpen V₁ ∧ IsOpen V₂ ∧ V₁ ⊆ K ∩ U ∧ V₂ ⊆ K ∩ U ∧
      A ∩ K ⊆ V₁ ∧ B ∩ K ⊆ V₂ ∧ Disjoint V₁ V₂

end dowker_space
