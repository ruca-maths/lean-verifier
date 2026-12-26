import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0211a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (IsClosedDowker : Set X → Prop),
    (∃ Y : Set X, IsClosedDowker Y ∧
      (∀ F₁ F₂ : Set X, F₁ ⊆ Y → F₂ ⊆ Y → IsClosed F₁ → IsClosed F₂ → Disjoint F₁ F₂ →
        F₁.Countable ∨ F₂.Countable)) ∨
    (∀ Y : Set X, IsClosedDowker Y →
      ∃ F₁ F₂ : Set X, F₁ ⊆ Y ∧ F₂ ⊆ Y ∧ IsClosed F₁ ∧ IsClosed F₂ ∧ Disjoint F₁ F₂ ∧
        ¬ F₁.Countable ∧ ¬ F₂.Countable)

end dowker_space
