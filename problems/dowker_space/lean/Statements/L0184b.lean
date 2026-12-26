import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0184b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    (∀ F₁ F₂ : Set X, IsClosed F₁ → IsClosed F₂ → Disjoint F₁ F₂ → F₁.Countable ∨ F₂.Countable) →
    ∀ D : Set X, (∀ A : Set X, A ⊆ D → IsClosed A) →
      ∀ D₁ D₂ : Set X, D₁ ⊆ D → D₂ ⊆ D → Disjoint D₁ D₂ → D₁.Countable ∨ D₂.Countable

end dowker_space
