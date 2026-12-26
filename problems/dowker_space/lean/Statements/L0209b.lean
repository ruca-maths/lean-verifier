import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0209b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (F₀ F₁ : Set X) (P : Set X → Prop),
    IsClosed F₀ → IsClosed F₁ → ¬ F₀.Countable → ¬ F₁.Countable → Disjoint F₀ F₁ →
    (∀ A B : Set X, IsClosed A → IsClosed B → A ∪ B = Set.univ → P A ∨ P B) →
    ∃ K Y' : Set X, IsClosed K ∧ IsClosed Y' ∧ ¬ K.Countable ∧ P Y' ∧ Disjoint K Y'

end dowker_space
