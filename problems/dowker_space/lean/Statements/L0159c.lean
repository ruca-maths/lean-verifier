import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0159c.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    (∀ F U : Set X, IsClosed F → IsOpen U → ¬ F.Countable → F ⊆ U → Uᶜ.Countable) →
    ∀ F₁ F₂ : Set X, IsClosed F₁ → IsClosed F₂ → Disjoint F₁ F₂ → F₁.Countable ∨ F₂.Countable

end dowker_space
