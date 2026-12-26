import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0183a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    (∀ F U : Set X, IsClosed F → IsOpen U → ¬ F.Countable → F ⊆ U → Uᶜ.Countable) →
    ∀ (E U : Set X), IsOpen E → IsOpen U →
      ¬ (closure E \ E).Countable → (closure E \ E) ⊆ U →
      (closure E \ U).Countable

end dowker_space
