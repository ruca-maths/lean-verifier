import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0219a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    (∀ F G : Set X, IsClosed F → IsClosed G → Disjoint F G → F.Countable ∨ G.Countable) →
    ∀ (S W : Set X), IsClosed S → ¬ S.Countable → IsOpen W → S ⊆ W → Wᶜ.Countable

end dowker_space
