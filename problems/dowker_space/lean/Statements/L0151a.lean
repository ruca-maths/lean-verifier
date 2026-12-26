import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0151a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    (∀ F U : Set X, IsClosed F → IsOpen U → ¬ F.Countable → F ⊆ U → Uᶜ.Countable) →
    ∀ (F U : ℕ → Set X),
      (∀ n, IsClosed (F n)) →
      (∀ n, IsOpen (U n)) →
      (∀ n, ¬ (F n).Countable) →
      (∀ n, F n ⊆ U n) →
      (⋂ n, U n)ᶜ.Countable

end dowker_space
