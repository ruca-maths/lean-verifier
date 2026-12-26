import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0151b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    ¬ (Set.univ : Set X).Countable →
    (∀ F U : Set X, IsClosed F → IsOpen U → ¬ F.Countable → F ⊆ U → Uᶜ.Countable) →
    ∀ (F U : ℕ → Set X),
      (∀ n, IsClosed (F n)) →
      (∀ n, IsOpen (U n)) →
      (∀ n, ¬ (F n).Countable) →
      (∀ n, F n ⊆ U n) →
      (⋂ n, U n).Nonempty

end dowker_space
