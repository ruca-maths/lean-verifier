import dowker_space.Defs
import Mathlib.Data.Finset.Basic

namespace dowker_space
universe u

def L0214a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (O K : ℕ → Set X) (U : ℕ → ℕ → Set X),
    (∀ m, IsOpen (O m)) →
    (∀ n, IsClosed (K n)) →
    (∀ n m, IsOpen (U n m)) →
    ∀ m, IsOpen (O m \ ⋃ n ∈ Finset.range m, (K n \ U n m))

end dowker_space
