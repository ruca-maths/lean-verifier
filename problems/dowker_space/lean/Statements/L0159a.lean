import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0159a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T1Space X],
    (∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V.Countable) →
    ∀ y : X, ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ ({y} : Set X) = ⋂ n, G n

end dowker_space
