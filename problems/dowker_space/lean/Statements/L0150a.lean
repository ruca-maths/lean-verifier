import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0150a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T1Space X],
    (∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V.Countable) →
    ∀ A : Set X, A.Countable →
      ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ A = ⋂ n, G n

end dowker_space
