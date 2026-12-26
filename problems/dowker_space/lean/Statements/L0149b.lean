import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0149b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X],
    (∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V.Countable) →
    ∀ K : Set X, IsClosed K → K.Countable →
      ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ (closure V).Countable

end dowker_space
