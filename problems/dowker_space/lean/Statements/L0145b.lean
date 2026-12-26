import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0145b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    IsOpen {x : X | ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V.Countable} ∧
      ∀ x, (∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V.Countable) →
        ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W.Countable ∧
          W ⊆ {y : X | ∃ V : Set X, IsOpen V ∧ y ∈ V ∧ V.Countable}

end dowker_space
