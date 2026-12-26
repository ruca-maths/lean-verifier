import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Compactness.Compact

namespace dowker_space
universe u

def L0162a.Stmt : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    IsClosedMap f → ∀ A : Set X, ¬ IsClosed (f '' A) → ∃ x : X, x ∈ closure A ∧ x ∉ A

end dowker_space
