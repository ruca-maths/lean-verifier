import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0145a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    IsClosed {x : X | ∀ V : Set X, IsOpen V → x ∈ V → ¬ V.Countable}

end dowker_space
