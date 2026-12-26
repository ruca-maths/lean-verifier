import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0159b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (C : Set X),
    Dense C → C.Countable → {x : X | IsOpen ({x} : Set X)}.Countable

end dowker_space
