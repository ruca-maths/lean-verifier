import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0160a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T1Space X] (E : Set X),
    (∀ e ∈ E, ∃ W : Set X, IsOpen W ∧ W ∩ E = {e}) →
    IsClosed (closure E \ E)

end dowker_space
