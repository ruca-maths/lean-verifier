import dowker_space.Defs
import Mathlib.Data.Finset.Basic

namespace dowker_space
universe u

def L0170a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T1Space X] (s : Finset X),
    IsClosed (s : Set X)

end dowker_space
