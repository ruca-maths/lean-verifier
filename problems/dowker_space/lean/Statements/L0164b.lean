import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.LocallyFinite

namespace dowker_space
universe u

def L0164b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (F : Set X),
    IsClosed F → CountablyParacompactSpace X → CountablyParacompactSpace F

end dowker_space
