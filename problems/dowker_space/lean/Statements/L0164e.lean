import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.LocallyFinite

namespace dowker_space
universe u

def L0164e.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X],
    CountablyParacompactSpace X

end dowker_space
