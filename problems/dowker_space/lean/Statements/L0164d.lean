import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.LocallyFinite

namespace dowker_space
universe u

def L0164d.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (W : Set X),
    IsDowkerSpace X → IsClopen W → CountablyParacompactSpace W →
    IsDowkerSpace (Wᶜ : Set X)

end dowker_space
