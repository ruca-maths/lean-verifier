import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.LocallyFinite

namespace dowker_space
universe u

def L0164c.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (A B : Set X),
    IsClopen A → IsClopen B → Disjoint A B → A ∪ B = Set.univ →
    CountablyParacompactSpace A → CountablyParacompactSpace B →
    CountablyParacompactSpace X

end dowker_space
