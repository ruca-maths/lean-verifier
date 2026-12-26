import dowker_space.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic

namespace dowker_space

universe u

def L0059b1.Stmt : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y), Continuous f → IsClosedMap f → Function.Surjective f →
    (∀ y : Y, IsCompact (f ⁻¹' {y})) →
    CountablyParacompactSpace Y →
    CountablyParacompactSpace X

end dowker_space
