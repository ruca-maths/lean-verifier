import dowker_space.Defs
import Mathlib.Topology.Compactness.Compact

namespace dowker_space
universe u

def L0215a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (ι : Type u) (C : Set X) (K : ι → Set X),
    IsCompact C →
    LocallyFinite K →
    {i : ι | (C ∩ K i).Nonempty}.Finite

end dowker_space
