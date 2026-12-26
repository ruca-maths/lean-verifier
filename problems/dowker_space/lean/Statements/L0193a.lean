import dowker_space.Defs
import Mathlib.Topology.Compactness.Compact

namespace dowker_space
universe u

def L0193a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (F : Set X),
    IsCompact F →
    (∀ x ∈ F, ∃ K : Set X, IsCompact K ∧ IsClopen K ∧ x ∈ K) →
    ∃ K : Set X, IsCompact K ∧ IsClopen K ∧ F ⊆ K

end dowker_space
