import dowker_space.Defs
import Mathlib.Topology.Compactness.Compact

namespace dowker_space
universe u

def L0168a.Stmt : Prop :=
  ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] (x : K) (D : Set K),
    x ∉ D →
    D.Infinite →
    (∀ y : K, y ≠ x → y ∉ D → ∃ U, IsOpen U ∧ y ∈ U ∧ Disjoint U D) →
    (∀ d ∈ D, ∃ U, IsOpen U ∧ U ∩ D = {d}) →
    x ∈ closure D

end dowker_space
