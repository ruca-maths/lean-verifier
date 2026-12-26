import dowker_space.Defs
import Mathlib.Topology.Compactness.Compact

namespace dowker_space
universe u

def L0178a.Stmt : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    IsClosedMap f → (∀ y : Y, IsCompact (f ⁻¹' {y})) →
    (∀ E : ℕ → Set Y, (∀ n, IsClosed (E n)) → (∀ n, E (n + 1) ⊆ E n) →
      (∀ n, (E n).Nonempty) → (⋂ n, E n).Nonempty) →
    ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → (∀ n, F (n + 1) ⊆ F n) →
      (∀ n, (F n).Nonempty) → (⋂ n, F n).Nonempty

end dowker_space
