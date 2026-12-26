import dowker_space.Defs
import Mathlib.Topology.Compactness.Compact

namespace dowker_space
universe u

def L0162c.Stmt : Prop :=
  ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] (F : ℕ → Set K),
    (∀ n, IsClosed (F n)) → Antitone F → (∀ n, (F n).Nonempty) → (⋂ n, F n).Nonempty

end dowker_space
