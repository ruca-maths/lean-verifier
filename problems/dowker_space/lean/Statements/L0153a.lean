import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0153a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (ι : Type u) (K : ι → Set X),
    (⋃ i, K i) = Set.univ →
    (∀ i, (K i).Countable) →
    ∀ F : Set X, ¬ F.Countable → ¬ {i : ι | (F ∩ K i).Nonempty}.Countable

end dowker_space
