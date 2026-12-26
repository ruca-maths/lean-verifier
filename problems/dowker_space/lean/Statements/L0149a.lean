import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0149a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [RegularSpace X],
    (∀ (F U : Set X), IsClosed F → IsOpen U → ¬ F.Countable → F ⊆ U → Uᶜ.Countable) →
    (∃ x : X, ∀ V : Set X, IsOpen V → x ∈ V → ¬ V.Countable) →
    ∀ (ι : Type u) (U : ι → Set X),
      (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
      ∃ J : Set ι, J.Countable ∧ (⋃ i ∈ J, U i) = Set.univ

end dowker_space
