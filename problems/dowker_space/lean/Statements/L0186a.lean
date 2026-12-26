import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0186a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (F : Set X),
    IsClosed F →
    (∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
      ∃ J : Set ι, J.Countable ∧ (⋃ i ∈ J, U i) = Set.univ) →
    ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → F ⊆ (⋃ i, U i) →
      ∃ J : Set ι, J.Countable ∧ F ⊆ (⋃ i ∈ J, U i)

end dowker_space
