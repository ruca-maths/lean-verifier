import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0165a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (Y : Set X),
    IsClosed Y →
    (∀ D : Set X, IsClosed D → (∀ x ∈ D, ∃ U : Set X, IsOpen U ∧ U ∩ D = {x}) → D.Countable) →
    ∀ D : Set X, D ⊆ Y → IsClosed D →
      (∀ x ∈ D, ∃ U : Set X, IsOpen U ∧ U ∩ D = {x}) → D.Countable

end dowker_space
