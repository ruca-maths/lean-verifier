import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0166a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [RegularSpace X],
    (∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V.Countable) →
    ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ F : Set X, IsClosed F ∧ F.Countable ∧ F ∈ nhds x ∧ F ⊆ U

end dowker_space
