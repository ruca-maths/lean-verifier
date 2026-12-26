import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0184a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (D S : Set X),
    S.Countable → Dense S →
    (∃ U : X → Set X, (∀ d ∈ D, IsOpen (U d) ∧ d ∈ U d) ∧
      (∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → Disjoint (U d₁) (U d₂))) →
    D.Countable

end dowker_space
