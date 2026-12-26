import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0159f.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T1Space X] (D D₁ D₂ : Set X),
    IsClosed D →
    (∀ d ∈ D, ∃ W, IsOpen W ∧ W ∩ D = {d}) →
    D₁ ⊆ D →
    D₂ ⊆ D →
    Disjoint D₁ D₂ →
    IsClosed D₁ ∧ IsClosed D₂

end dowker_space
