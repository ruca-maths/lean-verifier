import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0145c.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    (Set.univ : Set X).Nonempty →
      (∀ S : Set X, S.Nonempty → ∃ x ∈ S, ∃ U : Set X, IsOpen U ∧ U ∩ S = {x}) →
        {x : X | ∀ V : Set X, IsOpen V → x ∈ V → ¬ V.Countable} ≠ Set.univ

end dowker_space
