import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0160b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T1Space X],
    (∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V.Countable) →
    (∀ D : Set X, IsClosed D → (∀ d ∈ D, ∃ W : Set X, IsOpen W ∧ W ∩ D = {d}) → D.Countable) →
    ∀ E : Set X, ¬ E.Countable →
      (∀ e ∈ E, ∃ W : Set X, IsOpen W ∧ W ∩ E = {e}) →
      ¬ (closure E \ E).Countable

end dowker_space
