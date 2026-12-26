import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0164a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    (∀ D : Set X, IsClosed D → (∀ d ∈ D, ∃ W : Set X, IsOpen W ∧ W ∩ D = {d}) →
      ∃ V : X → Set X, (∀ d ∈ D, IsOpen (V d) ∧ d ∈ V d) ∧ D.PairwiseDisjoint V) →
    ∀ F : Set X, IsClosed F →
    ∀ D : Set F, IsClosed D → (∀ d ∈ D, ∃ W : Set F, IsOpen W ∧ W ∩ D = {d}) →
      ∃ V : F → Set F, (∀ d ∈ D, IsOpen (V d) ∧ d ∈ V d) ∧ D.PairwiseDisjoint V

end dowker_space
