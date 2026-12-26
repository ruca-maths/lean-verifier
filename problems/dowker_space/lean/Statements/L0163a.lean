import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0163a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (C : Set X),
    Dense C →
    C.Countable →
    (∀ D : Set X, IsClosed D → (∀ d ∈ D, ∃ W : Set X, IsOpen W ∧ W ∩ D = {d}) →
      ∃ V : X → Set X, (∀ d ∈ D, IsOpen (V d) ∧ d ∈ V d) ∧ D.PairwiseDisjoint V) →
    ∀ D : Set X, IsClosed D → (∀ d ∈ D, ∃ W : Set X, IsOpen W ∧ W ∩ D = {d}) → D.Countable

end dowker_space
