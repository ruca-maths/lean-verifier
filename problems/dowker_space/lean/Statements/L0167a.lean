import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0167a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (U A B G : Set X),
    IsOpen U → A ⊆ U → B ⊆ U →
      closure A ∩ U = A → closure B ∩ U = B →
        Disjoint A B → IsOpen G → closure A ∩ closure B ⊆ G →
          ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ V ⊆ U ∧ W ⊆ U ∧
            A \ G ⊆ V ∧ B \ G ⊆ W ∧ Disjoint V W

end dowker_space
