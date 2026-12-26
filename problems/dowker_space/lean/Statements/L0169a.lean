import dowker_space.Defs

namespace dowker_space
universe u

def L0169a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [RegularSpace X] (U : Set X),
    IsOpen U →
    ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U

end dowker_space
