import dowker_space.Defs

namespace dowker_space
universe u

def L0182a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (E : Set X),
    IsOpen E → IsClosed (closure E \ E)

end dowker_space
