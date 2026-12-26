import dowker_space.Defs

namespace dowker_space

universe u

def L0081a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T4Space X] [Countable X],
    CountablyParacompactSpace X

end dowker_space
