import dowker_space.Defs

namespace dowker_space
universe u

def L0216a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (K S : Set X),
    IsClopen K →
    closure S ∩ K = closure (S ∩ K)

end dowker_space
