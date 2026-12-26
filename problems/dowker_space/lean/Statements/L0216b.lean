import dowker_space.Defs

namespace dowker_space
universe u

def L0216b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (K S : Set X),
    IsClopen K →
    interior S ∩ K = interior (S ∩ K)

end dowker_space
