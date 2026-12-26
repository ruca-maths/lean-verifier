import dowker_space.Defs

namespace dowker_space
universe u

def L0218a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (D A : Set X),
    IsClosed D →
    (∀ d ∈ D, ∃ U : Set X, IsOpen U ∧ U ∩ D = {d}) →
    A ⊆ D →
    IsClosed A

end dowker_space
