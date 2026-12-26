import dowker_space.Defs

namespace dowker_space

universe u

def L0077a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (F : Set X),
    IsClosed F →
    CountablyParacompactSpace F →
    (∀ K : Set X, IsClosed K → K ⊆ Fᶜ → CountablyParacompactSpace K) →
    CountablyParacompactSpace X

end dowker_space
