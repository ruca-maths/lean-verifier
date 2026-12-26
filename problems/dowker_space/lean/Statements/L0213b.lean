import dowker_space.Defs

namespace dowker_space
universe u

def L0213b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (K : Set X),
    IsClopen K →
    CountablyParacompactSpace K →
    CountablyParacompactSpace (Kᶜ : Set X) →
    CountablyParacompactSpace X

end dowker_space
