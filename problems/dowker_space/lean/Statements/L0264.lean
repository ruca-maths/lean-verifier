import dowker_space.Defs

namespace dowker_space

universe u

def L0264.Stmt : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] (Y₁ Y₂ : Set Y),
    NormalSpace Y →
    IsClosed Y₁ →
    IsClosed Y₂ →
    Y₁ ∪ Y₂ = Set.univ →
    CountablyParacompactSpace (Subtype Y₁) →
    CountablyParacompactSpace (Subtype Y₂) →
    CountablyParacompactSpace Y

end dowker_space
