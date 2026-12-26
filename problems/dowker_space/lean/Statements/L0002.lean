import dowker_space.Defs

namespace dowker_space

universe u

def L0002_stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (Y : Set X),
    IsClosed Y →
      (CountablyParacompactSpace X → CountablyParacompactSpace (Subtype Y)) ∧
      (NormalSpace X → NormalSpace (Subtype Y)) ∧
      (T4Space X → T4Space (Subtype Y))

end dowker_space
