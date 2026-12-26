import dowker_space.Defs

namespace dowker_space

universe u

def L0073a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (r : X → A),
    Continuous r →
    (∀ a : A, r a.val = a) →
    (NormalSpace X → NormalSpace A) ∧
    (CountablyParacompactSpace X → CountablyParacompactSpace A)

end dowker_space
