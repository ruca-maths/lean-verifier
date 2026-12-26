import dowker_space.Defs

namespace dowker_space

universe u

def L0023.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X],
    (∀ F : Set X, IsClosed F → ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ F = ⋂ n, G n) →
    CountablyParacompactSpace X

end dowker_space
