import dowker_space.Defs

namespace dowker_space

universe u

def L0068a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X]
    (F : ℕ → Set X) (N : ℕ),
    (∀ n, IsClosed (F n)) →
    Antitone F →
    (⋂ n, F n) = ∅ →
    CountablyParacompactSpace (F N) →
    ∃ W : ℕ → Set X,
      (∀ n, IsOpen (W n)) ∧
      Antitone W ∧
      (∀ n, F n ⊆ W n) ∧
      (⋂ n, closure (W n)) = ∅

end dowker_space
