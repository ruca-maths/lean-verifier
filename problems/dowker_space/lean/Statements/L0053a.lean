import dowker_space.Defs

namespace dowker_space

universe u

def L0053a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    CountablyParacompactSpace X ↔
      ∀ F : ℕ → Set X,
        (∀ n, IsClosed (F n)) →
        Antitone F →
        (⋂ n, F n) = ∅ →
        ∃ U : ℕ → Set X,
          (∀ n, IsOpen (U n)) ∧
          (∀ n, F n ⊆ U n) ∧
          (⋂ n, closure (U n)) = ∅

end dowker_space
