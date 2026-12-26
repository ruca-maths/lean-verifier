import dowker_space.Defs

namespace dowker_space

universe u

def L0032.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (F : ℕ → Set X),
    (∀ n, IsClosed (F n)) →
    Antitone F →
    (⋂ n, F n) = ∅ →
    (¬ ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, F n ⊆ U n) ∧ (⋂ n, U n) = ∅) →
    ∀ N : ℕ,
      (F N).Nonempty ∧
      (¬ CountablyParacompactSpace (F N) ∨
        ¬ ∃ G : ℕ → Set X, (∀ k, IsOpen (G k)) ∧ F N = ⋂ k, G k)

end dowker_space
