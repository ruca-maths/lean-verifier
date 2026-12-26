import dowker_space.Defs

namespace dowker_space

universe u

def L0006.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X],
    CountablyParacompactSpace X →
    ∀ G : ℕ → Set X,
      (∀ n, IsOpen (G n)) →
      (⋃ n, G n) = Set.univ →
      ∃ H : ℕ → Set X,
        (∀ n, IsOpen (H n)) ∧
        (⋃ n, H n) = Set.univ ∧
        ∀ n, closure (H n) ⊆ G n

end dowker_space
