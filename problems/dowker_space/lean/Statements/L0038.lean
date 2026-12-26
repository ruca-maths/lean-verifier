import dowker_space.Defs

namespace dowker_space

universe u

def L0038.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X],
    (∀ (ι : Type u) (U : ι → Set X),
      (∀ i, IsOpen (U i)) →
      (⋃ i, U i) = Set.univ →
      ∃ (β : ℕ → Type u) (W : ∀ n, β n → Set X),
        (∀ n b, IsOpen (W n b)) ∧
        (∀ n, (⋃ b, W n b) = Set.univ) ∧
        (∀ n b, ∃ i, W n b ⊆ U i) ∧
        (∀ x : X, ∃ n, Set.Finite {b : β n | x ∈ W n b})) →
    CountablyParacompactSpace X

end dowker_space
