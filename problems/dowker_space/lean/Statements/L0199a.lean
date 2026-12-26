import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0199a.Stmt : Prop :=
  ∀ (I : Type u) [Preorder I] [Nonempty I] (X : Type u) (S : I → Set X),
    (∀ i j : I, i ≤ j → S j ⊆ S i) →
    (∀ B : Set I, B.Countable → ∃ b : I, ∀ i ∈ B, i ≤ b) →
    ∀ A : Set X, A.Countable → Disjoint A (⋂ i, S i) →
      ∃ b : I, Disjoint A (S b)

end dowker_space
