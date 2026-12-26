import dowker_space.Defs

namespace dowker_space
universe u

def L0173a.Stmt : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (A : Set Y),
    Continuous f →
    (∃ G : ℕ → Set Y, (∀ n, IsOpen (G n)) ∧ A = ⋂ n, G n) →
    ∃ H : ℕ → Set X, (∀ n, IsOpen (H n)) ∧ f ⁻¹' A = ⋂ n, H n

end dowker_space
