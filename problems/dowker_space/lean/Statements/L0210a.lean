import dowker_space.Defs

namespace dowker_space
universe u

def L0210a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (V K Y' : Set X),
    IsOpen V → IsClosed K → IsClosed Y' → K ⊆ V → Y' ⊆ V → Disjoint K Y' →
    ∃ W V' : Set X, IsOpen W ∧ IsOpen V' ∧ W ⊆ V ∧ V' ⊆ V ∧
      K ⊆ W ∧ Y' ⊆ V' ∧ Disjoint (closure W) (closure V')

end dowker_space
