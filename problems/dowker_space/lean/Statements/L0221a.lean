import dowker_space.Defs

namespace dowker_space
universe u

def L0221a.Stmt : Prop :=
  ∀ (X : Type u) (ι : Type u) (W : ι → Set X),
    (∀ i, (W i).Nonempty) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    Function.Injective W

end dowker_space
