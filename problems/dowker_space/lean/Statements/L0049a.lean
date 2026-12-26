import dowker_space.Defs

namespace dowker_space

universe u

def L0049a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T1Space X],
    (∀ D : Set X, IsClosed D → DiscreteTopology D → D.Countable) →
    ∀ (ι : Type u) (A : ι → Set X),
      (∀ i, (A i).Nonempty) → LocallyFinite A → Countable ι

end dowker_space
