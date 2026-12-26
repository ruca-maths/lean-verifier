import dowker_space.Defs

namespace dowker_space
universe u

def L0196a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] {ι : Type u} (K : ι → Set X),
    (∀ i, IsClopen (K i)) →
    LocallyFinite K →
    IsClopen (⋃ i, K i)

end dowker_space
