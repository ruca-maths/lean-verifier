import dowker_space.Defs

namespace dowker_space

universe u

def L0080a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X]
    (ι : Type u) (U : ι → Set X),
    (∀ i, IsOpen (U i)) →
    Pairwise (fun i j => Disjoint (U i) (U j)) →
    (⋃ i, U i) = Set.univ →
    (∀ i, CountablyParacompactSpace (U i)) →
    CountablyParacompactSpace X

end dowker_space
