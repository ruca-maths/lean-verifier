import dowker_space.Defs

namespace dowker_space

universe u

def L0036.Stmt : Prop :=
  (∀ {X : Type u} [TopologicalSpace X] [NormalSpace X]
      (K : ℕ → Set X),
      (∀ m, IsClosed (K m)) →
      (⋃ m, K m) = Set.univ →
      (∀ m, CountablyParacompactSpace (K m)) →
      CountablyParacompactSpace X) ∧
  (∀ {X : Type u} [TopologicalSpace X] [NormalSpace X]
      {ι : Type u} (K : ι → Set X),
      (∀ i, IsClosed (K i)) →
      (⋃ i, K i) = Set.univ →
      LocallyFinite K →
      (∀ i, CountablyParacompactSpace (K i)) →
      CountablyParacompactSpace X)

end dowker_space
