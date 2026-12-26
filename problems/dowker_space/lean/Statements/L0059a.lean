import dowker_space.Defs

namespace dowker_space

universe u

def L0059a.Stmt : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    Continuous f →
    IsClosedMap f →
    Function.Surjective f →
    (∀ y : Y, IsCompact (f ⁻¹' {y})) →
    (CountablyParacompactSpace X ↔ CountablyParacompactSpace Y)

end dowker_space
