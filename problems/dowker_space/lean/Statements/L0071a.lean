import dowker_space.Defs

namespace dowker_space

universe u

def L0071a.Stmt : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    Continuous f →
    IsClosedMap f →
    Function.Surjective f →
    (NormalSpace X → NormalSpace Y) ∧
    (T1Space X → T1Space Y)

end dowker_space
