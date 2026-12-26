import dowker_space.Defs

namespace dowker_space
universe u

def L0194a.Stmt : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (T : Set Y),
    IsClosedMap f →
    ∀ F : Set X, IsClosed F → IsClosed (f '' (F ∩ f ⁻¹' T)) ∨ (IsClosed T → IsClosed (f '' (F ∩ f ⁻¹' T)))

end dowker_space
