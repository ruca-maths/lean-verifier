import dowker_space.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Maps.Basic

namespace dowker_space

universe u

/-- L-0062(a1): 閉連続全射 f : X → Y は T₁ 空間性および正規空間性（NormalSpace）を保存する。 -/
def L0062a1.Stmt : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [NormalSpace X] (f : X → Y),
    Continuous f → IsClosedMap f → Function.Surjective f →
    T1Space Y ∧ NormalSpace Y

end dowker_space
