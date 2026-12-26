import dowker_space.Defs
import Mathlib.Topology.Separation.Basic

namespace dowker_space
universe u

def L0162b.Stmt : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] (f : X → Y),
    Continuous f → ∀ (A : Set X) (x a : X) (W : Set Y),
      x ∈ closure A → x ∉ A → a ∈ A → IsOpen W → f a ∈ W →
      (∀ b ∈ A, f b ∈ W → b = a) → f x ≠ f a

end dowker_space
