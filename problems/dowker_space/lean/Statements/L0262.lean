import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space

universe u

def L0262.Stmt : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y],
    IsDowkerSpace Y →
    (∀ A B : Set Y, IsClosed A → IsClosed B → Disjoint A B → A.Countable ∨ B.Countable) →
    (∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ U.Countable) ∧
    (let Z : Set Y := Set.univ;
      IsClosed Z ∧
      IsDowkerSpace Z ∧
      ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧ U.Countable)

end dowker_space
