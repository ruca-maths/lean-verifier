import dowker_space.Defs

namespace dowker_space

universe u

def L0076a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T1Space X],
    (∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → IsOpen (⋂ n, U n)) →
    (∀ A : Set X, A.Countable → IsClosed A) ∧
    ((∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable) → DiscreteTopology X)

end dowker_space
