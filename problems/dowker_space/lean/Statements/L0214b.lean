import dowker_space.Defs
import Mathlib.Data.Finset.Basic

namespace dowker_space
universe u

def L0214b.Stmt : Prop :=
  ∀ (X : Type u) (F O K : ℕ → Set X) (U : ℕ → ℕ → Set X),
    (∀ m, F m ⊆ O m) →
    (∀ n m, F m ∩ K n ⊆ U n m) →
    ∀ m, F m ⊆ O m \ ⋃ n ∈ Finset.range m, (K n \ U n m)

end dowker_space
