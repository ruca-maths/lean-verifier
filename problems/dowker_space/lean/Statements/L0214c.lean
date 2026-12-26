import dowker_space.Defs
import Mathlib.Data.Finset.Basic

namespace dowker_space
universe u

def L0214c.Stmt : Prop :=
  ∀ (X : Type u) (X_lim : Set X) (O K : ℕ → Set X) (U : ℕ → ℕ → Set X),
    (X_lim ∪ ⋃ n, K n) = Set.univ →
    (⋂ m, O m ∩ X_lim) = ∅ →
    (∀ n a b, a ≤ b → U n b ⊆ U n a) →
    (∀ n, (⋂ m, U n m) = ∅) →
    (⋂ m, (O m \ ⋃ n ∈ Finset.range m, (K n \ U n m))) = ∅

end dowker_space
