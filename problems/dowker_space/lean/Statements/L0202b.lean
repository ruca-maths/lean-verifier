import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0202b.Stmt : Prop :=
  ∀ (X : Type u) (K : Set X) (S : ℕ → Set X),
    ¬ K.Countable →
    ¬ (K ∩ ⋂ n, S n).Countable ∨ ∃ n : ℕ, ¬ (K \ S n).Countable

end dowker_space
