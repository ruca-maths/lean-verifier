import dowker_space.Defs
import Mathlib.Data.Set.Countable

namespace dowker_space
universe u

def L0218b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    (∀ F G : Set X, IsClosed F → IsClosed G → Disjoint F G → F.Countable ∨ G.Countable) →
    ∀ (D D₀ D₁ : Set X),
      IsClosed D →
      (∀ d ∈ D, ∃ U : Set X, IsOpen U ∧ U ∩ D = {d}) →
      D₀ ⊆ D →
      D₁ ⊆ D →
      Disjoint D₀ D₁ →
      D₀.Countable ∨ D₁.Countable

end dowker_space
