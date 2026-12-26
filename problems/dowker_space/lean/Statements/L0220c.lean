import dowker_space.Defs
import Mathlib.Data.Finset.Basic

namespace dowker_space
universe u

def L0220c.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (W : ℕ → Set X) (m : ℕ → ℕ) (N k : ℕ) (x : X),
    IsOpen (W k) →
    x ∈ W k →
    let G : ℕ → Set X := fun n => (⋃ j ∈ Finset.range (n + 1), if m j ≤ n then closure (W j) else ∅)ᶜ
    x ∉ closure (G (max N (max k (m k))))

end dowker_space
