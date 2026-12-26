import dowker_space.Defs
import Mathlib.Data.Finset.Basic

namespace dowker_space
universe u

def L0220b.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (F W : ℕ → Set X) (m : ℕ → ℕ),
    (∀ a b, a ≤ b → F b ⊆ F a) →
    (∀ k, Disjoint (closure (W k)) (F (m k))) →
    let G : ℕ → Set X := fun n => (⋃ k ∈ Finset.range (n + 1), if m k ≤ n then closure (W k) else ∅)ᶜ
    (∀ n, IsOpen (G n)) ∧ (∀ n, F n ⊆ G n)

end dowker_space
