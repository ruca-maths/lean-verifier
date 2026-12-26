import dowker_space.Defs

namespace dowker_space
universe u

def L0195a.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (S : Set X) (F W O : ℕ → Set X),
    (∀ G : ℕ → Set X, (∀ n, IsOpen (G n)) → (∀ n, F n ⊆ G n) → (⋂ n, G n).Nonempty) →
    (∀ n, IsOpen (W n)) → (∀ n, IsOpen (O n)) →
    (∀ n, F n ∩ S ⊆ W n) → (∀ n, F n \ W n ⊆ O n) →
    (∀ n, O n ⊆ Sᶜ) → (⋂ n, W n ∩ S) = ∅ →
    (⋂ n, (W n ∪ O n)).Nonempty ∧ Disjoint (⋂ n, (W n ∪ O n)) S

end dowker_space
