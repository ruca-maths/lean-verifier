import dowker_space.Defs

namespace dowker_space
universe u

def L0198a.Stmt : Prop :=
  ∀ (I : Type u) [LinearOrder I] (X : Type u) (S : I → Set X),
    (∀ i j : I, i < j → S j ⊆ S i) →
    (∀ i : I, ∃ x : X, x ∈ S i ∧ ∀ j : I, i < j → x ∉ S j) →
    ∃ f : I → X, Function.Injective f

end dowker_space
