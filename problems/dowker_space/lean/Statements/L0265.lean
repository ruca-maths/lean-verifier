import dowker_space.Defs
import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Cardinal.Aleph

namespace dowker_space

universe u

def L0265.Stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    IsDowkerSpace X →
    Cardinal.mk X = Cardinal.aleph 1 →
    (∀ Y : Set X,
      IsClosed Y →
      IsDowkerSpace (Subtype Y) →
      ¬ (∀ A B : Set (Subtype Y),
          IsClosed A → IsClosed B → Disjoint A B → A.Countable ∨ B.Countable)) →
    ∃ (B Y V : ℕ → Set X),
      (∀ n : ℕ, IsClosed (B n)) ∧
      (∀ n : ℕ, Cardinal.mk (Subtype (B n)) = Cardinal.aleph 1) ∧
      (∀ n m : ℕ, n ≠ m → Disjoint (B n) (B m)) ∧
      (∀ n : ℕ, IsClosed (Y n) ∧ IsDowkerSpace (Subtype (Y n))) ∧
      Y 0 = Set.univ ∧
      (∀ n : ℕ, Y (n + 1) ⊆ Y n) ∧
      (∀ n : ℕ, IsOpen (V n)) ∧
      (∀ n : ℕ, B n ⊆ V n ∩ Y n) ∧
      (∀ n : ℕ, closure (V n) ∩ Y (n + 1) = ∅) ∧
      (∀ n m : ℕ, n ≠ m → closure (V n) ∩ closure (V m) = ∅)

end dowker_space
