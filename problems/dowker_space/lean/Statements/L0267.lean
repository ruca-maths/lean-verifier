import dowker_space.Defs
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Separation.Regular

namespace dowker_space
universe u

def L0267.Stmt : Prop :=
  (∀ (Z : Type u) [TopologicalSpace Z],
    NormalSpace Z →
    ∀ (K : ℕ → Set Z),
      (∀ n : ℕ, IsClosed (K n)) →
      (⋃ n : ℕ, K n) = Set.univ →
      (∀ n : ℕ, CountablyParacompactSpace ↥(K n)) →
      CountablyParacompactSpace Z) ∧
  (∀ (X : Type u) [TopologicalSpace X],
    Cardinal.mk X = Cardinal.aleph 1 →
    IsDowkerSpace X →
    (∀ Y : Set X,
      IsClosed Y →
      IsDowkerSpace ↥Y →
      ¬ (∀ D : Set ↥Y,
          IsClosed D →
          DiscreteTopology ↥D →
          Cardinal.mk ↥D ≤ Cardinal.aleph 1 →
          ∃ U : ↥D → Set ↥Y,
            (∀ x : ↥D, IsOpen (U x) ∧ (x : ↥Y) ∈ U x) ∧
            Pairwise (fun x y => Disjoint (U x) (U y)))) →
    ∃ (Y D' V : ℕ → Set X),
      Y 0 = Set.univ ∧
      (∀ n : ℕ, IsClosed (Y n) ∧ IsDowkerSpace ↥(Y n) ∧ Y (n + 1) ⊆ Y n) ∧
      (⋂ n : ℕ, Y n) = ∅ ∧
      (∀ n : ℕ,
        D' n ⊆ Y n \ Y (n + 1) ∧
        IsClosed (D' n) ∧
        DiscreteTopology ↥(D' n) ∧
        Cardinal.mk ↥(D' n) = Cardinal.aleph 1) ∧
      (IsClosed (⋃ n : ℕ, D' n) ∧ DiscreteTopology ↥(⋃ n : ℕ, D' n)) ∧
      (∀ n : ℕ,
        IsOpen (V n) ∧
        D' n ⊆ V n ∩ Y n ∧
        closure (V n) ∩ Y (n + 1) = ∅) ∧
      (∀ n m : ℕ, n ≠ m → closure (V n) ∩ closure (V m) = ∅))

end dowker_space
