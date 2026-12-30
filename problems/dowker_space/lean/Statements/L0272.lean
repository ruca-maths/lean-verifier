import dowker_space.Defs
import dowker_space.Statements.L0271
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Cardinal.Aleph

set_option autoImplicit false

universe u

namespace dowker_space

def L0272.Stmt : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z]
    (T : Set Z) (W0 : Set Z) (F : ℕ → Set Z),
    Cardinal.mk Z = Cardinal.aleph.{u} 1 →
    (∀ D : Set Z, IsClosed D → DiscreteTopology ↥D → D.Countable) →
    IsDowkerSpace Z →
    T.Countable →
    closure T = Set.univ →
    (∀ W : Set Z, IsClosed W → IsDowkerSpace (↥W) → ¬ L0271.HasP1 (↥W)) →
    IsClosed W0 →
    IsDowkerSpace (↥W0) →
    (∀ n : ℕ, F n ⊆ W0) →
    L0271.IsDowkerWitnessSeq (↥W0) (fun n : ℕ => (Subtype.val : ↥W0 → Z) ⁻¹' F n) →
    (∀ (W : Set Z) (O : ℕ → Set Z),
      IsClosed W →
      IsDowkerSpace (↥W) →
      (∀ n : ℕ, IsOpen (O n)) →
      (∀ n m : ℕ, n ≠ m → O n ∩ O m = ∅) →
      (∀ n m : ℕ, n ≠ m → closure (O n) ∩ closure (O m) = ∅) →
      (∀ n : ℕ, Cardinal.mk (↥(O n ∩ W)) = Cardinal.aleph.{u} 1) →
      ∀ n : ℕ, CountablyParacompactSpace (↥(closure (O n) ∩ W))) →
    ∃ (W : Ordinal.{u} → Set Z) (O : Ordinal.{u} → ℕ → Set Z) (α0 : Ordinal.{u}),
      α0 < (Cardinal.aleph.{u} 1).ord ∧
      (∀ α : Ordinal.{u}, α < (Cardinal.aleph.{u} 1).ord →
        IsClosed (W α) ∧ IsDowkerSpace (↥(W α))) ∧
      (W 0 = W0 ∧
        ∀ α β : Ordinal.{u}, α < β → β < (Cardinal.aleph.{u} 1).ord → W β ⊆ W α) ∧
      (∀ lam : Ordinal.{u},
        0 < lam →
        (∀ β : Ordinal.{u}, β < lam → β + 1 < lam) →
        lam < (Cardinal.aleph.{u} 1).ord →
        W lam = ⋂ (α : Ordinal.{u}) (_ : α < lam), W α) ∧
      (∀ α : Ordinal.{u}, α < (Cardinal.aleph.{u} 1).ord →
        W (α + 1) = W α \ (⋃ n : ℕ, O α n) ∧
        (∀ n : ℕ, IsOpen (O α n)) ∧
        (∀ n m : ℕ, n ≠ m → O α n ∩ O α m = ∅) ∧
        (∀ n m : ℕ, n ≠ m → closure (O α n) ∩ closure (O α m) = ∅) ∧
        (∀ n : ℕ, Cardinal.mk (↥(O α n ∩ W α)) = Cardinal.aleph.{u} 1) ∧
        (∀ n : ℕ, CountablyParacompactSpace (↥(closure (O α n) ∩ W α))) ∧
        Cardinal.mk (↥(W α \ W (α + 1))) = Cardinal.aleph.{u} 1) ∧
      (∀ α : Ordinal.{u}, α < (Cardinal.aleph.{u} 1).ord →
        L0271.IsDowkerWitnessSeq (↥(W α)) (fun n : ℕ => (Subtype.val : ↥(W α) → Z) ⁻¹' F n)) ∧
      (∀ α : Ordinal.{u}, α0 ≤ α → α < (Cardinal.aleph.{u} 1).ord →
        T ∩ (W α \ W (α + 1)) = ∅ ∧
        T ∩ W α = T ∩ W α0)

end dowker_space
