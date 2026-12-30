import Mathlib.Topology.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.LocallyFinite
import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Cardinal.Aleph
import dowker_space.Defs

set_option autoImplicit false

namespace dowker_space

universe u

/-- A decreasing sequence of closed sets with empty intersection such that every
open expansion has nonempty intersection (a Dowker witness sequence). -/
def L0271.IsDowkerWitnessSeq (X : Type u) [TopologicalSpace X] (F : ℕ → Set X) : Prop :=
  (∀ n : ℕ, IsClosed (F n)) ∧
  (∀ n : ℕ, F (n + 1) ⊆ F n) ∧
  (⋂ n : ℕ, F n) = ∅ ∧
  ∀ U : ℕ → Set X,
    (∀ n : ℕ, IsOpen (U n)) →
    (∀ n : ℕ, F n ⊆ U n) →
    (⋂ n : ℕ, U n).Nonempty

/-- Property (P1): there is no pair of disjoint uncountable closed subsets. -/
def L0271.HasP1 (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X,
    IsClosed A →
    IsClosed B →
    A ∩ B = ∅ →
    A.Countable ∨ B.Countable

/-- Case 1 of Lemma L-0271. -/
def L0271.Case1
    {Z : Type u} [TopologicalSpace Z]
    (T W : Set Z) (O : ℕ → Set Z) : Prop :=
  ∃ n : ℕ,
    let Kn : Set Z := closure (O n) ∩ W
    let Sn : Set Z := O n ∩ T
    IsClosed Kn ∧
    IsDowkerSpace (↥Kn) ∧
    Sn.Countable ∧
    Kn ⊆ closure Sn

/-- Case 2 of Lemma L-0271. -/
def L0271.Case2
    {Z : Type u} [TopologicalSpace Z]
    (W : Set Z) (F O : ℕ → Set Z) : Prop :=
  let R : Set Z := W \ ⋃ n : ℕ, O n
  (∀ n : ℕ, CountablyParacompactSpace (↥(closure (O n) ∩ W))) ∧
  IsClosed R ∧
  IsDowkerSpace (↥R) ∧
  Cardinal.mk (↥(W \ R)) = Cardinal.aleph 1 ∧
  L0271.IsDowkerWitnessSeq (↥R) (fun n : ℕ => (Subtype.val : ↥R → Z) ⁻¹' F n)

/-- Statement of Lemma L-0271. -/
def L0271.Stmt : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z],
    T4Space Z →
    ∀ (T : Set Z),
      T.Countable →
      closure T = Set.univ →
      ∀ (W : Set Z),
        IsClosed W →
        IsDowkerSpace (↥W) →
        Cardinal.mk (↥W) = Cardinal.aleph 1 →
        ∀ (F : ℕ → Set Z),
          (∀ n : ℕ, F n ⊆ W) →
          L0271.IsDowkerWitnessSeq (↥W) (fun n : ℕ => (Subtype.val : ↥W → Z) ⁻¹' F n) →
          (∀ V : Set Z, V ⊆ W → IsClosed V → IsDowkerSpace (↥V) → ¬ L0271.HasP1 (↥V)) →
          ∃ O : ℕ → Set Z,
            (∀ n : ℕ, IsOpen (O n)) ∧
            (∀ n m : ℕ, n ≠ m → O n ∩ O m = ∅) ∧
            (∀ n m : ℕ, n ≠ m → closure (O n) ∩ closure (O m) = ∅) ∧
            (∀ n : ℕ, Cardinal.mk (↥(O n ∩ W)) = Cardinal.aleph 1) ∧
            ((L0271.Case1 T W O ∧ ¬ L0271.Case2 W F O) ∨
             (¬ L0271.Case1 T W O ∧ L0271.Case2 W F O))

end dowker_space
