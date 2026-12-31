import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Basic
import dowker_space.Defs
import dowker_space.Statements.L0268
import dowker_space.Statements.L0271
import dowker_space.Statements.L0273

set_option autoImplicit false

namespace dowker_space

universe u

namespace L0274

def IsCountablyTight (W : Type u) [TopologicalSpace W] : Prop :=
  ∀ (A : Set W) (y : W), y ∈ closure A →
    ∃ T : Set W, T ⊆ A ∧ T.Countable ∧ y ∈ closure T

def IsOmega1CwH (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ D : Set Y,
    IsClosed D →
    DiscreteTopology ↥D →
    Cardinal.mk ↥D ≤ Cardinal.aleph.{u} (1 : Ordinal.{u}) →
    ∃ U : ↥D → Set Y,
      (∀ d : ↥D, IsOpen (U d) ∧ d.1 ∈ U d) ∧
      (∀ d1 d2 : ↥D, d1 ≠ d2 → U d1 ∩ U d2 = ∅)

def Aset (W : Type u) [TopologicalSpace W] (α : Ordinal.{u}) : Set W :=
  closure ((L0268.nfDeriv W α)ᶜ)

def Stmt : Prop :=
  (∀ (W : Type u) [TopologicalSpace W] (α : Ordinal.{u}),
    (1 : Ordinal.{u}) ≤ α →
    closure ((L0268.nfDeriv W α)ᶜ) = closure ((L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ)) ∧
  (∀ (W : Type u) [TopologicalSpace W],
    L0273.firstCountableOpenUnion W = (L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ ∧
    closure (L0273.firstCountableOpenUnion W) =
      closure ((L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ)) ∧
  (∀ (W : Type u) [TopologicalSpace W],
    IsDowkerSpace W →
    (Cardinal.mk W = Cardinal.aleph.{u} (1 : Ordinal.{u}) ∧
      IsCountablyTight W ∧
      ∀ Y : Set W, IsClosed Y → IsDowkerSpace ↥Y →
        ¬ IsOmega1CwH ↥Y ∧
        ¬ L0268.IsFirstCountableSpace ↥Y ∧
        ¬ L0271.HasP1 ↥Y) →
    (L0268.nfDeriv W (Cardinal.aleph.{u} (1 : Ordinal.{u})).ord = ∅ ∧
      (∀ α : Ordinal.{u}, α < (Cardinal.aleph.{u} (1 : Ordinal.{u})).ord →
        IsClosed (L0268.nfDeriv W α) ∧ IsDowkerSpace ↥(L0268.nfDeriv W α)) ∧
      (∀ Y : Set W, IsClosed Y → IsDowkerSpace ↥Y →
        ∀ α : Ordinal.{u}, α < (Cardinal.aleph.{u} (1 : Ordinal.{u})).ord →
          ¬ CountablyParacompactSpace ↥(L0268.nfDeriv ↥Y α))) →
    (∀ Y : Set W, IsClosed Y → IsDowkerSpace ↥Y →
      CountablyParacompactSpace ↥(closure (L0273.firstCountableOpenUnion ↥Y))) →
    (∃ α0 : Ordinal.{u}, α0 < (Cardinal.aleph.{u} (1 : Ordinal.{u})).ord ∧
      IsDowkerSpace ↥(Aset W α0) ∧
      (∀ β : Ordinal.{u}, β < α0 → CountablyParacompactSpace ↥(Aset W β)) ∧
      IsClosed (Aset W α0 ∩ L0268.nfDeriv W α0) ∧
      IsDowkerSpace ↥(Aset W α0 ∩ L0268.nfDeriv W α0)) →
    False)

end L0274

end dowker_space
