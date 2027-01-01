import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Basic
import dowker_space.Defs
import dowker_space.Statements.L0268
import dowker_space.Statements.L0271
import dowker_space.Statements.L0273
import dowker_space.Statements.L0274

set_option autoImplicit false

namespace dowker_space

universe u

namespace L0276

def Stmt : Prop :=
  ∀ (W : Type u) [TopologicalSpace W] (γ : Ordinal.{u}),
    IsDowkerSpace W →
    (Cardinal.aleph.{u} (1 : Ordinal.{u})).ord < γ →
    γ < (Cardinal.aleph.{u} (2 : Ordinal.{u})).ord →
    (0 < γ ∧ ∀ α β : Ordinal.{u}, α < γ → β < γ → α + β < γ) →
    (Cardinal.mk W = Cardinal.aleph.{u} (1 : Ordinal.{u}) ∧
      L0274.IsCountablyTight W ∧
      ∀ Y : Set W, IsClosed Y → IsDowkerSpace ↥Y →
        ¬ L0274.IsOmega1CwH ↥Y ∧
        ¬ L0268.IsFirstCountableSpace ↥Y ∧
        ¬ L0271.HasP1 ↥Y) →
    (L0268.nfDeriv W γ = ∅ ∧
      (∀ α : Ordinal.{u}, α < γ →
        IsClosed (L0268.nfDeriv W α) ∧ IsDowkerSpace ↥(L0268.nfDeriv W α)) ∧
      (∀ Y : Set W, IsClosed Y → IsDowkerSpace ↥Y →
        ∀ α : Ordinal.{u}, α < γ →
          ¬ CountablyParacompactSpace ↥(L0268.nfDeriv ↥Y α))) →
    (∀ Y : Set W, IsClosed Y → IsDowkerSpace ↥Y →
      CountablyParacompactSpace ↥(closure (L0273.firstCountableOpenUnion ↥Y))) →
    False

end L0276

end dowker_space
