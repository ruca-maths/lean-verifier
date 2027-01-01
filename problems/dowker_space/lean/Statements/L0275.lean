import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Ordinal.Basic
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

namespace L0275

def Stmt : Prop :=
  ∀ (W : Type u) [TopologicalSpace W],
    IsDowkerSpace W →
    (Cardinal.mk W = Cardinal.aleph.{u} (1 : Ordinal.{u}) ∧
      L0274.IsCountablyTight W ∧
      ∀ Y : Set W, IsClosed Y → IsDowkerSpace ↥Y →
        ¬ L0274.IsOmega1CwH ↥Y ∧
        ¬ L0268.IsFirstCountableSpace ↥Y ∧
        ¬ L0271.HasP1 ↥Y) →
    (L0268.nfDeriv W (Cardinal.aleph.{u} (1 : Ordinal.{u})).ord = ∅ ∧
      (∀ α : Ordinal.{u}, α < (Cardinal.aleph.{u} (1 : Ordinal.{u})).ord →
        IsClosed (L0268.nfDeriv W α) ∧ IsDowkerSpace ↥(L0268.nfDeriv W α))) →
    (∀ Y : Set W, IsClosed Y → IsDowkerSpace ↥Y →
      CountablyParacompactSpace ↥(closure (L0273.firstCountableOpenUnion ↥Y))) →
    (∀ α : Ordinal.{u}, α < (Cardinal.aleph.{u} (1 : Ordinal.{u})).ord →
      CountablyParacompactSpace ↥(L0274.Aset W α)) →
    False

end L0275

end dowker_space
