import dowker_space.Defs
import dowker_space.Statements.L0268
import dowker_space.Statements.L0271
import dowker_space.Statements.L0273
import dowker_space.Statements.L0274

set_option autoImplicit false

namespace dowker_space

universe u

/-- L-0277 (H-0023 全体統合証明、純 ZFC):
(a)-Ψ と (b) がともに成り立つ。 -/
def L0277.Stmt : Prop :=
  -- (a)-Ψ
  (∀ (X : Type u) [TopologicalSpace X],
    IsDowkerSpace X →
    Cardinal.mk X = Cardinal.aleph.{u} (1 : Ordinal.{u}) →
    L0274.IsCountablyTight X →
    (∀ Y : Set X,
      IsClosed Y →
      IsDowkerSpace ↥Y →
      ¬ L0274.IsOmega1CwH ↥Y ∧
      ¬ L0268.IsFirstCountableSpace ↥Y ∧
      ¬ L0271.HasP1 ↥Y) →
    ∀ lam : Ordinal.{u},
      CountablyParacompactSpace ↥(L0268.nfDeriv X lam) →
      ∃ W' : Set X,
        W' ∈ L0273.WCal X lam ∧
        Dense (L0273.firstCountableOpenUnion ↥W') ∧
        IsOpen (L0273.firstCountableOpenUnion ↥W') ∧
        L0268.IsFirstCountableSpace ↥(L0273.firstCountableOpenUnion ↥W'))
  ∧
  -- (b)
  (∀ (X : Type u) [TopologicalSpace X],
    IsDowkerSpace X →
    (∀ W : Set X,
      IsClosed W →
      Dense { x : ↥W | L0273.char ↥W x ≤ Cardinal.aleph.{u} (1 : Ordinal.{u}) } →
      CountablyParacompactSpace ↥W) →
    ∃ Z : Set X,
      IsClosed Z ∧
      IsDowkerSpace ↥Z ∧
      Dense { x : ↥Z | Cardinal.aleph.{u} (2 : Ordinal.{u}) ≤ L0273.char ↥Z x } ∧
      ¬ ∃ V : Set ↥Z, IsOpen V ∧ V.Nonempty ∧
        ∀ x ∈ V, L0273.char ↥Z x ≤ Cardinal.aleph.{u} (1 : Ordinal.{u}))

end dowker_space
