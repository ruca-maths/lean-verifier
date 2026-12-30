import dowker_space.Defs
import dowker_space.Statements.L0268

namespace dowker_space

universe u

def L0273.firstCountableOpenUnion (Y : Type u) [TopologicalSpace Y] : Set Y :=
  ⋃₀ { U : Set Y | IsOpen U ∧ L0268.IsFirstCountableSpace ↥U }

def L0273.WCal (X : Type u) [TopologicalSpace X] (lam : Ordinal.{u}) :
    Set (Set X) :=
  { W : Set X | IsClosed W ∧ IsDowkerSpace ↥W ∧ W ∩ L0268.nfDeriv X lam = ∅ }

noncomputable def L0273.properDerivRank (X : Type u) [TopologicalSpace X]
    (lam : Ordinal.{u}) (W : Set X) : Ordinal.{u} :=
  sInf { α : Ordinal.{u} | α ≤ lam ∧ CountablyParacompactSpace ↥(L0268.nfDeriv ↥W α) }

noncomputable def L0273.minProperDerivRank (X : Type u) [TopologicalSpace X]
    (lam : Ordinal.{u}) : Ordinal.{u} :=
  sInf (L0273.properDerivRank X lam '' L0273.WCal X lam)

def L0273.IsNhdBasis (Y : Type u) [TopologicalSpace Y] (y : Y) (B : Set (Set Y)) : Prop :=
  (∀ U ∈ B, IsOpen U ∧ y ∈ U) ∧
  ∀ V : Set Y, IsOpen V → y ∈ V → ∃ U ∈ B, U ⊆ V

noncomputable def L0273.char (Y : Type u) [TopologicalSpace Y] (y : Y) : Cardinal.{u} :=
  sInf { c : Cardinal.{u} | ∃ B : Set (Set Y), L0273.IsNhdBasis Y y B ∧ Cardinal.mk ↥B = c }

def L0273.Stmt : Prop :=
  (∀ (X : Type u) [TopologicalSpace X],
    IsDowkerSpace X →
    ∀ lam : Ordinal.{u},
      CountablyParacompactSpace ↥(L0268.nfDeriv X lam) →
      L0273.minProperDerivRank X lam < (Cardinal.aleph 1).ord →
      ∃ W' : Set X,
        W' ∈ L0273.WCal X lam ∧
        Dense (L0273.firstCountableOpenUnion ↥W') ∧
        IsOpen (L0273.firstCountableOpenUnion ↥W') ∧
        L0268.IsFirstCountableSpace ↥(L0273.firstCountableOpenUnion ↥W')) ∧
  (∀ (X : Type u) [TopologicalSpace X],
    IsDowkerSpace X →
    (∀ W : Set X,
      IsClosed W →
      Dense { x : ↥W | L0273.char ↥W x ≤ Cardinal.aleph 1 } →
      CountablyParacompactSpace ↥W) →
    ∃ Z : Set X,
      IsClosed Z ∧
      IsDowkerSpace ↥Z ∧
      Dense { x : ↥Z | Cardinal.aleph 2 ≤ L0273.char ↥Z x } ∧
      ¬ ∃ V : Set ↥Z, IsOpen V ∧ V.Nonempty ∧
        ∀ x ∈ V, L0273.char ↥Z x ≤ Cardinal.aleph 1)

end dowker_space
