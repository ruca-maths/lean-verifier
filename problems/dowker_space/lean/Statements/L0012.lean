import dowker_space.Defs

namespace dowker_space

universe u

namespace Aux.L0012

def PointFinite {X : Type*} {β : Type*} (W : β → Set X) : Prop :=
  ∀ x : X, {b : β | x ∈ W b}.Finite

def CountablyMetacompactSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ V : ℕ → Set X,
    (∀ n, IsOpen (V n)) →
    (⋃ n, V n) = Set.univ →
    ∃ (β : Type u) (W : β → Set X),
      (∀ b, IsOpen (W b)) ∧
      (⋃ b, W b) = Set.univ ∧
      PointFinite W ∧
      ∀ b, ∃ n, W b ⊆ V n

end Aux.L0012

def L0012.Stmt : Prop :=
  (∀ (Y : Type u) [TopologicalSpace Y] (U : ℕ → Set Y),
    Monotone U →
    (∀ n, IsOpen (U n)) →
    (⋃ n, U n) = Set.univ →
    ((∃ (β : Type u) (W : β → Set Y),
        (∀ b, IsOpen (W b)) ∧
        (⋃ b, W b) = Set.univ ∧
        Aux.L0012.PointFinite W ∧
        ∀ b, ∃ n, W b ⊆ U n) ↔
      (∃ F : ℕ → Set Y,
        Monotone F ∧
        (∀ n, IsClosed (F n)) ∧
        (∀ n, F n ⊆ U n) ∧
        (⋃ n, F n) = Set.univ))) ∧
  (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X],
    CountablyParacompactSpace X ↔ Aux.L0012.CountablyMetacompactSpace X)

end dowker_space
