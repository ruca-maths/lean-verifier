import dowker_space.Defs
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Aleph

namespace dowker_space

universe u

def L0268.IsFirstCountableAt (Y : Type u) [TopologicalSpace Y] (y : Y) : Prop :=
  ∃ B : ℕ → Set Y,
    (∀ n : ℕ, IsOpen (B n) ∧ y ∈ B n) ∧
    ∀ V : Set Y, IsOpen V → y ∈ V → ∃ n : ℕ, B n ⊆ V

def L0268.IsFirstCountableSpace (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, L0268.IsFirstCountableAt Y y

noncomputable def L0268.nfDeriv (X : Type u) [TopologicalSpace X] : Ordinal.{u} → Set X :=
  fun α => Ordinal.limitRecOn α
    (Set.univ : Set X)
    (fun _ s => (Subtype.val : ↥s → X) '' closure { y : ↥s | ¬ L0268.IsFirstCountableAt ↥s y })
    (fun α _ ih => ⋂ (β : Ordinal.{u}) (h : β < α), ih β h)

def L0268.Stmt : Prop :=
  (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (Z : Set X),
    IsClosed Z →
    CountablyParacompactSpace ↥Z →
    (∀ K : Set X, IsClosed K → Z ∩ K = ∅ → CountablyParacompactSpace ↥K) →
    CountablyParacompactSpace X) ∧
  (∀ (X : Type u) [TopologicalSpace X],
    IsDowkerSpace X →
    (∀ F : Set X, IsClosed F → L0268.IsFirstCountableSpace ↥F → CountablyParacompactSpace ↥F) →
    ∀ α : Ordinal.{u},
      IsDowkerSpace ↥(L0268.nfDeriv X α) →
      IsClosed (L0268.nfDeriv X (α + 1)) ∧
      IsDowkerSpace ↥(L0268.nfDeriv X (α + 1)) ∧
      (L0268.nfDeriv X (α + 1)).Nonempty ∧
      (Cardinal.mk X = Cardinal.aleph 1 →
        Cardinal.mk ↥(L0268.nfDeriv X (α + 1)) = Cardinal.aleph 1)) ∧
  (∀ (X : Type u) [TopologicalSpace X],
    IsDowkerSpace X →
    (∀ F : Set X, IsClosed F → L0268.IsFirstCountableSpace ↥F → CountablyParacompactSpace ↥F) →
    ∀ β : Ordinal.{u},
      (∀ n : ℕ, IsDowkerSpace ↥(L0268.nfDeriv X (β + (n : Ordinal.{u})))) →
      CountablyParacompactSpace ↥(L0268.nfDeriv X (β + Ordinal.omega0)) →
      ∃ W : Set X,
        IsClosed W ∧
        IsDowkerSpace ↥W ∧
        W ⊆ L0268.nfDeriv X β ∧
        W ∩ L0268.nfDeriv X (β + Ordinal.omega0) = ∅ ∧
        (∀ n : ℕ,
          IsClosed (L0268.nfDeriv ↥W (n : Ordinal.{u})) ∧
          IsDowkerSpace ↥(L0268.nfDeriv ↥W (n : Ordinal.{u}))) ∧
        (⋂ n : ℕ, L0268.nfDeriv ↥W (n : Ordinal.{u})) = ∅ ∧
        (∀ n : ℕ,
          L0268.IsFirstCountableSpace
            ↥(L0268.nfDeriv ↥W (n : Ordinal.{u}) \ L0268.nfDeriv ↥W ((n + 1 : ℕ) : Ordinal.{u}))))

end dowker_space
