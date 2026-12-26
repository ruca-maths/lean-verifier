import dowker_space.Defs

namespace dowker_space

universe u

/-- 補題 L-0001:
正規空間 `X`（`T1Space` 不要）において、以下の 3 条件は同値である。
(i) `CountablyParacompactSpace X`
(ii) 空集合へ減少する任意の閉集合列 `F` に対し、`⋂ n, U n = ∅` を満たす開集合列 `U`（`F n ⊆ U n`）が存在する。
(iii) 空集合へ減少する任意の閉集合列 `F` に対し、`⋂ n, closure (V n) = ∅` を満たす減少開集合列 `V`（`F n ⊆ V n`）が存在する。 -/
def L0001_stmt : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X],
    (CountablyParacompactSpace X ↔
      ∀ F : ℕ → Set X,
        (∀ n, IsClosed (F n)) →
        Antitone F →
        (⋂ n, F n) = ∅ →
        ∃ U : ℕ → Set X,
          (∀ n, IsOpen (U n)) ∧
          (∀ n, F n ⊆ U n) ∧
          (⋂ n, U n) = ∅) ∧
    ((∀ F : ℕ → Set X,
        (∀ n, IsClosed (F n)) →
        Antitone F →
        (⋂ n, F n) = ∅ →
        ∃ U : ℕ → Set X,
          (∀ n, IsOpen (U n)) ∧
          (∀ n, F n ⊆ U n) ∧
          (⋂ n, U n) = ∅) ↔
      ∀ F : ℕ → Set X,
        (∀ n, IsClosed (F n)) →
        Antitone F →
        (⋂ n, F n) = ∅ →
        ∃ V : ℕ → Set X,
          (∀ n, IsOpen (V n)) ∧
          Antitone V ∧
          (∀ n, F n ⊆ V n) ∧
          (⋂ n, closure (V n)) = ∅)

end dowker_space
