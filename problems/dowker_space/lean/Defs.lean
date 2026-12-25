import Mathlib.Topology.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.LocallyFinite

namespace dowker_space

universe u

/-- 位相空間 `X` が可算パラコンパクトであること。
SPEC 対応：「任意の可算開被覆 `{V_n}_{n<ω}` が局所有限な開細分を持つこと」。
空集合や重複を含む `ℕ` 添字の被覆を許すことで、有限開被覆も統一的に扱う。
細分の添字型 `β` は `X` と同じ宇宙レベル `u` に置く（`Set.range` により `Set (Set X)` と同値であり、`Mathlib` の `ParacompactSpace` と同じ規約）。 -/
def CountablyParacompactSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ V : ℕ → Set X,
    (∀ n, IsOpen (V n)) →
    (⋃ n, V n) = Set.univ →
    ∃ (β : Type u) (W : β → Set X),
      (∀ b, IsOpen (W b)) ∧
      (⋃ b, W b) = Set.univ ∧
      LocallyFinite W ∧
      ∀ b, ∃ n, W b ⊆ V n

/-- 位相空間 `X` が Dowker 空間であること。
SPEC 対応：「`X` が正規かつ `T_1`（すなわち `T_4`）空間であり、かつ可算パラコンパクトでないこと」（Auto-G0: A1, A5）。
Mathlib の `T4Space X` は `T1Space X` と `NormalSpace X` の両方を継承する。 -/
def IsDowkerSpace (X : Type u) [TopologicalSpace X] : Prop :=
  T4Space X ∧ ¬ CountablyParacompactSpace X

end dowker_space
