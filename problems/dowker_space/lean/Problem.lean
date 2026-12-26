import dowker_space.Defs
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Aleph

namespace dowker_space

/-- 肯定命題 Φ：ZFC のみにおいて、厳密に濃度 `ℵ₁` の Dowker 空間が存在する。
SPEC 対応：
- 「肯定命題（Φ）：ZFC のみにおいて、濃度 `ℵ₁` の Dowker 空間が存在する。」
- 「濃度条件：厳密に `|X| = ℵ₁`。」（Auto-G0: A2, A6）
`X : Type`（すなわち `Type 0`）上の `Cardinal.mk X` と `Cardinal.aleph 1` はともに `Cardinal.{0}` であり宇宙レベルが整合する。 -/
def MainStatement : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    IsDowkerSpace X ∧ Cardinal.mk X = Cardinal.aleph 1

end dowker_space
