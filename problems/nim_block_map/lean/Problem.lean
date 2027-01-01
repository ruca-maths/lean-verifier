import Defs

set_option autoImplicit false

namespace nim_block_map

/--
確定的に成立が問われている核命題（凍結候補）。
設問 (3)（PolyBoundN の真偽決定）は肯定形を連言に混ぜず、
Defs.lean の PolyBoundN に対して独立に PolyBoundN または ¬ PolyBoundN を探索する。
設問 (2b) はオープンエンド課題のため Defs.lean の IsBinaryPurePeriodicFamily として分離している。
-/
def MainStatement : Prop :=
  AllEventuallyPeriodic ∧ Lemma0 ∧ Question1a ∧ Question1b ∧ Question2a ∧ Question4

end nim_block_map
