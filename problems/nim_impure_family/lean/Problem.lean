import Defs

namespace nim_impure_family

/--
SPEC §1 の主主張（明示形）：
任意の `t ∈ ℕ = {0, 1, 2, ...}` に対し、`k := 7223 + 8192 * t` と置くと、
`W_k` は最終的に周期的であり、かつ最小周期 `T_0(k) = 3k + 4`、
最小前周期 `P_0(k) = k + 4` を満たす。

解釈指針 A1(a)–A4(a), A6(a) に準拠：
- `P_0, T_0` は `W_k` に対するもの（`L_k` ではない）。
- 最終周期性 `EventuallyPeriodic (W k)` を主主張に明示的に含める。
- `t` の範囲は `ℕ = {0, 1, 2, ...}`。
- 最小性は `IsMinPeriod` および `IsMinPreperiod` により上界・下界の両方を要求する。
-/
def MainStatement : Prop :=
  ∀ t : Nat,
    let k : Nat := 7223 + 8192 * t
    EventuallyPeriodic (W k) ∧
      IsMinPeriod (W k) (3 * k + 4) ∧
      IsMinPreperiod (W k) (3 * k + 4) (k + 4)

end nim_impure_family
