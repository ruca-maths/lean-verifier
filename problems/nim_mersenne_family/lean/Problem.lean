import nim_mersenne_family.Defs

namespace nim_mersenne_family

/--
SPEC 1「主定理（明示形）」の形式化（解釈 A1–A4, A6 採用）。

- 仮定の `k = 2^(2L+1) * m - 1` は自然数の切り捨て減算を避けるため
  `k + 1 = 2 ^ (2 * L + 1) * m` と表現する（A6）。
- `m ≡ 1 (mod 4)` は `m % 4 = 1` と表現する。
- 1: `EventuallyPeriodic (W k)` かつ `minPreperiod k = 0`（純周期的、A1, A2）。
- 2: `{n : ℕ | W k n = true}` は無限集合であり、昇順列 `t_j = winPos k j` は
  `t_0 = 0` かつすべての `j : ℕ` で
  `t_{j+1} = t_j + (if j % (L + 1) = 0 then k + 2 else k + 1)`
  を満たす（A3）。差分は `d_j = t_{j+1} - t_j` の切り捨て減算を避けた加算形である。
- 3: 最小周期は `minPeriod k = (L + 1) * (k + 1) + 1` である（A4）。
-/
def MainStatement : Prop :=
  ∀ (L m k : ℕ),
    2 ≤ L →
    m % 4 = 1 →
    k + 1 = 2 ^ (2 * L + 1) * m →
    EventuallyPeriodic (W k) ∧
    minPreperiod k = 0 ∧
    Set.Infinite {n : ℕ | W k n = true} ∧
    winPos k 0 = 0 ∧
    (∀ j : ℕ,
      winPos k (j + 1) =
        winPos k j + if j % (L + 1) = 0 then k + 2 else k + 1) ∧
    minPeriod k = (L + 1) * (k + 1) + 1

/--
SPEC 1「系（Corollary）」の形式化（解釈 A5 採用）。

任意の `M : ℕ` に対し、`k ≥ 1` であって `W k` が最終的に周期的であり、
1 周期 `[0, minPeriod k)` に含まれる `W k n = true` の個数が `M` 以上となる
`k` が存在する。
-/
def CorollaryStatement : Prop :=
  ∀ M : ℕ,
    ∃ k : ℕ,
      1 ≤ k ∧
      EventuallyPeriodic (W k) ∧
      M ≤ ((Finset.range (minPeriod k)).filter (fun n : ℕ => W k n = true)).card

end nim_mersenne_family
