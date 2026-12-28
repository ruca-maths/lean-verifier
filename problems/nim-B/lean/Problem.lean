import NimB.Defs

namespace NimB

/--
SPEC 第1節・小問 1（決定問題 $\Phi_{\mathrm{B1}}$）：
すべての $k \in K_1 \setminus \{1\}$ に対して $P_0(k) = 0$、
すなわち初期勝敗列 $W_k$ が純周期的であること
（$\exists T \ge 1,\ \forall n,\ W_k(n + T) = W_k(n)$）。
-/
def MainStatement : Prop :=
  ∀ k : ℕ, k ∈ K1 → k ≠ 1 → IsPurelyPeriodic (win k)

end NimB
