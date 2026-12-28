import Mathlib

namespace NimD

/-- 圧縮ラベル集合 `Σ_k = {⊤, ⊥} ⊔ {1, ..., k}`（SPEC: 圧縮ラベル列 L_k）。
簡潔さと停止証明・`rfl`/`decide` によるカーネル簡約互換性のため、
単独要素は `single : ℕ → Label` で表す。`k ≥ 1` に対する `L k n` が出力する
`single q` は常に `1 ≤ q ≤ k` を満たす。 -/
inductive Label where
  | top : Label
  | bot : Label
  | single : ℕ → Label
  deriving DecidableEq, Repr, Inhabited

/-- 履歴 `hist = [L_k(n-1), L_k(n-2), ..., L_k(0)]` の先頭から順に
`x, x + 1, ...` と走査し、`L_k(n - y) ∈ {⊤, single y}` を満たす `y` を集める補助関数。
`stepLabel` から `collectA 1 (hist.take k)` として呼ぶことで、SPEC の
`A_k(n) = { x ∈ {1, ..., min(n, k)} | L_k(n - x) ∈ {⊤, x} }` を重複なく列挙する。 -/
def collectA (x : ℕ) : List Label → List ℕ
  | [] => []
  | lbl :: rest =>
    let tail := collectA (x + 1) rest
    match lbl with
    | Label.top => x :: tail
    | Label.single q => if q = x then x :: tail else tail
    | Label.bot => tail

/-- 履歴 `hist = [L_k(n-1), ..., L_k(0)]` から `L_k(n)` を 1 ステップ計算する。
（SPEC: 圧縮ラベル列 L_k の遷移規則：`|A_k(n)| = 0` なら `⊤`、
`A_k(n) = {q}` なら `single q`、`|A_k(n)| ≥ 2` なら `⊥`。） -/
def stepLabel (k : ℕ) (hist : List Label) : Label :=
  match collectA 1 (hist.take k) with
  | [] => Label.top
  | [q] => Label.single q
  | _ => Label.bot

/-- 履歴生成関数：`LHist k n = [L_k(n), L_k(n-1), ..., L_k(0)]`。
構造帰納法のみで定義されているため、整礎帰納法の展開補助なしで
`rfl` / `decide` によるカーネル簡約が可能。 -/
def LHist (k : ℕ) : ℕ → List Label
  | 0 => [Label.top]
  | n + 1 =>
    let prev := LHist k n
    stepLabel k prev :: prev

/-- 圧縮ラベル列 `L_k : ℕ → Label`（SPEC: 圧縮ラベル列 L_k）。
- `L_k(0) = ⊤`
- `n ≥ 1` に対し `A_k(n) = { x ∈ {1, ..., min(n, k)} | L_k(n - x) ∈ {⊤, x} }`
  - `|A_k(n)| = 0` なら `⊤`
  - `A_k(n) = {q}` なら `single q`
  - `|A_k(n)| ≥ 2` なら `⊥`
注意: `k = 0` は SPEC 対象外（`K1 ⊆ { k | 1 ≤ k }`）。
`k = 0` の場合 `hist.take 0 = []` となるため `L 0 n = Label.top`（ジャンク値）。 -/
def L (k n : ℕ) : Label :=
  match LHist k n with
  | lbl :: _ => lbl
  | [] => Label.top

/-- 初期勝敗列 `W_k : ℕ → Bool`（SPEC: 初期勝敗列 W_k）。
`W_k(n) = true ↔ L_k(n) = ⊤`（SPEC の `1[L_k(n) = ⊤]` に対応）。 -/
def W (k n : ℕ) : Bool :=
  decide (L k n = Label.top)

/-- 列 `f : ℕ → α` が前周期 `p`・周期 `t` で最終的に周期的であることを表す述語。
（SPEC: `∀ n ≥ p, f(n + t) = f(n)`。） -/
def IsPeriodFrom {α : Type*} (f : ℕ → α) (p t : ℕ) : Prop :=
  ∀ n : ℕ, p ≤ n → f (n + t) = f n

/-- 列 `f : ℕ → α` の最小正周期 `T(f)`（SPEC: 最小周期 T(f)）。
`T(f) := min { t ∈ ℤ≥1 | ∃ p ∈ ℤ≥0, ∀ n ≥ p, f(n + t) = f(n) }`。
注意: 周期を持たない列に対して `sInf` は `0`（ジャンク値）を返すが、
`k ≥ 1` では `L_k` の長さ `k` の窓が有限集合 `Σ_k^k` 上を動くため
鳩の巣原理により `L_k` および `W_k` は常に最終周期的であり、`T0 k ≥ 1` が成立する。 -/
noncomputable def minPeriod {α : Type*} (f : ℕ → α) : ℕ :=
  sInf { t : ℕ | 0 < t ∧ ∃ p : ℕ, IsPeriodFrom f p t }

/-- 列 `f : ℕ → α` の最小前周期 `P(f)`（SPEC: 最小前周期 P(f)）。
`P(f) := min { p ∈ ℤ≥0 | ∀ n ≥ p, f(n + T(f)) = f(n) }`。 -/
noncomputable def minPreperiod {α : Type*} (f : ℕ → α) : ℕ :=
  sInf { p : ℕ | IsPeriodFrom f p (minPeriod f) }

/-- ラベル列 `L_k` の最小正周期 `T(k)`（SPEC: T(k)）。 -/
noncomputable def T (k : ℕ) : ℕ :=
  minPeriod (L k)

/-- ラベル列 `L_k` の最小前周期 `P(k)`（SPEC: P(k)）。 -/
noncomputable def P (k : ℕ) : ℕ :=
  minPreperiod (L k)

/-- 勝敗列 `W_k` の最小正周期 `T_0(k)`（SPEC: T_0(k)）。 -/
noncomputable def T0 (k : ℕ) : ℕ :=
  minPeriod (W k)

/-- 勝敗列 `W_k` の最小前周期 `P_0(k)`（SPEC: P_0(k)）。 -/
noncomputable def P0 (k : ℕ) : ℕ :=
  minPreperiod (W k)

/-- パラメータ集合 `K_1 = { k ∈ ℤ≥1 | v_2(k + 1) ≡ 1 (mod 2) }`（SPEC: K_1）。
`k ≥ 1` のとき `k + 1 ≥ 2` であり、Mathlib の `padicValNat 2 (k + 1)` は
SPEC の 2 進付値 `v_2(k + 1) = max { e ∈ ℤ≥0 | 2^e ∣ k + 1 }` と一致する。 -/
def K1 : Set ℕ :=
  { k : ℕ | 1 ≤ k ∧ padicValNat 2 (k + 1) % 2 = 1 }

end NimD
