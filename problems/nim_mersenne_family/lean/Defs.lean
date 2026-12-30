import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Interval.Finset.Nat

namespace nim_mersenne_family

/--
SPEC 1「対象と定義域」の値域 Σ_k := {⊤, ⊥} ∪ {1, 2, …, k}。
`uniq q` は唯一の勝ち手 `q` を表す。型を `k` に依存させないことで、
再帰定義と決定可能等号を簡潔に保つ（実際に `L k n` が返す `uniq q` は
常に `1 ≤ q ≤ k` を満たす）。
-/
inductive State : Type
  | top : State
  | bot : State
  | uniq : ℕ → State
  deriving DecidableEq, Repr

/--
SPEC 1「対象と定義域」：候補手集合 `A_k(n)` の濃度に応じて `State` を返す補助関数。
- `|A| = 0` のとき `State.top`
- `|A| = 1` のとき `A = {q}` となる唯一の元 `q` に対して `State.uniq q`
- `|A| ≥ 2` のとき `State.bot`
-/
def stateOfMoves (A : Finset ℕ) : State :=
  if h0 : A.card = 0 then
    State.top
  else if h1 : A.card = 1 then
    State.uniq (A.min' (Finset.card_pos.mp (by omega)))
  else
    State.bot

/--
SPEC 1「対象と定義域」：強再帰列 `L_k : ℕ → Σ_k`。
- `L k 0 = State.top`
- `n ≥ 1` に対し、`A_k(n) := {x ∈ [1, min n k] | L k (n - x) = top ∨ L k (n - x) = uniq x}`
  とし、`stateOfMoves (A_k(n))` を返す。

自然数の切り捨て減算を避けるため、フィルタ内で `1 ≤ x ∧ x ≤ n + 1` を確認する
（`Finset.Icc 1 (min (n + 1) k)` の元では常に成立する）。
-/
def L (k : ℕ) : ℕ → State
  | 0 => State.top
  | n + 1 =>
    let A : Finset ℕ :=
      (Finset.Icc 1 (min (n + 1) k)).filter (fun x =>
        if h : 1 ≤ x ∧ x ≤ n + 1 then
          let s : State := L k (n + 1 - x)
          s = State.top ∨ s = State.uniq x
        else False)
    stateOfMoves A
termination_by n => n
decreasing_by
  all_goals omega

/--
SPEC 1「対象と定義域」：勝ち負け指示列 `W_k : ℕ → Bool`。
`W k n = true ↔ L k n = State.top` を満たす（SPEC の `W_k(n) = 1` を `true` に対応）。
-/
def W (k : ℕ) (n : ℕ) : Bool :=
  match L k n with
  | State.top => true
  | State.bot => false
  | State.uniq _ => false

/--
SPEC 1「対象と定義域」：数列 `f : ℕ → Bool` が最終的に周期的（eventually periodic）
であることを表す述語。
-/
def EventuallyPeriodic (f : ℕ → Bool) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ ∃ P : ℕ, ∀ n : ℕ, P ≤ n → f (n + T) = f n

/--
SPEC 1「対象と定義域」：`W_k` の最小周期 `T_0(k)`（A1 採用：(a) 方式）。
`EventuallyPeriodic (W k)` が成り立つとき、
`min {T ≥ 1 | ∃ P ∈ ℕ, ∀ n ≥ P, W_k (n + T) = W_k n}` を返す。
成り立たない場合はジャンク値 `0` を返すため、`Problem.lean` では必ず
`EventuallyPeriodic (W k)` と併用する。
-/
noncomputable def minPeriod (k : ℕ) : ℕ :=
  open Classical in
  if h : EventuallyPeriodic (W k) then
    Nat.find h
  else
    0

/--
SPEC 1「対象と定義域」：`W_k` の最小前周期 `P_0(k)`（A1 採用：(a) 方式）。
`EventuallyPeriodic (W k)` が成り立つとき、`T_0(k) = minPeriod k` に対する
`min {P ∈ ℕ | ∀ n ≥ P, W_k (n + T_0(k)) = W_k n}` を返す。
成り立たない場合はジャンク値 `0` を返すため、`Problem.lean` では必ず
`EventuallyPeriodic (W k)` と併用する。
-/
noncomputable def minPreperiod (k : ℕ) : ℕ :=
  open Classical in
  if h : EventuallyPeriodic (W k) then
    Nat.find (Nat.find_spec h).2
  else
    0

/--
SPEC 1「主定理」：`W_k n = true` を満たす `n ∈ ℕ` を昇順に並べた列 `t_j`。
`Set.Infinite {n : ℕ | W k n = true}` のとき、`j ↦ winPos k j` は狭義単調増加で
`{n : ℕ | W k n = true}` をちょうど列挙する。
-/
noncomputable def winPos (k : ℕ) (j : ℕ) : ℕ :=
  Nat.nth (fun n : ℕ => W k n = true) j

end nim_mersenne_family
