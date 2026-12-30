namespace nim_impure_family

/--
SPEC §1 の出力集合 `Σ_k := {⊤, ⊥} ⊔ {1, 2, ..., k}` を表現する型。

実装を単純化するため `k` に依存しない `Nat` を保持するが、`k ≥ 1` に対する
`L k n = .single q` では構成上必ず `1 ≤ q ≤ k` を満たす。
-/
inductive Label : Type where
  /-- `⊤`（有効な手が存在しない負け状態 / P-position） -/
  | top : Label
  /-- `⊥`（有効な手が 2 つ以上存在する状態） -/
  | bot : Label
  /-- `{q}`（唯一の有効手 `q ∈ {1, ..., k}` が存在する状態） -/
  | single (q : Nat) : Label
  deriving DecidableEq, Repr

/--
SPEC §1 の条件 `L_k(n - x) ∈ {⊤, x}` を判定するブール関数。
-/
def matchesLabel (x : Nat) : Label → Bool
  | .top => true
  | .single q => q == x
  | .bot => false

/--
逆順履歴 `hist = [L_k(n-1), L_k(n-2), ..., L_k(0)]` から、
SPEC §1 の集合 `A_k(n) := {x ∈ ℕ | 1 ≤ x ≤ min(n, k) ∧ L_k(n - x) ∈ {⊤, x}}` をリストとして計算する。

`i` は `List.range (Nat.min n k)` を動くため `0 ≤ i < min(n, k)` が成り立ち、
`x := i + 1` とすると必ず `1 ≤ x ≤ min(n, k) ≤ n` を満たす。
`hist` が逆順であるため `hist[i]?` は `L_k(n - (i + 1)) = L_k(n - x)` に対応する。
-/
def validMovesFrom (k n : Nat) (hist : List Label) : List Nat :=
  (List.range (Nat.min n k)).filterMap fun i =>
    let x := i + 1
    match hist[i]? with
    | some prev => if matchesLabel x prev then some x else none
    | none => none

/--
SPEC §1 の `|A_k(n)|` による場合分け：
- `|A_k(n)| = 0` なら `⊤`
- `A_k(n) = {q}` なら `q`
- `|A_k(n)| ≥ 2` なら `⊥`

`validMovesFrom` は重複のない `1, ..., min(n, k)` の部分列を返すため、
リストの長さがそのまま集合の濃度と一致する。
-/
def classifyMoves : List Nat → Label
  | [] => .top
  | [q] => .single q
  | _ :: _ :: _ => .bot

/--
`[L_k(n), L_k(n-1), ..., L_k(0)]` を `n` に関する構造再帰で計算する。

強再帰（整礎再帰）ではなく構造再帰を用いることで、カーネル内での簡約（`rfl` / `decide`）を容易にしている。
基底 `n = 0` では `[.top]`（すなわち `L_k(0) = ⊤`）。
-/
def labelHistoryRev (k : Nat) : Nat → List Label
  | 0 => [.top]
  | m + 1 =>
    let hist := labelHistoryRev k m
    let cur := classifyMoves (validMovesFrom k (m + 1) hist)
    cur :: hist

/--
SPEC §1 の関数 `L_k : ℕ → Σ_k`。
-/
def L (k n : Nat) : Label :=
  match labelHistoryRev k n with
  | cur :: _ => cur
  | [] => .top

/--
SPEC §1 の関数 `W_k : ℕ → Bool`（`W_k(n) = true ⇔ L_k(n) = ⊤`）。
-/
def W (k n : Nat) : Bool :=
  match L k n with
  | .top => true
  | _ => false

/--
SPEC §1 の「位置 `P` 以降で `T` が周期である」条件：
`∀ n ≥ P, f(n + T) = f(n)`。
-/
def IsPeriodFrom (f : Nat → Bool) (P T : Nat) : Prop :=
  ∀ n : Nat, P ≤ n → f (n + T) = f n

/--
SPEC §1 の有効な周期の集合 `{T ≥ 1 | ∃ P ∈ ℕ, ∀ n ≥ P, f(n + T) = f(n)}` のメンバーシップ述語。
-/
def IsValidPeriod (f : Nat → Bool) (T : Nat) : Prop :=
  0 < T ∧ ∃ P : Nat, IsPeriodFrom f P T

/--
SPEC §1 の最終周期性：
`∃ P ∈ ℕ, ∃ T ∈ ℕ, 0 < T ∧ ∀ n ≥ P, f(n + T) = f(n)`。
-/
def EventuallyPeriodic (f : Nat → Bool) : Prop :=
  ∃ P T : Nat, 0 < T ∧ IsPeriodFrom f P T

/--
SPEC §1 の最小周期 `T_0` の特徴付け（上界＝有効な周期であること、下界＝すべての有効な周期以下であること）。
Mathlib の `IsLeast (IsValidPeriod f) T₀` と同値。
-/
def IsMinPeriod (f : Nat → Bool) (T₀ : Nat) : Prop :=
  IsValidPeriod f T₀ ∧ ∀ T : Nat, IsValidPeriod f T → T₀ ≤ T

/--
SPEC §1 の最小前周期 `P_0`（与えられた周期 `T₀` に対する）の特徴付け（上界・下界の両方）。
Mathlib の `IsLeast (fun P => IsPeriodFrom f P T₀) P₀` と同値。
-/
def IsMinPreperiod (f : Nat → Bool) (T₀ P₀ : Nat) : Prop :=
  IsPeriodFrom f P₀ T₀ ∧ ∀ P : Nat, IsPeriodFrom f P T₀ → P₀ ≤ P

end nim_impure_family
