import Mathlib

namespace NimB

/--
圧縮ラベルのアルファベット $\Sigma_k = \{\top, \bot\} \sqcup \{1, \dots, k\}$ を表す型。
依存型の煩雑さを避けるため `single` の引数は `ℕ` とし、
`label k n` の到達可能な値が常に `1 ≤ q ≤ k` に収まることは定義の構造から従う。
SPEC 第2節の $\Sigma_k$ に対応。
-/
inductive Label : Type where
  | top : Label
  | bot : Label
  | single (q : ℕ) : Label
  deriving DecidableEq, Repr

/--
候補集合 $A_k(n)$ の所属条件 $L_k(n - x) \in \{\top, x\}$ を判定する補助関数。
SPEC 第2節の $A_k(n)$ の条件に対応。
-/
def isValidCandidate (x : ℕ) (l : Label) : Bool :=
  match l with
  | .top => true
  | .single q => if q = x then true else false
  | .bot => false

/--
逆順履歴の先頭から取り出した `[L_k(n-1), ..., L_k(n - min(n, k))]` を走査し、
候補集合 $A_k(n)$ の濃度（0 / 1 / 2以上）に応じて次のラベルを返す補助関数。
リスト長に関する構造的再帰により O(k) かつ計算可能に定義している。
-/
def nextLabelAux : List Label → ℕ → Option ℕ → Label
  | [], _, none => .top
  | [], _, some q => .single q
  | l :: ls, x, acc =>
    if isValidCandidate x l then
      match acc with
      | none => nextLabelAux ls (x + 1) (some x)
      | some _ => .bot
    else
      nextLabelAux ls (x + 1) acc

/--
$L_k$ の逆順履歴 `[L_k(n), L_k(n-1), ..., L_k(0)]` を返す補助関数。
$n$ に関する構造的再帰で計算可能に定義している。
-/
def labelRevHist (k : ℕ) : ℕ → List Label
  | 0 => [.top]
  | n + 1 =>
    let prev := labelRevHist k n
    nextLabelAux (prev.take k) 1 none :: prev

/--
圧縮ラベル列 $L_k : \mathbb{Z}_{\ge 0} \to \Sigma_k$。
SPEC 第2節の $L_k(0) := \top$ および $n \ge 1$ に対する漸化式に対応。
-/
def label (k n : ℕ) : Label :=
  match labelRevHist k n with
  | l :: _ => l
  | [] => .top

/--
初期勝敗列 $W_k(n) := \mathbf{1}[L_k(n) = \top]$（`Bool` 値表現）。
SPEC 第2節の $W_k$ に対応。
-/
def win (k n : ℕ) : Bool :=
  match label k n with
  | .top => true
  | _ => false

/--
2-進付値 $v_2(m)$（Mathlib v4.14.0 の `padicValNat 2 m` を使用）。
SPEC 第2節の $v_2$ に対応。
-/
def v2 (m : ℕ) : ℕ := padicValNat 2 m

/--
部分集合 $K_1 := \{ k \in \mathbb{Z}_{\ge 1} \mid v_2(k + 1) \equiv 1 \pmod 2 \}$。
SPEC 第1節・第3節（解釈決定 A1, A6）に対応。
-/
def K1 : Set ℕ :=
  { k : ℕ | 1 ≤ k ∧ v2 (k + 1) % 2 = 1 }

/--
列 $f : \mathbb{N} \to \alpha$ が純周期的であること：
$\exists T \in \mathbb{Z}_{\ge 1},\ \forall n \in \mathbb{Z}_{\ge 0},\ f(n + T) = f(n)$。
SPEC 第2節の純周期性および解釈決定 A5 に対応。
-/
def IsPurelyPeriodic {α : Type*} (f : ℕ → α) : Prop :=
  ∃ T : ℕ, 0 < T ∧ Function.Periodic f T

end NimB
