import Mathlib

set_option autoImplicit false

namespace NimA
namespace L0007

/-- 状態ラベル Σ_k = {⊤, ⊥, 1, ..., k}（自然数で 1..k を表す） -/
inductive Label : Type where
  | top : Label
  | bot : Label
  | single : ℕ → Label
  deriving DecidableEq, Repr

/-- 着手 x が遷移先ラベル l において勝ち手（l ∈ {⊤, x}）かどうかの Bool 判定 -/
def isWinningMove (l : Label) (x : ℕ) : Bool :=
  match l with
  | .top => true
  | .single q => decide (q = x)
  | .bot => false

/-- 集合 A_k(n) の要素数からラベルを決定する（|A|=0 ⇒ ⊤, A={q} ⇒ q, |A|≥2 ⇒ ⊥） -/
def labelOfFinset (s : Finset ℕ) : Label :=
  match s.card with
  | 0 => .top
  | 1 => .single (s.sum id)
  | _ => .bot

/-- ラベル関数 L_k(n) の再帰定義 -/
def labelAt (k : ℕ) (n : ℕ) : Label :=
  match n with
  | 0 => .top
  | m + 1 =>
    labelOfFinset <|
      ((Finset.range (min (m + 1) k)).image (· + 1)).filter (fun x =>
        (if h : 0 < x ∧ x ≤ m + 1 then
          isWinningMove (labelAt k (m + 1 - x)) x
        else
          false) = true)
termination_by n
decreasing_by
  all_goals exact Nat.sub_lt (Nat.succ_pos _) h.1

/-- 集合 A_k(n) = {x ∈ {1, ..., min(n, k)} | L_k(n - x) ∈ {⊤, x}}（n ≥ 1; n = 0 では ∅） -/
def moveSet (k n : ℕ) : Finset ℕ :=
  ((Finset.range (min n k)).image (· + 1)).filter (fun x =>
    isWinningMove (labelAt k (n - x)) x = true)

/-- 初期勝敗列 W_k(n) = 1[L_k(n) = ⊤] -/
def W (k n : ℕ) : ℕ :=
  match labelAt k n with
  | .top => 1
  | .single _ => 0
  | .bot => 0

/-- 補題 L0007 の主張 -/
def Stmt : Prop :=
  (∀ (k n₀ : ℕ), 2 ≤ k →
    labelAt k n₀ = .top →
    labelAt k (n₀ + k + 1) = .top ∨ labelAt k (n₀ + k + 2) = .top) ∧
  (∀ (k : ℕ), 2 ≤ k →
    ∃ (P T : ℕ), 1 ≤ T ∧
      (∀ n : ℕ, P ≤ n → W k (n + T) = W k n) ∧
      (∃ n : ℕ, P ≤ n ∧ W k n = 1))

end L0007
end NimA
