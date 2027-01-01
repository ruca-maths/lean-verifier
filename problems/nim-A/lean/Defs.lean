import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace NimA

/-- SPEC: アルファベット Σ_k = {⊤, ⊥, 1, ..., k} の表現。
`top` は ⊤、`bot` は ⊥、`single q` は単一の手 q ∈ {1, ..., k} に対応する。 -/
inductive Label : Type where
  | top : Label
  | bot : Label
  | single : ℕ → Label
  deriving DecidableEq, Repr

/-- SPEC: 集合 A_k(n) の要素数からラベル L_k(n) を定める規則。
- |A_k(n)| = 0 なら ⊤
- A_k(n) = {q} なら q（自然数上の和 `s.sum id` は単元集合 {q} に対して計算可能に q を返す）
- |A_k(n)| ≥ 2 なら ⊥ -/
def labelOfFinset (s : Finset ℕ) : Label :=
  match s.card with
  | 0 => Label.top
  | 1 => Label.single (s.sum id)
  | _ => Label.bot

/-- SPEC: 各 k ≥ 1 に対する列 L_k : ℤ_{≥0} → Σ_k の強再帰定義。
- L_k(0) = ⊤
- n ≥ 1 に対し A_k(n) = { x ∈ {1, ..., min(n, k)} | L_k(n - x) ∈ {⊤, x} } を計算し `labelOfFinset` を適用する。
注：`k = 0` でも全域定義されているが、`MainStatement` および `K1` は `k ≥ 1` のみを対象とする。 -/
def labelAt (k : ℕ) : ℕ → Label
  | 0 => Label.top
  | n + 1 =>
    let A : Finset ℕ :=
      ((Finset.Icc 1 (min (n + 1) k)).attach.filter (fun ⟨x, hx⟩ =>
        have hx' : 1 ≤ x ∧ x ≤ min (n + 1) k := Finset.mem_Icc.mp hx
        have : n + 1 - x < n + 1 := by omega
        (match labelAt k (n + 1 - x) with
        | Label.top => true
        | Label.single q => decide (q = x)
        | Label.bot => false : Bool))).image Subtype.val
    labelOfFinset A
termination_by n => n
decreasing_by
  · omega
  · have := (Finset.mem_Icc.mp a.2).1
    omega

/-- SPEC: n ≥ 1 に対する集合 A_k(n) = { x ∈ {1, ..., min(n, k)} | L_k(n - x) ∈ {⊤, x} }。
n = 0 のときは空集合。 -/
def moveSet (k n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (min n k)).filter (fun x =>
    (match labelAt k (n - x) with
    | Label.top => true
    | Label.single q => decide (q = x)
    | Label.bot => false : Bool))

/-- SPEC: 初期勝敗列 W_k : ℤ_{≥0} → {0, 1}。
L_k(n) = ⊤ のとき 1、それ以外のとき 0。 -/
def W (k n : ℕ) : ℕ :=
  if labelAt k n = Label.top then 1 else 0

/-- SPEC (A-2): パラメータ k に対する後手必勝集合 P_0(k) = { n ∈ ℤ_{≥0} | L_k(n) = ⊤ }。 -/
def P0Set (k : ℕ) : Set ℕ :=
  { n : ℕ | labelAt k n = Label.top }

/-- SPEC (A-1(a)): 集合 K_1 = { k ∈ ℤ_{≥1} | v_2(k + 1) ≡ 1 (mod 2) }。
2 進付値 `padicValNat 2 (k + 1)` を使用。`k ≥ 1` のとき `k + 1 ≥ 2 > 0` のためジャンク値には達しない。 -/
def K1 : Set ℕ :=
  { k : ℕ | 1 ≤ k ∧ padicValNat 2 (k + 1) % 2 = 1 }

end NimA
