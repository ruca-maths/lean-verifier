import Mathlib.Data.Nat.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Nat.Digits

set_option autoImplicit false

namespace nim_block_map

/-- 奇数パラメータ k ≥ 3 の条件（Odd の import 漏れを避けるため明示的に定義） -/
def IsOddK (k : ℕ) : Prop :=
  3 ≤ k ∧ k % 2 = 1

/-- 半幅パラメータ h = (k + 1) / 2 -/
def hParam (k : ℕ) : ℕ :=
  (k + 1) / 2

/-- ラベル集合 Σ_k = {⊤, ⊥} ∪ {1, …, k} の上位型 -/
inductive Label : Type
  | top : Label
  | bot : Label
  | val (x : ℕ) : Label
  deriving DecidableEq, Repr

/-- 候補集合 A からラベルへの写像：|A|=0 ↦ ⊤, A={q} ↦ q, |A|≥2 ↦ ⊥ -/
noncomputable def labelOfSet (A : Finset ℕ) : Label :=
  if A.card = 0 then Label.top
  else if h : A.card = 1 then Label.val (Finset.card_eq_one.mp h).choose
  else Label.bot

/-- ラベル列 L_k : ℕ → Label（WellFounded.fix による強再帰定義） -/
noncomputable def L (k : ℕ) : ℕ → Label :=
  WellFounded.fix Nat.lt_wfRel.wf fun n ih =>
    if n = 0 then Label.top
    else
      let A : Finset ℕ :=
        (Finset.Icc 1 (min n k)).filter fun x =>
          if hx : 1 ≤ x ∧ x ≤ n then
            let hm : n - x < n :=
              Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hx.1 hx.2)) hx.1
            ih (n - x) hm = Label.top ∨ ih (n - x) hm = Label.val x
          else False
      labelOfSet A

theorem L_zero (k : ℕ) : L k 0 = Label.top := by
  rw [L, WellFounded.fix_eq]
  simp

/-- 勝ち負け指示列 W_k(n) = 1 ↔ L_k(n) = ⊤ -/
noncomputable def W (k n : ℕ) : ℕ :=
  if L k n = Label.top then 1 else 0

/-- 状態集合 S(k, t) ⊆ {1, …, k} -/
noncomputable def stateSet (k t : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Icc 1 k).filter fun i =>
    ∃ x ∈ Finset.Icc (i + 1) k,
      x ≤ t + i ∧ (L k (t + i - x) = Label.top ∨ L k (t + i - x) = Label.val x)

/-- 状態 S から定まる補助ビット列 a_j（j=0 で 0, j≥1 で再帰定義） -/
def aSeq (S : Finset ℕ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun j ih =>
    if hj : j = 0 then 0
    else if j ∉ S ∧
      (j % 2 = 1 ∨ ih (j / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hj) (Nat.lt_succ_self 1)) = 0)
    then 1 else 0

theorem aSeq_zero (S : Finset ℕ) : aSeq S 0 = 0 := by
  rw [aSeq, WellFounded.fix_eq]
  simp

theorem aSeq_pos (S : Finset ℕ) (j : ℕ) (hj : j ≠ 0) :
    aSeq S j =
      if j ∉ S ∧ (j % 2 = 1 ∨ aSeq S (j / 2) = 0) then 1 else 0 := by
  conv_lhs => rw [aSeq, WellFounded.fix_eq]
  simp [hj, aSeq]

/-- ステップ長写像 d_k(S) = k + 1 + a_h -/
def dMap (k : ℕ) (S : Finset ℕ) : ℕ :=
  k + 1 + aSeq S (hParam k)

/-- 状態遷移写像 F_k : 𝒫({1,…,k}) → 𝒫({1,…,k}) -/
def FMap (k : ℕ) (S : Finset ℕ) : Finset ℕ :=
  let d := dMap k S
  let h := hParam k
  let base := (Finset.Icc 1 k).filter fun i =>
    (d + i) % 2 = 0 ∧ (d + i) / 2 ≤ k ∧ aSeq S ((d + i) / 2) = 1
  if d = k + 2 then base ∪ {h - 1} else base

/-- 状態軌道 S_0 = ∅, S_{m+1} = F_k(S_m) -/
def stateOrbit (k : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | m + 1 => FMap k (stateOrbit k m)

/-- ステップ長軌道 d_m = d_k(S_m) -/
def stepOrbit (k m : ℕ) : ℕ :=
  dMap k (stateOrbit k m)

/-- 前周期 p・周期 T ≥ 1 をもつ終局周期性 -/
def IsEventuallyPeriodicWith {α : Type*} (f : ℕ → α) (p T : ℕ) : Prop :=
  1 ≤ T ∧ ∀ n : ℕ, p ≤ n → f (n + T) = f n

/-- 終局周期性の存在 -/
def EventuallyPeriodic {α : Type*} (f : ℕ → α) : Prop :=
  ∃ p T : ℕ, IsEventuallyPeriodicWith f p T

/-- 最小周期（非周期列での sInf ∅ = 0 退化は AllEventuallyPeriodic で防止） -/
noncomputable def minPeriod {α : Type*} (f : ℕ → α) : ℕ :=
  sInf { T : ℕ | ∃ p : ℕ, IsEventuallyPeriodicWith f p T }

/-- 最小前周期（非周期列での sInf ∅ = 0 退化は AllEventuallyPeriodic で防止） -/
noncomputable def minPreperiod {α : Type*} (f : ℕ → α) : ℕ :=
  sInf { p : ℕ | ∃ T : ℕ, IsEventuallyPeriodicWith f p T }

/-- 勝ち負け列 W_k の最小周期・最小前周期 -/
noncomputable def T0 (k : ℕ) : ℕ := minPeriod (W k)
noncomputable def P0 (k : ℕ) : ℕ := minPreperiod (W k)

/-- ラベル列 L_k の最小周期・最小前周期 -/
noncomputable def T (k : ℕ) : ℕ := minPeriod (L k)
noncomputable def P (k : ℕ) : ℕ := minPreperiod (L k)

/-- ステップ長軌道 d_m の最小周期・最小前周期 -/
noncomputable def Td (k : ℕ) : ℕ := minPeriod (stepOrbit k)
noncomputable def Pd (k : ℕ) : ℕ := minPreperiod (stepOrbit k)

/-- 状態軌道 S_m の最小周期・最小前周期 -/
noncomputable def lam (k : ℕ) : ℕ := minPeriod (stateOrbit k)
noncomputable def mu (k : ℕ) : ℕ := minPreperiod (stateOrbit k)

/-- 状態軌道の最小周期 N(k) = lam k（AMB-05 採用案 A・04_fidelity_judge 推奨反映） -/
noncomputable def N (k : ℕ) : ℕ := lam k

/-- 全対象列の終局周期性（sInf ∅ = 0 退化防止の前提） -/
def AllEventuallyPeriodic : Prop :=
  ∀ k : ℕ, IsOddK k →
    EventuallyPeriodic (L k) ∧
    EventuallyPeriodic (W k) ∧
    EventuallyPeriodic (stateOrbit k) ∧
    EventuallyPeriodic (stepOrbit k)

/-- 補題 0：L_k(t) = ⊤ から次ブロックへの遷移規則 -/
def Lemma0 : Prop :=
  ∀ k t : ℕ, IsOddK k → L k t = Label.top →
    let S := stateSet k t
    let d := dMap k S
    (∀ j ∈ Finset.Icc 1 k,
      (aSeq S j = 1 ↔ L k (t + j) = Label.val j) ∧
      (aSeq S j = 0 ↔ L k (t + j) = Label.bot)) ∧
    ((d = k + 1 ∨ d = k + 2) ∧
      L k (t + d) = Label.top ∧
      ∀ j ∈ Finset.Icc 1 (d - 1), L k (t + j) ≠ Label.top) ∧
    (stateSet k (t + d) = FMap k S)

/-- 設問 (1a)：上位ビット (a_h, …, a_k) の一致による d_k, F_k の決定性 -/
def Question1a : Prop :=
  ∀ k : ℕ, IsOddK k →
    ∀ S₁ S₂ : Finset ℕ, S₁ ⊆ Finset.Icc 1 k → S₂ ⊆ Finset.Icc 1 k →
      (∀ j ∈ Finset.Icc (hParam k) k, aSeq S₁ j = aSeq S₂ j) →
      dMap k S₁ = dMap k S₂ ∧ FMap k S₁ = FMap k S₂

/--
設問 (1b) の合流条件：F_k(S₁) = F_k(S₂) の必要十分条件。
- a_h(S₁) = a_h(S₂) = 0 のとき：j ∈ [h+1, k] の全ビットが一致。
- a_h(S₁) = a_h(S₂) = 1 のとき：d = k+2 かつ h 偶数の場合に j = 3h/2 が {h-1} に吸収されるため、そのビットを除き一致。
- a_h(S₁) ≠ a_h(S₂) のとき：h が奇数である必要があり、a_h = 1 側のベース集合が空（F_k = {h-1}）かつ a_h = 0 側も j = (3h-1)/2 のみ 1（F_k = {h-1}）の場合に限る。
-/
def ConfluenceCond (k : ℕ) (S₁ S₂ : Finset ℕ) : Prop :=
  let h := hParam k
  (aSeq S₁ h = 0 ∧ aSeq S₂ h = 0 ∧
    ∀ j ∈ Finset.Icc (h + 1) k, aSeq S₁ j = aSeq S₂ j) ∨
  (aSeq S₁ h = 1 ∧ aSeq S₂ h = 1 ∧
    ∀ j ∈ Finset.Icc (h + 1) k, (h % 2 = 0 → j ≠ 3 * h / 2) → aSeq S₁ j = aSeq S₂ j) ∨
  (h % 2 = 1 ∧ aSeq S₁ h = 0 ∧ aSeq S₂ h = 1 ∧
    aSeq S₁ ((3 * h - 1) / 2) = 1 ∧
    (∀ j ∈ Finset.Icc (h + 1) k, j ≠ (3 * h - 1) / 2 → aSeq S₁ j = 0) ∧
    (∀ j ∈ Finset.Icc (h + 1) k, aSeq S₂ j = 0)) ∨
  (h % 2 = 1 ∧ aSeq S₁ h = 1 ∧ aSeq S₂ h = 0 ∧
    aSeq S₂ ((3 * h - 1) / 2) = 1 ∧
    (∀ j ∈ Finset.Icc (h + 1) k, j ≠ (3 * h - 1) / 2 → aSeq S₂ j = 0) ∧
    (∀ j ∈ Finset.Icc (h + 1) k, aSeq S₁ j = 0))

/-- 設問 (1b)：F_k の合流性の必要十分条件 -/
def Question1b : Prop :=
  ∀ k : ℕ, IsOddK k →
    ∀ S₁ S₂ : Finset ℕ, S₁ ⊆ Finset.Icc 1 k → S₂ ⊆ Finset.Icc 1 k →
      (FMap k S₁ = FMap k S₂ ↔ ConfluenceCond k S₁ S₂)

/-- 設問 (2a)：W_k の純周期性とステップ長軌道 d_m の純周期性の同値性 -/
def Question2a : Prop :=
  ∀ k : ℕ, IsOddK k →
    (P0 k = 0 ↔ Pd k = 0) ∧
    (Pd k = 0 ↔ ∃ T : ℕ, 1 ≤ T ∧ ∀ m : ℕ, stepOrbit k (m + T) = stepOrbit k m)

/-- 設問 (2b) 用独立定義：2値純周期族（オープンエンド課題のため MainStatement には含めない） -/
def IsBinaryPurePeriodicFamily (K : ℕ → Prop) : Prop :=
  (∀ k : ℕ, K k → IsOddK k) ∧
  (∀ k : ℕ, K k → P0 k = 0) ∧
  (∀ M : ℕ, ∃ k : ℕ, M < k ∧ K k)

/--
設問 (3) 用独立命題：N(k) の多項式上界（真偽決定対象のため MainStatement には含めず、
後続の探索で PolyBoundN または ¬ PolyBoundN として独立に検証する）。
-/
def PolyBoundN : Prop :=
  ∃ C α : ℕ, ∀ k : ℕ, IsOddK k → N k ≤ C * k ^ α

/-- 設問 (4)：P_0(k) と P(k) の乖離の構造条件および実際に乖離する奇数 k の存在 -/
def Question4 : Prop :=
  (∀ k : ℕ, IsOddK k →
    P0 k ≤ P k ∧
    (Pd k < mu k →
      ∃ m : ℕ, Pd k ≤ m ∧
        stepOrbit k (m + Td k) = stepOrbit k m ∧
        stateOrbit k (m + Td k) ≠ stateOrbit k m)) ∧
  (∃ k : ℕ, IsOddK k ∧ P0 k < P k)

end nim_block_map
