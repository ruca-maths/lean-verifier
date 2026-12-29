import NimB.Statements.L0003

set_option autoImplicit false

namespace NimB

theorem L0003 : L0003.Stmt := by
  -- S1: f, M, T0 と仮定の導入
  intro f M T0 _hT0 hshift hex
  -- S2: 背理法のため IsPurelyPeriodic f を仮定
  intro hpp
  rcases hpp with ⟨T, hT, hper⟩
  -- S3〜S8: s に関する帰納法で ∀ x s : ℕ, f (x + s * T) = f x
  have hper_mul : ∀ (x s : ℕ), f (x + s * T) = f x := by
    intro x s
    induction s with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
    | succ s ih =>
      have hstep : x + (s + 1) * T = (x + s * T) + T := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      rw [hstep, hper (x + s * T), ih]
  -- S9: 仮定 (2) より n0, r を取り出す
  rcases hex with ⟨n0, r, _hr, hne⟩
  -- S10〜S11: M ≤ n0 + M * T
  have hM_le_MT : M ≤ M * T := by
    have h1 : M * 1 ≤ M * T := Nat.mul_le_mul_left M hT
    rw [Nat.mul_one] at h1
    exact h1
  have hM_le : M ≤ n0 + M * T :=
    Nat.le_trans hM_le_MT (Nat.le_add_left (M * T) n0)
  -- S12〜S17: k に関する帰納法で ∀ y k : ℕ, M ≤ y → f (y + k * T0) = f y
  have hshift_mul : ∀ (y k : ℕ), M ≤ y → f (y + k * T0) = f y := by
    intro y k hy
    induction k with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
    | succ k ih =>
      have hstep : y + (k + 1) * T0 = (y + k * T0) + T0 := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      have hy_step : M ≤ y + k * T0 :=
        Nat.le_trans hy (Nat.le_add_right y (k * T0))
      rw [hstep, hshift (y + k * T0) hy_step, ih]
  -- S18: f n0 = f (n0 + M * T)
  have h18 : f n0 = f (n0 + M * T) :=
    (hper_mul n0 M).symm
  -- S19: f (n0 + M * T) = f ((n0 + M * T) + r * T0)
  have h19 : f (n0 + M * T) = f ((n0 + M * T) + r * T0) :=
    (hshift_mul (n0 + M * T) r hM_le).symm
  -- S20〜S21: f ((n0 + M * T) + r * T0) = f (n0 + r * T0)
  have hcomm : (n0 + M * T) + r * T0 = (n0 + r * T0) + M * T :=
    Nat.add_right_comm n0 (M * T) (r * T0)
  have h21 : f ((n0 + M * T) + r * T0) = f (n0 + r * T0) := by
    rw [hcomm]
    exact hper_mul (n0 + r * T0) M
  -- S22〜S23: 推移律で f n0 = f (n0 + r * T0) を得て hne と矛盾
  have heq : f n0 = f (n0 + r * T0) :=
    Eq.trans h18 (Eq.trans h19 h21)
  exact hne heq

end NimB
