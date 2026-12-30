import Defs
import Problem

namespace nim_impure_family

-- k = 1: L_1 = [⊤, 1, 1, 1, ...], W_1 = [true, false, false, false, ...]
example : L 1 0 = .top := rfl
example : L 1 1 = .single 1 := rfl
example : L 1 2 = .single 1 := rfl
example : L 1 3 = .single 1 := rfl
example : W 1 0 = true := rfl
example : W 1 1 = false := rfl
example : W 1 2 = false := rfl
example : W 1 3 = false := rfl

-- k = 2: L_2 = [⊤, 1, ⊥, ⊤, 1, ⊥, ...], W_2 = [true, false, false, true, false, false, ...]
example : L 2 0 = .top := rfl
example : L 2 1 = .single 1 := rfl
example : L 2 2 = .bot := rfl
example : L 2 3 = .top := rfl
example : L 2 4 = .single 1 := rfl
example : L 2 5 = .bot := rfl
example : W 2 0 = true := rfl
example : W 2 1 = false := rfl
example : W 2 2 = false := rfl
example : W 2 3 = true := rfl

-- k = 3: L_3 = [⊤, 1, ⊥, 3, ⊤, ...], W_3 = [true, false, false, false, true, ...]
example : L 3 0 = .top := rfl
example : L 3 1 = .single 1 := rfl
example : L 3 2 = .bot := rfl
example : L 3 3 = .single 3 := rfl
example : L 3 4 = .top := rfl
example : W 3 0 = true := rfl
example : W 3 1 = false := rfl
example : W 3 2 = false := rfl
example : W 3 3 = false := rfl
example : W 3 4 = true := rfl

-- パラメータ範囲の非空虚さ（t = 0 のとき k = 7223 ≥ 1）
example : 7223 + 8192 * 0 = 7223 := rfl
example : 0 < 7223 + 8192 * 0 := by decide

-- 周期性・最小周期・最小前周期の述語が充足可能であることの確認（f(n) := (n == 0)）
example : IsPeriodFrom (fun n => n == 0) 1 1 := by
  intro n hn
  cases n with
  | zero => cases hn
  | succ m => rfl

example : IsMinPeriod (fun n => n == 0) 1 := by
  refine ⟨⟨Nat.zero_lt_one, 1, ?_⟩, ?_⟩
  · intro n hn
    cases n with
    | zero => cases hn
    | succ m => rfl
  · intro T hT
    exact hT.1

example : IsMinPreperiod (fun n => n == 0) 1 1 := by
  refine ⟨?_, ?_⟩
  · intro n hn
    cases n with
    | zero => cases hn
    | succ m => rfl
  · intro P hP
    cases P with
    | zero =>
      have h0 := hP 0 (Nat.le_refl 0)
      cases h0
    | succ m =>
      exact Nat.succ_le_succ (Nat.zero_le m)

end nim_impure_family
