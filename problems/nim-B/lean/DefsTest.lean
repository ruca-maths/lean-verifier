import NimB.Defs

namespace NimB

-- k = 1 の既知値: L_1(0) = top, L_1(1) = 1, L_1(2) = 1, L_1(3) = 1
example : label 1 0 = .top := rfl
example : label 1 1 = .single 1 := rfl
example : label 1 2 = .single 1 := rfl
example : label 1 3 = .single 1 := rfl
example : win 1 0 = true := rfl
example : win 1 1 = false := rfl
example : win 1 2 = false := rfl

-- k = 5 の初期値確認: L_5(0..9) = [top, 1, bot, 3, 4, 5, 3, top, bot, bot]
example : label 5 0 = .top := rfl
example : label 5 1 = .single 1 := rfl
example : label 5 2 = .bot := rfl
example : label 5 3 = .single 3 := rfl
example : label 5 4 = .single 4 := rfl
example : label 5 5 = .single 5 := rfl
example : label 5 6 = .single 3 := rfl
example : label 5 7 = .top := rfl
example : label 5 8 = .bot := rfl
example : label 5 9 = .bot := rfl
example : win 5 0 = true := rfl
example : win 5 7 = true := rfl

-- 非空虚性の確認: MainStatement の仮定を満たす対象 k = 5 ∈ K₁ \ {1} が存在する
theorem nonvacuity_k5 : ∃ k : ℕ, k ∈ K1 ∧ k ≠ 1 := by
  refine ⟨5, ?_, by decide⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by decide, ?_⟩
  change padicValNat 2 (5 + 1) % 2 = 1
  have h6 : (5 : ℕ) + 1 = 2 * 3 := by decide
  rw [h6, padicValNat.mul (by decide) (by decide),
      padicValNat.self (by decide),
      padicValNat.eq_zero_of_not_dvd (by decide)]
  decide

-- K₁ の所属・非所属の確認（k = 1 ∈ K₁, k = 2 ∉ K₁）
example : (1 : ℕ) ∈ K1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by decide, ?_⟩
  change padicValNat 2 2 % 2 = 1
  rw [padicValNat.self (by decide)]

example : (2 : ℕ) ∉ K1 := by
  intro ⟨_, h⟩
  change padicValNat 2 (2 + 1) % 2 = 1 at h
  have h0 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rw [show (2 : ℕ) + 1 = 3 by decide, h0] at h
  simp at h

end NimB
