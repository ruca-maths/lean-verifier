import nim_mersenne_family.Defs
import nim_mersenne_family.Problem

namespace nim_mersenne_family

-- k = 1 の初項確認: L_1(0) = ⊤, L_1(1) = 1, L_1(2) = 1
example : L 1 0 = State.top := by decide
example : L 1 1 = State.uniq 1 := by decide
example : L 1 2 = State.uniq 1 := by decide
example : W 1 0 = true := by decide
example : W 1 1 = false := by decide

-- k = 7 の初項確認: L_7 = [⊤, 1, ⊥, 3, 4, 5, ⊥, 7, 4, ⊤, ...]
example : L 7 0 = State.top := by decide
example : L 7 1 = State.uniq 1 := by decide
example : L 7 2 = State.bot := by decide
example : L 7 3 = State.uniq 3 := by decide
example : W 7 0 = true := by decide
example : W 7 1 = false := by decide
example : W 7 2 = false := by decide

-- k = 31 の初項確認: L_31 = [⊤, 1, ⊥, 3, ...]
example : L 31 0 = State.top := by decide
example : L 31 1 = State.uniq 1 := by decide
example : L 31 2 = State.bot := by decide
example : L 31 3 = State.uniq 3 := by decide
example : W 31 0 = true := by decide
example : W 31 1 = false := by decide

/--
`MainStatement` の仮定を満たす対象（`L = 2, m = 1, k = 31`）が
存在することの確認（空虚性の検査）。
-/
theorem main_hypotheses_nonvacuous :
    ∃ (L m k : ℕ),
      2 ≤ L ∧
      m % 4 = 1 ∧
      k + 1 = 2 ^ (2 * L + 1) * m :=
  ⟨2, 1, 31, by decide⟩

end nim_mersenne_family
