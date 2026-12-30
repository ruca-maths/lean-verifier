import nim_mersenne_family.Defs
import nim_mersenne_family.Problem

namespace nim_mersenne_family

private lemma L_one (k : ℕ) (hk : 1 ≤ k) : L k 1 = State.uniq 1 := by
  rw [L]
  dsimp only
  have hA :
      ((Finset.Icc 1 (min (0 + 1) k)).filter (fun x =>
        if _h : 1 ≤ x ∧ x ≤ 0 + 1 then
          let s : State := L k (0 + 1 - x)
          s = State.top ∨ s = State.uniq x
        else False)) = {1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · intro ⟨⟨h1, h2⟩, _⟩
      omega
    · intro hx
      subst hx
      refine ⟨by omega, ?_⟩
      simp [L]
  rw [hA]
  simp [stateOfMoves]

private lemma L_one_two : L 1 2 = State.uniq 1 := by
  rw [L]
  dsimp only
  have hA :
      ((Finset.Icc 1 (min (1 + 1) 1)).filter (fun x =>
        if _h : 1 ≤ x ∧ x ≤ 1 + 1 then
          let s : State := L 1 (1 + 1 - x)
          s = State.top ∨ s = State.uniq x
        else False)) = {1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · intro ⟨⟨h1, h2⟩, _⟩
      omega
    · intro hx
      subst hx
      refine ⟨by omega, ?_⟩
      have h1 : L 1 1 = State.uniq 1 := L_one 1 le_rfl
      simp [h1]
  rw [hA]
  simp [stateOfMoves]

private lemma L_two_of_two_le (k : ℕ) (hk : 2 ≤ k) : L k 2 = State.bot := by
  rw [L]
  dsimp only
  have hA :
      ((Finset.Icc 1 (min (1 + 1) k)).filter (fun x =>
        if _h : 1 ≤ x ∧ x ≤ 1 + 1 then
          let s : State := L k (1 + 1 - x)
          s = State.top ∨ s = State.uniq x
        else False)) = {1, 2} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨⟨h1, h2⟩, _⟩
      omega
    · intro hx
      rcases hx with rfl | rfl
      · refine ⟨by omega, ?_⟩
        have h1 : L k 1 = State.uniq 1 := L_one k (by omega)
        simp [h1]
      · refine ⟨by omega, ?_⟩
        simp [L]
  rw [hA]
  have hcard : ({1, 2} : Finset ℕ).card = 2 := by decide
  simp [stateOfMoves, hcard]

-- k = 1 の初項確認: L_1(0) = ⊤, L_1(1) = 1, L_1(2) = 1
example : L 1 0 = State.top := by rw [L]
example : L 1 1 = State.uniq 1 := L_one 1 le_rfl
example : L 1 2 = State.uniq 1 := L_one_two
example : W 1 0 = true := by simp [W, L]
example : W 1 1 = false := by simp [W, L_one 1 le_rfl]

-- k = 7 の初項確認: L_7(0) = ⊤, L_7(1) = 1, L_7(2) = ⊥
example : L 7 0 = State.top := by rw [L]
example : L 7 1 = State.uniq 1 := L_one 7 (by omega)
example : L 7 2 = State.bot := L_two_of_two_le 7 (by omega)
example : W 7 0 = true := by simp [W, L]
example : W 7 1 = false := by simp [W, L_one 7 (by omega)]
example : W 7 2 = false := by simp [W, L_two_of_two_le 7 (by omega)]

-- k = 31 の初項確認: L_31(0) = ⊤, L_31(1) = 1, L_31(2) = ⊥
example : L 31 0 = State.top := by rw [L]
example : L 31 1 = State.uniq 1 := L_one 31 (by omega)
example : L 31 2 = State.bot := L_two_of_two_le 31 (by omega)
example : W 31 0 = true := by simp [W, L]
example : W 31 1 = false := by simp [W, L_one 31 (by omega)]
example : W 31 2 = false := by simp [W, L_two_of_two_le 31 (by omega)]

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
