import NimA.Defs
import NimA.Problem

namespace NimA

/-! ## 1. `labelOfFinset` の基本動作確認 -/

example : labelOfFinset (∅ : Finset ℕ) = Label.top := by decide
example : labelOfFinset ({3} : Finset ℕ) = Label.single 3 := by decide
example : labelOfFinset ({1, 2} : Finset ℕ) = Label.bot := by decide

/-! ## 2. 初期値チェック (k = 1) -/

example : labelAt 1 0 = Label.top := by
  rw [labelAt]

example : labelAt 1 1 = Label.single 1 := by
  rw [labelAt]
  decide

example : labelAt 1 2 = Label.single 1 := by
  rw [labelAt]
  simp [labelAt]
  decide

example : W 1 0 = 1 := by
  simp [W, labelAt]

example : W 1 1 = 0 := by
  simp [W, labelAt]
  decide

/-! ## 3. 初期値チェック (k = 5) -/

example : labelAt 5 0 = Label.top := by
  rw [labelAt]

example : labelAt 5 1 = Label.single 1 := by
  rw [labelAt]
  decide

example : labelAt 5 2 = Label.bot := by
  rw [labelAt]
  simp [labelAt]
  decide

/-! ## 4. K_1 の非空性および MainStatement の仮定を満たす例 (k = 5 ∈ K_1 \ {1}) -/

private lemma padicValNat_two_six : padicValNat 2 6 = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h6 : (6 : ℕ) = 2 * 3 := by decide
  rw [h6, padicValNat.mul (by decide) (by decide),
      padicValNat.self (by decide),
      padicValNat.eq_zero_of_not_dvd (by decide)]

example : (5 : ℕ) ∈ K1 \ ({1} : Set ℕ) := by
  refine ⟨⟨by decide, ?_⟩, by decide⟩
  simpa using congrArg (· % 2) padicValNat_two_six

/-! ## 5. K_1 の境界・除外値例 (k = 1 ∈ K_1, k = 2 ∉ K_1, k = 3 ∉ K_1, k = 7 ∈ K_1 \ {1}) -/

example : (1 : ℕ) ∈ K1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by decide, ?_⟩
  simp [padicValNat.self]

example : (2 : ℕ) ∉ K1 := by
  intro h
  have h0 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have := h.2
  simp [h0] at this

example : (3 : ℕ) ∉ K1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h
  have h4 : padicValNat 2 4 = 2 := by
    have : (4 : ℕ) = 2 ^ 2 := by decide
    rw [this, padicValNat.prime_pow]
  have := h.2
  simp [h4] at this

example : (7 : ℕ) ∈ K1 \ ({1} : Set ℕ) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h8 : padicValNat 2 8 = 3 := by
    have : (8 : ℕ) = 2 ^ 3 := by decide
    rw [this, padicValNat.prime_pow]
  refine ⟨⟨by decide, ?_⟩, by decide⟩
  simp [h8]

end NimA
