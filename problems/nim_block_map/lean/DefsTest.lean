import Defs

set_option autoImplicit false

namespace nim_block_map

example : IsOddK 3 := ⟨by decide, by decide⟩
example : IsOddK 5 := ⟨by decide, by decide⟩
example : ¬ IsOddK 1 := fun ⟨h, _⟩ => absurd h (by decide)
example : ¬ IsOddK 4 := fun ⟨_, h⟩ => absurd h (by decide)

example : hParam 3 = 2 := rfl
example : hParam 5 = 3 := rfl

example (k : ℕ) : L k 0 = Label.top := L_zero k

example (k : ℕ) : W k 0 = 1 := by
  simp [W, L_zero]

example (S : Finset ℕ) : aSeq S 0 = 0 := aSeq_zero S

example : aSeq ∅ 1 = 1 := by
  rw [aSeq_pos ∅ 1 (by decide)]
  simp

example : aSeq ∅ 2 = 0 := by
  have h1 : aSeq ∅ 1 = 1 := by
    rw [aSeq_pos ∅ 1 (by decide)]
    simp
  rw [aSeq_pos ∅ 2 (by decide)]
  simp [h1]

example : dMap 3 ∅ = 4 := by
  have h1 : aSeq ∅ 1 = 1 := by
    rw [aSeq_pos ∅ 1 (by decide)]
    simp
  have h2 : aSeq ∅ 2 = 0 := by
    rw [aSeq_pos ∅ 2 (by decide)]
    simp [h1]
  simp [dMap, hParam, h2]

example : stateOrbit 3 0 = ∅ := rfl
example : stepOrbit 3 0 = dMap 3 ∅ := rfl

end nim_block_map
