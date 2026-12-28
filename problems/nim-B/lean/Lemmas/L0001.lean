import NimB.Statements.L0001

set_option autoImplicit false

namespace NimB

theorem L0001 : L0001.Stmt := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : 1 ≤ (55 : ℕ) := by decide
  have hne : (55 : ℕ) ≠ 1 := by decide
  have h56 : (55 : ℕ) + 1 = 2 * (2 * (2 * 7)) := by decide
  have h7 : padicValNat 2 7 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have h2 : padicValNat 2 2 = 1 := padicValNat.self (by decide)
  have hv14 : padicValNat 2 (2 * 7) = 1 := by
    rw [padicValNat.mul (by decide) (by decide), h2, h7]
  have hv28 : padicValNat 2 (2 * (2 * 7)) = 2 := by
    rw [padicValNat.mul (by decide) (by decide), h2, hv14]
  have hv56 : padicValNat 2 (2 * (2 * (2 * 7))) = 3 := by
    rw [padicValNat.mul (by decide) (by decide), h2, hv28]
  have hv : v2 ((55 : ℕ) + 1) = 3 := by
    change padicValNat 2 ((55 : ℕ) + 1) = 3
    rw [h56, hv56]
  have hmod : v2 ((55 : ℕ) + 1) % 2 = 1 := by
    rw [hv]
  exact ⟨⟨h1, hmod⟩, hne⟩

end NimB
