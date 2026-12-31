import NimB.Problem
import NimB.Lemmas.L0001
import NimB.Lemmas.L0002
import NimB.Lemmas.L0003
import NimB.Lemmas.L0004
import NimB.Lemmas.L0005

set_option autoImplicit false

namespace NimB

theorem main_neg : ¬ NimB.MainStatement := by
  intro hMain
  obtain ⟨h55_K1, h55_ne⟩ := L0001
  have hper : IsPurelyPeriodic (win 55) := hMain 55 h55_K1 h55_ne
  have hwin :
      ∀ i : ℕ, i < 55 → label 55 (343 - 55 + i + 169) = label 55 (343 - 55 + i) := by
    intro i hi
    have hidx1 : 343 - 55 + i + 169 = 457 + i := by omega
    have hidx2 : 343 - 55 + i = 288 + i := by omega
    rw [hidx1, hidx2]
    exact (L0004 i hi).symm
  have htail : ∀ n : ℕ, 288 ≤ n → win 55 (n + 169) = win 55 n :=
    (L0002 55 343 169 (by omega) (by omega) (by omega) hwin).2
  have hne : win 55 58 ≠ win 55 (58 + 2 * 169) := by
    obtain ⟨h, heq⟩ := L0005
    rw [heq] at h
    exact h
  have hnotper : ¬ IsPurelyPeriodic (win 55) :=
    L0003 (win 55) 288 169 (by omega) htail ⟨58, 2, by omega, hne⟩
  exact hnotper hper

end NimB
