import NimA.Problem
import NimA.Lemmas.L0007

set_option autoImplicit false

namespace NimA

/-- `Defs` のラベルを `L0007` のラベルに移す。 -/
private def conv : Label → L0007.Label
  | .top => .top
  | .bot => .bot
  | .single q => .single q

private theorem conv_labelOfFinset (s : Finset ℕ) :
    conv (labelOfFinset s) = L0007.labelOfFinset s := by
  unfold labelOfFinset L0007.labelOfFinset
  rcases h : s.card with _ | _ | m <;> rfl

private theorem labelAt_succ (k n : ℕ) :
    labelAt k (n + 1) = labelOfFinset (moveSet k (n + 1)) := by
  rw [labelAt]
  dsimp only
  congr 1
  unfold moveSet
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
    Subtype.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, h⟩

private theorem L_labelAt_succ (k n : ℕ) :
    L0007.labelAt k (n + 1) = L0007.labelOfFinset (L0007.moveSet k (n + 1)) := by
  rw [L0007.labelAt]
  congr 1
  unfold L0007.moveSet
  apply Finset.filter_congr
  intro x hx
  simp only [Finset.mem_image, Finset.mem_range] at hx
  rcases hx with ⟨a, ha, rfl⟩
  have h : 0 < a + 1 ∧ a + 1 ≤ n + 1 := by omega
  simp [h]

private theorem conv_labelAt (k n : ℕ) : conv (labelAt k n) = L0007.labelAt k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [labelAt, L0007.labelAt]; rfl
    | succ m =>
      rw [labelAt_succ, L_labelAt_succ, conv_labelOfFinset]
      congr 1
      ext x
      simp only [moveSet, L0007.moveSet, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_image, Finset.mem_range]
      have key : 1 ≤ x → x ≤ min (m + 1) k →
          ((match labelAt k (m + 1 - x) with
            | Label.top => true
            | Label.single q => decide (q = x)
            | Label.bot => false : Bool) = true ↔
           L0007.isWinningMove (L0007.labelAt k (m + 1 - x)) x = true) := by
        intro h1 _
        rw [← ih (m + 1 - x) (by omega)]
        cases labelAt k (m + 1 - x) <;> simp [conv, L0007.isWinningMove]
      constructor
      · rintro ⟨⟨h1, h2⟩, h⟩
        exact ⟨⟨x - 1, by omega, by omega⟩, (key h1 h2).1 h⟩
      · rintro ⟨⟨a, ha, rfl⟩, h⟩
        exact ⟨⟨by omega, by omega⟩, (key (by omega) (by omega)).2 h⟩

private theorem W_eq (k n : ℕ) : W k n = L0007.W k n := by
  unfold W L0007.W
  rw [← conv_labelAt]
  cases labelAt k n <;> simp [conv]

/-- 主定理：`Problem.lean` の `MainStatement`。 -/
theorem main : MainStatement := by
  intro k hk
  have h2 : 2 ≤ k := by
    have h1 : 1 ≤ k := hk.1.1
    have hne : k ≠ 1 := fun h => hk.2 (by simp [h])
    omega
  obtain ⟨P, T, hT, hper, n, hn, hW⟩ := (_root_.NimA.L0007 : _root_.NimA.L0007.Stmt).2 k h2
  refine ⟨P, T, hT, ?_, n, hn, ?_⟩
  · intro m hm
    rw [W_eq, W_eq]
    exact hper m hm
  · rw [W_eq]
    exact hW

end NimA
