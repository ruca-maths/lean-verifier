import NimD.Defs
import NimD.Statements.L0004a2
import NimD.Statements.L0006
import NimD.Lemmas.L0006
import NimD.Statements.L0008
import NimD.Statements.L0009

set_option autoImplicit false

namespace NimD

private theorem fdVal_odd {k : ℕ} {S : Fin k → Bool} {n : ℕ}
    (h0 : n ≠ 0) (hk : n ≠ k) (hm1 : n ≠ (k + 1) / 2 - 1) (hodd : n % 2 = 1)
    (hlt : (k + 1) / 2 + (n + 1) / 2 - 1 < k) :
    L0004a2.FDVal k S n = !(S ⟨(k + 1) / 2 + (n + 1) / 2 - 1, hlt⟩) := by
  rw [L0004a2.FDVal]
  rw [dif_neg h0]
  dsimp only
  rw [if_neg hk, if_neg hm1, if_pos hodd]
  dsimp only
  rw [dif_pos hlt]

private theorem fdVal_even {k : ℕ} {S : Fin k → Bool} {n : ℕ}
    (h0 : n ≠ 0) (hk : n ≠ k) (hm1 : n ≠ (k + 1) / 2 - 1) (heven : n % 2 ≠ 1) :
    L0004a2.FDVal k S n = !(L0004a2.FDVal k S (n / 2)) := by
  rw [L0004a2.FDVal]
  rw [dif_neg h0]
  dsimp only
  rw [if_neg hk, if_neg hm1, if_neg heven]

private theorem isFirstZero_unique {k : ℕ} {hk : 9 ≤ k} {s : Fin k → Bool} {r1 r2 : ℕ}
    (h1 : L0008.IsFirstZero k hk s r1) (h2 : L0008.IsFirstZero k hk s r2) : r1 = r2 := by
  by_contra hne
  rcases (by omega : r1 < r2 ∨ r2 < r1) with hlt | hgt
  · have ht := h2.2.1 r1 hlt
    have hf := h1.2.2
    rw [ht] at hf
    exact Bool.noConfusion hf
  · have ht := h1.2.1 r2 hgt
    have hf := h2.2.2
    rw [ht] at hf
    exact Bool.noConfusion hf

private theorem isFirstZero_two_of_inI (k : ℕ) (hk : 17 ≤ k) (hmod : k % 32 = 17)
    (Z : Fin k → Bool) (hZ : L0006.InI k Z) :
    L0008.IsFirstZero k (by omega) Z 2 := by
  have hm_eq : (k + 1) / 2 - 1 + 1 = (k + 1) / 2 := by omega
  have hZm : Z ⟨(k + 1) / 2 - 1, by omega⟩ = true :=
    hZ.1 ⟨(k + 1) / 2 - 1, by omega⟩ (by dsimp; omega)
  have h1 : L0004a2.FD k Z ⟨(k + 1) / 2 - 1, by omega⟩ = true := by
    change L0004a2.FDVal k Z ((k + 1) / 2 - 1 + 1) = true
    rw [hm_eq]
    rw [fdVal_odd (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hidx : Z ⟨(k + 1) / 2 + ((k + 1) / 2 + 1) / 2 - 1, by omega⟩ = false :=
      hZ.2 ⟨(k + 1) / 2 + ((k + 1) / 2 + 1) / 2 - 1, by omega⟩ (by dsimp; omega)
    rw [hidx]
    rfl
  have h2 : L0004a2.FD k (L0004a2.FD k Z) ⟨(k + 1) / 2 - 1, by omega⟩ = false := by
    change L0004a2.FDVal k (L0004a2.FD k Z) ((k + 1) / 2 - 1 + 1) = false
    rw [hm_eq]
    rw [fdVal_odd (by omega) (by omega) (by omega) (by omega) (by omega)]
    change !(L0004a2.FDVal k Z ((k + 1) / 2 + ((k + 1) / 2 + 1) / 2 - 1 + 1)) = false
    have hmid1 :
        (k + 1) / 2 + ((k + 1) / 2 + 1) / 2 - 1 + 1 = (k + 1) / 2 + ((k + 1) / 2 + 1) / 2 := by
      omega
    rw [hmid1]
    rw [fdVal_even (by omega) (by omega) (by omega) (by omega)]
    rw [fdVal_odd (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hZidx :
        Z ⟨(k + 1) / 2 + (((k + 1) / 2 + ((k + 1) / 2 + 1) / 2) / 2 + 1) / 2 - 1, by omega⟩ =
          true :=
      hZ.1 ⟨(k + 1) / 2 + (((k + 1) / 2 + ((k + 1) / 2 + 1) / 2) / 2 + 1) / 2 - 1, by omega⟩
        (by dsimp; omega)
    rw [hZidx]
    rfl
  refine ⟨by omega, ?_, ?_⟩
  · intro u hu
    match u with
    | 0 => exact hZm
    | 1 => exact h1
    | u + 2 => omega
  · exact h2

theorem L0009 : L0009.Stmt := by
  intro k hk hmod
  have hL6 := L0006.1 k (by omega) (by omega)
  have hFE : ∀ S : Fin k → Bool, L0006.InI k (L0004a2.FE k S) := hL6.1
  have hS0 : L0006.InI k (L0006.S0 k) := hL6.2.1
  constructor
  · let Z : ℕ → (Fin k → Bool) := fun t =>
      Nat.rec (L0006.S0 k) (fun _ s => L0004a2.FE k ((L0004a2.FD k)^[2] s)) t
    have hZ_inI : ∀ t : ℕ, L0006.InI k (Z t) := by
      intro t
      induction t with
      | zero => exact hS0
      | succ t _ => exact hFE ((L0004a2.FD k)^[2] (Z t))
    refine ⟨Z, fun _ => 2, rfl, ?_, ?_⟩
    · intro t
      exact isFirstZero_two_of_inI k hk hmod (Z t) (hZ_inI t)
    · intro t
      rfl
  · intro Z rk hrun
    have hZ_inI : ∀ t : ℕ, L0006.InI k (Z t) := by
      intro t
      induction t with
      | zero =>
        rw [hrun.1]
        exact hS0
      | succ t _ =>
        rw [hrun.2.2 t]
        exact hFE ((L0004a2.FD k)^[rk t] (Z t))
    refine ⟨0, ?_⟩
    intro t _
    exact isFirstZero_unique (hrun.2.1 t) (isFirstZero_two_of_inI k hk hmod (Z t) (hZ_inI t))

end NimD
