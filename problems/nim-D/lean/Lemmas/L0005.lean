import NimD.Defs
import NimD.Statements.L0005

set_option autoImplicit false

namespace NimD

private def oddPart (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then oddPart (n / 2)
  else n
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private lemma oddPart_pos {n : ℕ} (hn : 0 < n) : 0 < oddPart n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [oddPart]
    have h0 : n ≠ 0 := by omega
    simp only [h0, ↓reduceDIte]
    by_cases h2 : n % 2 = 0
    · simp only [h2, ↓reduceIte]
      exact ih (n / 2) (by omega) (by omega)
    · simp only [h2, ↓reduceIte]
      exact hn

private lemma oddPart_mod_two {n : ℕ} (hn : 0 < n) : oddPart n % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [oddPart]
    have h0 : n ≠ 0 := by omega
    simp only [h0, ↓reduceDIte]
    by_cases h2 : n % 2 = 0
    · simp only [h2, ↓reduceIte]
      exact ih (n / 2) (by omega) (by omega)
    · simp only [h2, ↓reduceIte]
      omega

private lemma oddPart_le (n : ℕ) : oddPart n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [oddPart]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte]
      by_cases h2 : n % 2 = 0
      · simp only [h2, ↓reduceIte]
        have := ih (n / 2) (by omega)
        omega
      · simp only [h2, ↓reduceIte]
        exact le_rfl

private lemma oddPart_div_two {n : ℕ} (h : n % 2 = 0) : oddPart (n / 2) = oddPart n := by
  by_cases h0 : n = 0
  · subst h0
    simp
  · conv_rhs => rw [oddPart]
    simp [h0, h]

private lemma oddPart_eq_self {n : ℕ} (h : n % 2 = 1) : oddPart n = n := by
  have h0 : n ≠ 0 := by omega
  have h2 : n % 2 ≠ 0 := by omega
  rw [oddPart]
  simp [h0, h2]

private lemma oddPart_eq_imp_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (heq : oddPart a = oddPart b) (hba : b < 2 * a) (hab : a < 2 * b) : a = b := by
  have haux : ∀ s a b : ℕ, a + b = s → 0 < a → 0 < b →
      oddPart a = oddPart b → b < 2 * a → a < 2 * b → a = b := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b hs ha hb heq hba hab
      by_cases ha2 : a % 2 = 0
      · by_cases hb2 : b % 2 = 0
        · have hdiv : a / 2 = b / 2 :=
            ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
              (by omega) (by omega)
              (by rw [oddPart_div_two ha2, oddPart_div_two hb2, heq])
              (by omega) (by omega)
          omega
        · have hbo : oddPart b = b := oddPart_eq_self (by omega)
          have ha_le : oddPart a ≤ a / 2 := by
            rw [← oddPart_div_two ha2]
            exact oddPart_le (a / 2)
          omega
      · by_cases hb2 : b % 2 = 0
        · have hao : oddPart a = a := oddPart_eq_self (by omega)
          have hb_le : oddPart b ≤ b / 2 := by
            rw [← oddPart_div_two hb2]
            exact oddPart_le (b / 2)
          omega
        · rw [oddPart_eq_self (by omega), oddPart_eq_self (by omega)] at heq
          exact heq
  exact haux (a + b) a b rfl ha hb heq hba hab

private def Yset (k : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun idx : Fin k => (k + 1) / 2 + 1 ≤ idx.val + 1)

private def dY (k : ℕ) (S S' : Fin k → Bool) : ℕ :=
  ((Yset k).filter (fun idx => S idx ≠ S' idx)).card

private lemma dY_eq_dU_of_Ik (k : ℕ) (hk8 : k % 8 = 1) (S S' : Fin k → Bool)
    (hS : L0005.Ik k S) (hS' : L0005.Ik k S') :
    dY k S S' = L0005.dU k S S' := by
  unfold dY L0005.dU
  congr 1
  ext idx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Yset, L0005.Uk]
  constructor
  · rintro ⟨hge, hne⟩
    refine ⟨⟨?_, by omega⟩, hne⟩
    by_contra hmod
    have hcases : (idx.val + 1) % 2 = 1 ∨ (idx.val + 1) % 4 = 2 := by omega
    rcases hcases with h1 | h2
    · exact hne (by rw [hS.1 idx h1, hS'.1 idx h1])
    · exact hne (by rw [hS.2 idx h2, hS'.2 idx h2])
  · rintro ⟨⟨hmod4, hge⟩, hne⟩
    exact ⟨by omega, hne⟩

private lemma FEVal_odd (k : ℕ) (X : Fin k → Bool) {n : ℕ} (hn : n % 2 = 1) :
    L0005.FEVal k X n = true := by
  rw [L0005.FEVal]
  have h0 : n ≠ 0 := by omega
  simp [h0, hn]

private lemma FEVal_even (k : ℕ) (X : Fin k → Bool) {n : ℕ} (h0 : n ≠ 0) (hodd : n % 2 ≠ 1) :
    L0005.FEVal k X n =
      if h : (k + 1) / 2 + n / 2 - 1 < k then
        (!(L0005.FEVal k X (n / 2))) && (!(X ⟨(k + 1) / 2 + n / 2 - 1, h⟩))
      else false := by
  conv_lhs => rw [L0005.FEVal]
  simp only [h0, hodd, ↓reduceDIte, ↓reduceIte]

private lemma FEVal_mod4_eq2 (k : ℕ) (X : Fin k → Bool) {n : ℕ} (hn : n % 4 = 2) :
    L0005.FEVal k X n = false := by
  have h0 : n ≠ 0 := by omega
  have hodd : n % 2 ≠ 1 := by omega
  rw [FEVal_even k X h0 hodd]
  split_ifs with h
  · have hdiv_odd : (n / 2) % 2 = 1 := by omega
    simp [FEVal_odd k X hdiv_odd]
  · rfl

private lemma FEVal_ne_exists (k : ℕ) (X X' : Fin k → Bool) :
    ∀ n : ℕ, 0 < n → n ≤ k → n % 4 = 0 →
    L0005.FEVal k X n ≠ L0005.FEVal k X' n →
    ∃ t : ℕ, 0 < t ∧ t ≤ n ∧ t % 4 = 0 ∧ oddPart t = oddPart n ∧
      ∃ h : (k + 1) / 2 + t / 2 - 1 < k,
        X ⟨(k + 1) / 2 + t / 2 - 1, h⟩ ≠ X' ⟨(k + 1) / 2 + t / 2 - 1, h⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hnk hmod4 hne
    have h0 : n ≠ 0 := by omega
    have hodd : n % 2 ≠ 1 := by omega
    have hne' := hne
    rw [FEVal_even k X h0 hodd, FEVal_even k X' h0 hodd] at hne'
    by_cases hidx : (k + 1) / 2 + n / 2 - 1 < k
    · simp only [hidx, ↓reduceDIte] at hne'
      by_cases hX : X ⟨(k + 1) / 2 + n / 2 - 1, hidx⟩ = X' ⟨(k + 1) / 2 + n / 2 - 1, hidx⟩
      · have hfe_ne : L0005.FEVal k X (n / 2) ≠ L0005.FEVal k X' (n / 2) := by
          intro hfe
          apply hne'
          simp [hfe, hX]
        have hcases : (n / 2) % 4 = 0 ∨ (n / 2) % 4 = 2 := by omega
        rcases hcases with h4 | h2
        · obtain ⟨t, htpos, htle, ht4, htodd, htidx, htne⟩ :=
            ih (n / 2) (by omega) (by omega) (by omega) h4 hfe_ne
          exact ⟨t, htpos, by omega, ht4,
            by rw [htodd, oddPart_div_two (by omega)], htidx, htne⟩
        · exfalso
          exact hfe_ne (by rw [FEVal_mod4_eq2 k X h2, FEVal_mod4_eq2 k X' h2])
      · exact ⟨n, hn, le_rfl, hmod4, rfl, hidx, hX⟩
    · simp [hidx] at hne'

private lemma dU_FE_le_dY (k : ℕ) (_hk : 9 ≤ k) (hk8 : k % 8 = 1)
    (X X' : Fin k → Bool) :
    L0005.dU k (L0005.FE k X) (L0005.FE k X') ≤ dY k X X' := by
  classical
  unfold L0005.dU dY
  let A : Finset (Fin k) :=
    (L0005.Uk k).filter (fun idx => L0005.FE k X idx ≠ L0005.FE k X' idx)
  let B : Finset (Fin k) :=
    (Yset k).filter (fun idx => X idx ≠ X' idx)
  let P (idx : Fin k) : Prop :=
    ∃ t : ℕ, 0 < t ∧ t ≤ idx.val + 1 ∧ t % 4 = 0 ∧ oddPart t = oddPart (idx.val + 1) ∧
      ∃ h : (k + 1) / 2 + t / 2 - 1 < k,
        X ⟨(k + 1) / 2 + t / 2 - 1, h⟩ ≠ X' ⟨(k + 1) / 2 + t / 2 - 1, h⟩
  let f : Fin k → Fin k := fun idx =>
    if h : P idx then
      ⟨(k + 1) / 2 + Classical.choose h / 2 - 1,
        (Classical.choose_spec h).2.2.2.2.choose⟩
    else idx
  have hP_of_mem : ∀ idx ∈ A, P idx := by
    intro idx hidx
    simp only [A, Finset.mem_filter, L0005.Uk, Finset.mem_univ, true_and] at hidx
    rcases hidx with ⟨⟨hmod4, _hge⟩, hne⟩
    exact FEVal_ne_exists k X X' (idx.val + 1) (by omega) (by omega) hmod4 hne
  change A.card ≤ B.card
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro idx hidx
    have hp : P idx := hP_of_mem idx hidx
    have ht := Classical.choose_spec hp
    dsimp only [f]
    rw [dif_pos hp]
    simp only [B, Yset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ht.2.2.2.2.choose_spec⟩
    have htpos := ht.1
    have ht4 := ht.2.2.1
    omega
  · intro idx1 h1 idx2 h2 hfeq
    have h1' : idx1 ∈ A := Finset.mem_coe.mp h1
    have h2' : idx2 ∈ A := Finset.mem_coe.mp h2
    have hp1 : P idx1 := hP_of_mem idx1 h1'
    have hp2 : P idx2 := hP_of_mem idx2 h2'
    have ht1 := Classical.choose_spec hp1
    have ht2 := Classical.choose_spec hp2
    dsimp only [f] at hfeq
    rw [dif_pos hp1, dif_pos hp2] at hfeq
    have hval :
        (k + 1) / 2 + Classical.choose hp1 / 2 - 1 =
        (k + 1) / 2 + Classical.choose hp2 / 2 - 1 :=
      congrArg Fin.val hfeq
    have hteq : Classical.choose hp1 = Classical.choose hp2 := by
      have := ht1.1
      have := ht1.2.2.1
      have := ht2.1
      have := ht2.2.2.1
      omega
    have hodd_eq : oddPart (idx1.val + 1) = oddPart (idx2.val + 1) := by
      rw [← ht1.2.2.2.1, hteq, ht2.2.2.2.1]
    simp only [A, Finset.mem_filter, L0005.Uk, Finset.mem_univ, true_and] at h1' h2'
    have hj1_ge : (k + 1) / 2 ≤ idx1.val + 1 := h1'.1.2
    have hj2_ge : (k + 1) / 2 ≤ idx2.val + 1 := h2'.1.2
    have hj1_le : idx1.val + 1 ≤ k := by omega
    have hj2_le : idx2.val + 1 ≤ k := by omega
    have hj_eq : idx1.val + 1 = idx2.val + 1 :=
      oddPart_eq_imp_eq (by omega) (by omega) hodd_eq (by omega) (by omega)
    exact Fin.ext (by omega)

private lemma FDVal_k (k : ℕ) (S : Fin k → Bool) (hk : 0 < k) :
    L0005.FDVal k S k = true := by
  rw [L0005.FDVal]
  have h0 : k ≠ 0 := by omega
  simp [h0]

private lemma FDVal_m_sub_one (k : ℕ) (S : Fin k → Bool) (hk : 9 ≤ k) :
    L0005.FDVal k S ((k + 1) / 2 - 1) = false := by
  rw [L0005.FDVal]
  have h0 : (k + 1) / 2 - 1 ≠ 0 := by omega
  have hne_k : (k + 1) / 2 - 1 ≠ k := by omega
  simp [h0, hne_k]

private lemma FDVal_k_sub_one (k : ℕ) (S : Fin k → Bool) (hk : 9 ≤ k) (hk8 : k % 8 = 1) :
    L0005.FDVal k S (k - 1) = true := by
  rw [L0005.FDVal]
  have h0 : k - 1 ≠ 0 := by omega
  have hne_k : k - 1 ≠ k := by omega
  have hne_m : k - 1 ≠ (k + 1) / 2 - 1 := by omega
  have hodd : (k - 1) % 2 ≠ 1 := by omega
  have hdiv : (k - 1) / 2 = (k + 1) / 2 - 1 := by omega
  simp [h0, hne_k, hne_m, hodd, hdiv, FDVal_m_sub_one k S hk]

private lemma FDVal_idx_lt (k n : ℕ) (_hk : 9 ≤ k) (hk8 : k % 8 = 1) (hn : n ≤ k - 2) :
    (k + 1) / 2 + (oddPart n + 1) / 2 - 1 < k := by
  have := oddPart_le n
  omega

private lemma FDVal_step (k : ℕ) (S : Fin k → Bool) {n : ℕ}
    (h0 : n ≠ 0) (hne_k : n ≠ k) (hn_m : n ≠ (k + 1) / 2 - 1) :
    L0005.FDVal k S n =
      if n % 2 = 1 then
        if h : (k + 1) / 2 + (n + 1) / 2 - 1 < k then
          !(S ⟨(k + 1) / 2 + (n + 1) / 2 - 1, h⟩)
        else false
      else !(L0005.FDVal k S (n / 2)) := by
  conv_lhs => rw [L0005.FDVal]
  simp only [h0, hne_k, hn_m, ↓reduceDIte, ↓reduceIte]

private lemma FDVal_ne_iff (k : ℕ) (hk : 9 ≤ k) (hk8 : k % 8 = 1)
    (S S' : Fin k → Bool) :
    ∀ (n : ℕ) (_hn_pos : 0 < n) (hn_le : n ≤ k - 2) (_hn_m : n ≠ (k + 1) / 2 - 1),
    (L0005.FDVal k S n ≠ L0005.FDVal k S' n ↔
      S ⟨(k + 1) / 2 + (oddPart n + 1) / 2 - 1, FDVal_idx_lt k n hk hk8 hn_le⟩ ≠
      S' ⟨(k + 1) / 2 + (oddPart n + 1) / 2 - 1, FDVal_idx_lt k n hk hk8 hn_le⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn_pos hn_le hn_m
    have h0 : n ≠ 0 := by omega
    have hne_k : n ≠ k := by omega
    rw [FDVal_step k S h0 hne_k hn_m, FDVal_step k S' h0 hne_k hn_m]
    by_cases hodd : n % 2 = 1
    · have hidx : (k + 1) / 2 + (n + 1) / 2 - 1 < k := by omega
      simp only [hodd, hidx, ↓reduceIte, ↓reduceDIte]
      have hfin :
          (⟨(k + 1) / 2 + (n + 1) / 2 - 1, hidx⟩ : Fin k) =
          ⟨(k + 1) / 2 + (oddPart n + 1) / 2 - 1, FDVal_idx_lt k n hk hk8 hn_le⟩ := by
        apply Fin.ext
        simp [oddPart_eq_self hodd]
      rw [hfin]
      cases S ⟨(k + 1) / 2 + (oddPart n + 1) / 2 - 1, FDVal_idx_lt k n hk hk8 hn_le⟩ <;>
        cases S' ⟨(k + 1) / 2 + (oddPart n + 1) / 2 - 1, FDVal_idx_lt k n hk hk8 hn_le⟩ <;>
        decide
    · simp only [hodd, ↓reduceIte]
      have hnot_eq :
          ((!L0005.FDVal k S (n / 2)) ≠ (!L0005.FDVal k S' (n / 2))) ↔
          (L0005.FDVal k S (n / 2) ≠ L0005.FDVal k S' (n / 2)) := by
        cases L0005.FDVal k S (n / 2) <;>
          cases L0005.FDVal k S' (n / 2) <;> decide
      rw [hnot_eq]
      have hle_div : n / 2 ≤ k - 2 := by omega
      have hrec := ih (n / 2) (by omega) (by omega) hle_div (by omega)
      have hfin :
          (⟨(k + 1) / 2 + (oddPart (n / 2) + 1) / 2 - 1,
            FDVal_idx_lt k (n / 2) hk hk8 hle_div⟩ : Fin k) =
          ⟨(k + 1) / 2 + (oddPart n + 1) / 2 - 1,
            FDVal_idx_lt k n hk hk8 hn_le⟩ := by
        apply Fin.ext
        simp [oddPart_div_two (show n % 2 = 0 by omega)]
      rw [hfin] at hrec
      exact hrec

private lemma dY_FD_le_dY (k : ℕ) (hk : 9 ≤ k) (hk8 : k % 8 = 1)
    (S S' : Fin k → Bool) :
    dY k (L0005.FD k S) (L0005.FD k S') ≤ dY k S S' := by
  unfold dY
  let A : Finset (Fin k) :=
    (Yset k).filter (fun idx => L0005.FD k S idx ≠ L0005.FD k S' idx)
  let B : Finset (Fin k) :=
    (Yset k).filter (fun idx => S idx ≠ S' idx)
  let φ : Fin k → Fin k := fun idx =>
    if h : idx.val + 1 ≤ k - 2 then
      ⟨(k + 1) / 2 + (oddPart (idx.val + 1) + 1) / 2 - 1,
        FDVal_idx_lt k (idx.val + 1) hk hk8 h⟩
    else idx
  have hle_of_mem : ∀ idx ∈ A, idx.val + 1 ≤ k - 2 := by
    intro idx hidx
    simp only [A, Yset, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    have hne := hidx.2
    by_contra hgt
    have hcases : idx.val + 1 = k ∨ idx.val + 1 = k - 1 := by omega
    rcases hcases with heq_k | heq_k1
    · apply hne
      simp [L0005.FD, heq_k, FDVal_k k S (by omega), FDVal_k k S' (by omega)]
    · apply hne
      simp [L0005.FD, heq_k1, FDVal_k_sub_one k S hk hk8, FDVal_k_sub_one k S' hk hk8]
  change A.card ≤ B.card
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro idx hidx
    have hle : idx.val + 1 ≤ k - 2 := hle_of_mem idx hidx
    simp only [A, Yset, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    have hm_ne : idx.val + 1 ≠ (k + 1) / 2 - 1 := by omega
    have hne_mapped :
        S ⟨(k + 1) / 2 + (oddPart (idx.val + 1) + 1) / 2 - 1,
            FDVal_idx_lt k (idx.val + 1) hk hk8 hle⟩ ≠
        S' ⟨(k + 1) / 2 + (oddPart (idx.val + 1) + 1) / 2 - 1,
            FDVal_idx_lt k (idx.val + 1) hk hk8 hle⟩ :=
      (FDVal_ne_iff k hk hk8 S S' (idx.val + 1) (by omega) hle hm_ne).mp hidx.2
    dsimp only [φ]
    rw [dif_pos hle]
    simp only [B, Yset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hne_mapped⟩
    have hpos_odd : 0 < oddPart (idx.val + 1) := oddPart_pos (by omega)
    omega
  · intro idx1 h1 idx2 h2 hfeq
    have h1' : idx1 ∈ A := Finset.mem_coe.mp h1
    have h2' : idx2 ∈ A := Finset.mem_coe.mp h2
    have hle1 : idx1.val + 1 ≤ k - 2 := hle_of_mem idx1 h1'
    have hle2 : idx2.val + 1 ≤ k - 2 := hle_of_mem idx2 h2'
    dsimp only [φ] at hfeq
    rw [dif_pos hle1, dif_pos hle2] at hfeq
    have hval :
        (k + 1) / 2 + (oddPart (idx1.val + 1) + 1) / 2 - 1 =
        (k + 1) / 2 + (oddPart (idx2.val + 1) + 1) / 2 - 1 :=
      congrArg Fin.val hfeq
    have ho1 : oddPart (idx1.val + 1) % 2 = 1 := oddPart_mod_two (by omega)
    have ho2 : oddPart (idx2.val + 1) % 2 = 1 := oddPart_mod_two (by omega)
    have hodd_eq : oddPart (idx1.val + 1) = oddPart (idx2.val + 1) := by omega
    simp only [A, Yset, Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
    have hj1_ge : (k + 1) / 2 + 1 ≤ idx1.val + 1 := h1'.1
    have hj2_ge : (k + 1) / 2 + 1 ≤ idx2.val + 1 := h2'.1
    have hj_eq : idx1.val + 1 = idx2.val + 1 :=
      oddPart_eq_imp_eq (by omega) (by omega) hodd_eq (by omega) (by omega)
    exact Fin.ext (by omega)

private lemma dY_iter_FD_le (k : ℕ) (hk : 9 ≤ k) (hk8 : k % 8 = 1) :
    ∀ (r : ℕ) (S S' : Fin k → Bool),
      dY k ((L0005.FD k)^[r] S) ((L0005.FD k)^[r] S') ≤ dY k S S'
  | 0, S, S' => by
      simp [Function.iterate_zero_apply]
  | r + 1, S, S' => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact le_trans (dY_FD_le_dY k hk hk8 _ _) (dY_iter_FD_le k hk hk8 r S S')

theorem L0005 : L0005.Stmt := by
  intro k hk hk8 r _hr S S' hS hS'
  calc
    L0005.dU k (L0005.R k r S) (L0005.R k r S')
      ≤ dY k ((L0005.FD k)^[r] S) ((L0005.FD k)^[r] S') :=
        dU_FE_le_dY k hk hk8 _ _
    _ ≤ dY k S S' := dY_iter_FD_le k hk hk8 r S S'
    _ = L0005.dU k S S' := dY_eq_dU_of_Ik k hk8 S S' hS hS'

end NimD
