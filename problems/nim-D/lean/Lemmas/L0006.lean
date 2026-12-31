import NimD.Defs
import NimD.Statements.L0004a2
import NimD.Lemmas.L0004a2
import NimD.Statements.L0006

set_option autoImplicit false

namespace NimD

/-! ### 0. 2 進付値と奇数部の自作ヘルパ -/

private def v2 (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then v2 (n / 2) + 1
  else 0
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private def oddPart (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then oddPart (n / 2)
  else n
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem oddPart_mod_two (n : ℕ) (hn : 0 < n) : oddPart n % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold oddPart
    have hne : n ≠ 0 := by omega
    rw [dif_neg hne]
    by_cases h2 : n % 2 = 0
    · rw [if_pos h2]
      exact ih (n / 2) (Nat.div_lt_self hn (by decide)) (by omega)
    · rw [if_neg h2]
      omega

private theorem pow_v2_mul_oddPart (n : ℕ) : 2 ^ v2 n * oddPart n = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [v2, oddPart]
    · conv_lhs =>
        arg 1
        arg 2
        unfold v2
      conv_lhs =>
        arg 2
        unfold oddPart
      rw [dif_neg h0, dif_neg h0]
      by_cases h2 : n % 2 = 0
      · rw [if_pos h2, if_pos h2, pow_succ]
        have hrec := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
        calc
          2 ^ v2 (n / 2) * 2 * oddPart (n / 2) = 2 * (2 ^ v2 (n / 2) * oddPart (n / 2)) := by ring
          _ = 2 * (n / 2) := by rw [hrec]
          _ = n := by omega
      · rw [if_neg h2, if_neg h2]
        simp

private theorem oddPart_le (n : ℕ) : oddPart n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold oddPart
    by_cases h0 : n = 0
    · simp [h0]
    · rw [dif_neg h0]
      by_cases h2 : n % 2 = 0
      · rw [if_pos h2]
        exact le_trans
          (ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)))
          (Nat.div_le_self n 2)
      · rw [if_neg h2]
        exact le_rfl

private theorem oddPart_pos (n : ℕ) (hn : 0 < n) : 0 < oddPart n := by
  have := oddPart_mod_two n hn
  omega

private theorem oddPart_eq_self_of_odd (n : ℕ) (hodd : n % 2 = 1) : oddPart n = n := by
  unfold oddPart
  have hne : n ≠ 0 := by omega
  have h2 : ¬ n % 2 = 0 := by omega
  rw [dif_neg hne, if_neg h2]

private theorem v2_eq_zero_of_odd (n : ℕ) (hodd : n % 2 = 1) : v2 n = 0 := by
  unfold v2
  have hne : n ≠ 0 := by omega
  have h2 : ¬ n % 2 = 0 := by omega
  rw [dif_neg hne, if_neg h2]

private theorem oddPart_div_two (n : ℕ) (h2 : n % 2 = 0) (hn : 0 < n) :
    oddPart (n / 2) = oddPart n := by
  conv_rhs => unfold oddPart
  have hne : n ≠ 0 := by omega
  rw [dif_neg hne, if_pos h2]

private theorem oddPart_eq_imp_ge_two_mul (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (heq : oddPart a = oddPart b) : 2 * a ≤ b := by
  have ha_eq := pow_v2_mul_oddPart a
  have hb_eq := pow_v2_mul_oddPart b
  have hu_pos : 0 < oddPart a := oddPart_pos a ha
  have hpow_lt : 2 ^ v2 a < 2 ^ v2 b := by
    by_contra hnot
    have hge : 2 ^ v2 b ≤ 2 ^ v2 a := Nat.le_of_not_lt hnot
    have hmul : 2 ^ v2 b * oddPart a ≤ 2 ^ v2 a * oddPart a := Nat.mul_le_mul_right _ hge
    rw [heq, hb_eq] at hmul
    rw [ha_eq] at hmul
    omega
  have hv_lt : v2 a < v2 b := by
    by_contra hnot
    have hge : v2 b ≤ v2 a := Nat.le_of_not_lt hnot
    have hpow_ge : 2 ^ v2 b ≤ 2 ^ v2 a := Nat.pow_le_pow_right (by decide) hge
    omega
  have hpow_step : 2 ^ (v2 a + 1) ≤ 2 ^ v2 b := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    2 * a = 2 * (2 ^ v2 a * oddPart a) := by rw [ha_eq]
    _ = 2 ^ (v2 a + 1) * oddPart a := by rw [pow_succ]; ring
    _ ≤ 2 ^ v2 b * oddPart a := Nat.mul_le_mul_right _ hpow_step
    _ = 2 ^ v2 b * oddPart b := by rw [heq]
    _ = b := hb_eq

/-! ### 1. `LHist` / `collectA` / `stepLabel` の基本補題 -/

private theorem LHist_length (k n : ℕ) : (LHist k n).length = n + 1 := by
  induction n with
  | zero => simp [LHist]
  | succ n ih => simp [LHist, ih]

private theorem LHist_getElem (k n d : ℕ) (hd : d < (LHist k n).length) :
    (LHist k n)[d] = L k (n - d) := by
  induction n generalizing d with
  | zero =>
    simp only [LHist_length] at hd
    have hd0 : d = 0 := by omega
    subst hd0
    simp [LHist, L]
  | succ n ih =>
    cases d with
    | zero =>
      simp [LHist, L]
    | succ d =>
      have hd' : d < (LHist k n).length := by
        simp only [LHist_length] at hd ⊢
        omega
      simpa [LHist, Nat.succ_sub_succ] using ih d hd'

private theorem L_succ (k n : ℕ) : L k (n + 1) = stepLabel k (LHist k n) := by
  simp [L, LHist]

private theorem mem_collectA_iff (x : ℕ) (l : List Label) (y : ℕ) :
    y ∈ collectA x l ↔
      ∃ d : ℕ, ∃ hd : d < l.length,
        y = x + d ∧ (l[d] = Label.top ∨ l[d] = Label.single (x + d)) := by
  induction l generalizing x with
  | nil => simp [collectA]
  | cons lbl rest ih =>
    constructor
    · intro hy
      cases lbl with
      | top =>
        simp only [collectA, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨0, by simp, by simp, Or.inl rfl⟩
        · rcases (ih (x + 1)).mp hy with ⟨d, hd, hyeq, hlbl⟩
          refine ⟨d + 1, by simp [hd], by omega, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlbl
      | bot =>
        simp only [collectA] at hy
        rcases (ih (x + 1)).mp hy with ⟨d, hd, hyeq, hlbl⟩
        refine ⟨d + 1, by simp [hd], by omega, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlbl
      | single q =>
        simp only [collectA] at hy
        by_cases hq : q = x
        · rw [if_pos hq, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact ⟨0, by simp, by simp, Or.inr (by simp [hq])⟩
          · rcases (ih (x + 1)).mp hy with ⟨d, hd, hyeq, hlbl⟩
            refine ⟨d + 1, by simp [hd], by omega, ?_⟩
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlbl
        · rw [if_neg hq] at hy
          rcases (ih (x + 1)).mp hy with ⟨d, hd, hyeq, hlbl⟩
          refine ⟨d + 1, by simp [hd], by omega, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlbl
    · rintro ⟨d, hd, hyeq, hlbl⟩
      cases d with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero] at hyeq hlbl
        subst hyeq
        cases lbl with
        | top => simp [collectA]
        | bot => simp at hlbl
        | single q =>
          have hq : q = x := by simpa using hlbl
          simp [collectA, hq]
      | succ d =>
        have hd' : d < rest.length := by simpa using hd
        have htail : y ∈ collectA (x + 1) rest := by
          rw [ih (x + 1)]
          refine ⟨d, hd', by omega, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlbl
        cases lbl with
        | top => simp [collectA, htail]
        | bot => simp [collectA, htail]
        | single q =>
          simp only [collectA]
          by_cases hq : q = x
          · simp [hq, htail]
          · simp [hq, htail]

private theorem collectA_nodup (x : ℕ) (l : List Label) : (collectA x l).Nodup := by
  induction l generalizing x with
  | nil => simp [collectA]
  | cons lbl rest ih =>
    have hnot : x ∉ collectA (x + 1) rest := by
      intro hmem
      rw [mem_collectA_iff] at hmem
      rcases hmem with ⟨d, _, hy, _⟩
      omega
    cases lbl with
    | top =>
      simp only [collectA]
      exact List.nodup_cons.mpr ⟨hnot, ih (x + 1)⟩
    | bot =>
      simp only [collectA]
      exact ih (x + 1)
    | single q =>
      simp only [collectA]
      by_cases hq : q = x
      · rw [if_pos hq]
        exact List.nodup_cons.mpr ⟨hnot, ih (x + 1)⟩
      · rw [if_neg hq]
        exact ih (x + 1)

private theorem mem_collectA_LHist_iff (k n x : ℕ) :
    x ∈ collectA 1 ((LHist k n).take k) ↔
      1 ≤ x ∧ x ≤ k ∧ x ≤ n + 1 ∧
      (L k (n + 1 - x) = Label.top ∨ L k (n + 1 - x) = Label.single x) := by
  rw [mem_collectA_iff]
  constructor
  · rintro ⟨d, hd, hxeq, hlbl⟩
    have hd_len : d < (LHist k n).length := by
      rw [List.length_take] at hd
      omega
    have hd_k : d < k := by
      rw [List.length_take] at hd
      omega
    have hd_n : d < n + 1 := by
      rw [LHist_length] at hd_len
      omega
    rw [List.getElem_take, LHist_getElem k n d hd_len] at hlbl
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hsub : n - d = n + 1 - x := by omega
    rw [hsub] at hlbl
    rw [← hxeq] at hlbl
    exact hlbl
  · rintro ⟨hx1, hxk, hxn, hlbl⟩
    refine ⟨x - 1, ?_, by omega, ?_⟩
    · rw [List.length_take, LHist_length]
      omega
    · have hd_len : x - 1 < (LHist k n).length := by
        rw [LHist_length]
        omega
      rw [List.getElem_take, LHist_getElem k n (x - 1) hd_len]
      have hsub : n - (x - 1) = n + 1 - x := by omega
      have hadd : 1 + (x - 1) = x := by omega
      rw [hsub, hadd]
      exact hlbl

private theorem L_succ_eq_single_or_bot_of_mem (k n x : ℕ)
    (hx : x ∈ collectA 1 ((LHist k n).take k)) :
    L k (n + 1) = Label.single x ∨ L k (n + 1) = Label.bot := by
  rw [L_succ, stepLabel]
  cases h : collectA 1 ((LHist k n).take k) with
  | nil =>
    rw [h] at hx
    simp at hx
  | cons a rest =>
    cases rest with
    | nil =>
      rw [h] at hx
      have hax : x = a := by simpa using hx
      subst hax
      exact Or.inl rfl
    | cons b rest' =>
      exact Or.inr rfl

private theorem L_succ_eq_single_of_unique (k n x : ℕ)
    (hx : x ∈ collectA 1 ((LHist k n).take k))
    (huniq : ∀ y : ℕ, y ∈ collectA 1 ((LHist k n).take k) → y = x) :
    L k (n + 1) = Label.single x := by
  have hnd : (collectA 1 ((LHist k n).take k)).Nodup := collectA_nodup 1 _
  rw [L_succ, stepLabel]
  cases h : collectA 1 ((LHist k n).take k) with
  | nil =>
    rw [h] at hx
    simp at hx
  | cons a rest =>
    cases rest with
    | nil =>
      have ha : a = x := huniq a (by rw [h]; simp)
      simp [ha]
    | cons b rest' =>
      rw [h] at hnd
      have ha : a = x := huniq a (by rw [h]; simp)
      have hb : b = x := huniq b (by rw [h]; simp)
      have hab : a ≠ b := by
        intro hEq
        exact (List.nodup_cons.mp hnd).1 (by simp [hEq])
      exact absurd (ha.trans hb.symm) hab

private theorem L_succ_eq_bot_of_two_mem (k n x y : ℕ)
    (hx : x ∈ collectA 1 ((LHist k n).take k))
    (hy : y ∈ collectA 1 ((LHist k n).take k))
    (hne : x ≠ y) :
    L k (n + 1) = Label.bot := by
  rw [L_succ, stepLabel]
  cases h : collectA 1 ((LHist k n).take k) with
  | nil =>
    rw [h] at hx
    simp at hx
  | cons a rest =>
    cases rest with
    | nil =>
      rw [h] at hx hy
      have hax : x = a := by simpa using hx
      have hay : y = a := by simpa using hy
      exact absurd (hax.trans hay.symm) hne
    | cons b rest' =>
      rfl

private theorem L_succ_eq_top_of_empty (k n : ℕ)
    (hempty : ∀ x : ℕ, x ∉ collectA 1 ((LHist k n).take k)) :
    L k (n + 1) = Label.top := by
  rw [L_succ, stepLabel]
  cases h : collectA 1 ((LHist k n).take k) with
  | nil => rfl
  | cons a rest =>
    exact absurd (by rw [h]; simp) (hempty a)

/-! ### 2. 主張 (1): `F_E(S) ∈ I_k` (S3–S8) -/

private theorem FE_in_I (k : ℕ) (S : Fin k → Bool) : L0006.InI k (L0004a2.FE k S) := by
  constructor
  · intro j hodd
    simp only [L0004a2.FE]
    unfold L0004a2.FEVal
    have h0 : j.val + 1 ≠ 0 := by omega
    rw [dif_neg h0, if_pos hodd]
  · intro j hmod4
    simp only [L0004a2.FE]
    conv_lhs => unfold L0004a2.FEVal
    have h0 : j.val + 1 ≠ 0 := by omega
    have hnotodd : ¬ (j.val + 1) % 2 = 1 := by omega
    rw [dif_neg h0, if_neg hnotodd]
    by_cases hidx : (k + 1) / 2 + (j.val + 1) / 2 - 1 < k
    · rw [dif_pos hidx]
      have hhalf_ne : (j.val + 1) / 2 ≠ 0 := by omega
      have hhalf_odd : ((j.val + 1) / 2) % 2 = 1 := by omega
      have hfe_half : L0004a2.FEVal k S ((j.val + 1) / 2) = true := by
        unfold L0004a2.FEVal
        rw [dif_neg hhalf_ne, if_pos hhalf_odd]
      simp [hfe_half]
    · rw [dif_neg hidx]

/-! ### 3. 主張 (2): `S_0 ∈ I_k` (S9–S14) -/

private theorem L_zero_eq_top (k : ℕ) : L k 0 = Label.top := by
  simp [L, LHist]

private theorem L_pos_le_k_single_or_bot (k j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    L k j = Label.single j ∨ L k j = Label.bot := by
  have hj_mem : j ∈ collectA 1 ((LHist k (j - 1)).take k) := by
    rw [mem_collectA_LHist_iff]
    refine ⟨hj1, hjk, by omega, Or.inl ?_⟩
    have hsub : j - 1 + 1 - j = 0 := by omega
    rw [hsub]
    exact L_zero_eq_top k
  have hsucc : j - 1 + 1 = j := by omega
  simpa [hsucc] using L_succ_eq_single_or_bot_of_mem k (j - 1) j hj_mem

private theorem L_odd_le_k_eq_single (k j : ℕ) (hjk : j ≤ k) (hodd : j % 2 = 1) :
    L k j = Label.single j := by
  have hj1 : 1 ≤ j := by omega
  have hj_mem : j ∈ collectA 1 ((LHist k (j - 1)).take k) := by
    rw [mem_collectA_LHist_iff]
    refine ⟨hj1, hjk, by omega, Or.inl ?_⟩
    have hsub : j - 1 + 1 - j = 0 := by omega
    rw [hsub]
    exact L_zero_eq_top k
  have huniq : ∀ y : ℕ, y ∈ collectA 1 ((LHist k (j - 1)).take k) → y = j := by
    intro y hy
    rw [mem_collectA_LHist_iff] at hy
    rcases hy with ⟨hy1, _, hyj, hlbl⟩
    have hyj' : y ≤ j := by omega
    by_contra hne
    have hlt : y < j := by omega
    have hpos : 1 ≤ j - y := by omega
    have hle : j - y ≤ k := by omega
    have hsub : j - 1 + 1 - y = j - y := by omega
    rw [hsub] at hlbl
    rcases L_pos_le_k_single_or_bot k (j - y) hpos hle with hs | hb
    · rw [hs] at hlbl
      have : j - y = y := by simpa using hlbl
      omega
    · rw [hb] at hlbl
      simp at hlbl
  have hsucc : j - 1 + 1 = j := by omega
  simpa [hsucc] using L_succ_eq_single_of_unique k (j - 1) j hj_mem huniq

private theorem S0_in_I (k : ℕ) : L0006.InI k (L0006.S0 k) := by
  constructor
  · intro j hodd
    simp only [L0006.S0, decide_eq_true_eq]
    exact L_odd_le_k_eq_single k (j.val + 1) (by omega) hodd
  · intro j hmod4
    simp only [L0006.S0, decide_eq_false_iff_not]
    have hj1 : 1 ≤ j.val + 1 := by omega
    have hjk : j.val + 1 ≤ k := by omega
    set x := (j.val + 1) / 2 with hx_def
    have hx1 : 1 ≤ x := by omega
    have hxk : x ≤ k := by omega
    have hx_odd : x % 2 = 1 := by omega
    have hLx : L k x = Label.single x := L_odd_le_k_eq_single k x hxk hx_odd
    have hx_mem : x ∈ collectA 1 ((LHist k (j.val)).take k) := by
      rw [mem_collectA_LHist_iff]
      refine ⟨hx1, hxk, by omega, Or.inr ?_⟩
      have hsub : j.val + 1 - x = x := by omega
      rw [hsub]
      exact hLx
    have hj_mem : j.val + 1 ∈ collectA 1 ((LHist k (j.val)).take k) := by
      rw [mem_collectA_LHist_iff]
      refine ⟨hj1, hjk, by omega, Or.inl ?_⟩
      have hsub : j.val + 1 - (j.val + 1) = 0 := by omega
      rw [hsub]
      exact L_zero_eq_top k
    have hne : x ≠ j.val + 1 := by omega
    have hbot : L k (j.val + 1) = Label.bot :=
      L_succ_eq_bot_of_two_mem k j.val x (j.val + 1) hx_mem hj_mem hne
    rw [hbot]
    simp

/-! ### 4. 補助結果 A (S15–S18) & 補助結果 B (S19–S24) -/

private def mVal (k : ℕ) : ℕ := (k + 1) / 2

private def fMap (k j : ℕ) : ℕ := mVal k + (oddPart j + 1) / 2

private theorem fMap_mem (k : ℕ) (hk : 9 ≤ k) (hk8 : k % 8 = 1) (j : ℕ)
    (hm : mVal k ≤ j) (hj : j ≤ k - 2) :
    mVal k + 1 ≤ fMap k j ∧ fMap k j ≤ k := by
  have hu_odd : oddPart j % 2 = 1 := oddPart_mod_two j (by unfold mVal at hm; omega)
  have hu_le : oddPart j ≤ j := oddPart_le j
  unfold fMap
  unfold mVal at hm ⊢
  omega

private theorem fMap_inj (k : ℕ) (hk : 9 ≤ k) (hk8 : k % 8 = 1) (j₁ j₂ : ℕ)
    (hm₁ : mVal k ≤ j₁) (hj₁ : j₁ ≤ k - 2)
    (hm₂ : mVal k ≤ j₂) (hj₂ : j₂ ≤ k - 2)
    (heq : fMap k j₁ = fMap k j₂) : j₁ = j₂ := by
  have h1_pos : 0 < j₁ := by unfold mVal at hm₁; omega
  have h2_pos : 0 < j₂ := by unfold mVal at hm₂; omega
  have hu1_odd : oddPart j₁ % 2 = 1 := oddPart_mod_two j₁ h1_pos
  have hu2_odd : oddPart j₂ % 2 = 1 := oddPart_mod_two j₂ h2_pos
  have hu_eq : oddPart j₁ = oddPart j₂ := by
    unfold fMap at heq
    omega
  rcases lt_trichotomy j₁ j₂ with hlt | he | hgt
  · have h2le := oddPart_eq_imp_ge_two_mul j₁ j₂ h1_pos hlt hu_eq
    unfold mVal at hm₁
    omega
  · exact he
  · have h2le := oddPart_eq_imp_ge_two_mul j₂ j₁ h2_pos hgt hu_eq.symm
    unfold mVal at hm₂
    omega

private theorem FDVal_k (k : ℕ) (hk : 3 ≤ k) (S : Fin k → Bool) :
    L0004a2.FDVal k S k = true := by
  unfold L0004a2.FDVal
  have h0 : k ≠ 0 := by omega
  rw [dif_neg h0, if_pos rfl]

private theorem FDVal_k_sub_one (k : ℕ) (hk : 9 ≤ k) (hk8 : k % 8 = 1) (S : Fin k → Bool) :
    L0004a2.FDVal k S (k - 1) = true := by
  have hfm : L0004a2.FDVal k S ((k + 1) / 2 - 1) = false := by
    unfold L0004a2.FDVal
    have h0 : (k + 1) / 2 - 1 ≠ 0 := by omega
    have hnk : (k + 1) / 2 - 1 ≠ k := by omega
    rw [dif_neg h0, if_neg hnk, if_pos rfl]
  conv_lhs => unfold L0004a2.FDVal
  have h0 : k - 1 ≠ 0 := by omega
  have hnk : k - 1 ≠ k := by omega
  have hnm : k - 1 ≠ (k + 1) / 2 - 1 := by omega
  have heven : ¬ (k - 1) % 2 = 1 := by omega
  rw [dif_neg h0, if_neg hnk, if_neg hnm, if_neg heven]
  have hhalf : (k - 1) / 2 = (k + 1) / 2 - 1 := by omega
  rw [hhalf, hfm]
  rfl

private theorem FDVal_pow_two_mul_oddPart (k : ℕ) (hk : 9 ≤ k) (hk8 : k % 8 = 1)
    (S : Fin k → Bool) (j : ℕ) (hm : mVal k ≤ j) (hj : j ≤ k - 2)
    (s : ℕ) (hs : s ≤ v2 j) :
    L0004a2.FDVal k S (2 ^ s * oddPart j) =
      xor (S ⟨fMap k j - 1, by
        have hmem := fMap_mem k hk hk8 j hm hj
        omega⟩) (decide (s % 2 = 0)) := by
  have hj_pos : 0 < j := by unfold mVal at hm; omega
  have hu_odd : oddPart j % 2 = 1 := oddPart_mod_two j hj_pos
  have hu_pos : 0 < oddPart j := by omega
  induction s with
  | zero =>
    simp only [pow_zero, one_mul]
    unfold L0004a2.FDVal
    have h0 : oddPart j ≠ 0 := by omega
    have hnk : oddPart j ≠ k := by
      have := oddPart_le j
      omega
    have hnm : oddPart j ≠ (k + 1) / 2 - 1 := by omega
    rw [dif_neg h0, if_neg hnk, if_neg hnm, if_pos hu_odd]
    have hidx : (k + 1) / 2 + (oddPart j + 1) / 2 - 1 < k := by
      have hmem := fMap_mem k hk hk8 j hm hj
      unfold fMap mVal at hmem
      omega
    rw [dif_pos hidx]
    simp only [decide_true]
    have hidx' : fMap k j - 1 < k := hidx
    change Bool.not (S ⟨fMap k j - 1, hidx'⟩) = xor (S ⟨fMap k j - 1, hidx'⟩) true
    cases S ⟨fMap k j - 1, hidx'⟩ <;> rfl
  | succ s ih =>
    have hs_le : s ≤ v2 j := by omega
    have hrec := ih hs_le
    set x := 2 ^ (s + 1) * oddPart j with hx_def
    have hx_le : x ≤ j := by
      have hpow : 2 ^ (s + 1) ≤ 2 ^ v2 j := Nat.pow_le_pow_right (by decide) hs
      calc
        x = 2 ^ (s + 1) * oddPart j := rfl
        _ ≤ 2 ^ v2 j * oddPart j := Nat.mul_le_mul_right _ hpow
        _ = j := pow_v2_mul_oddPart j
    have hx0 : x ≠ 0 := by
      have : 0 < 2 ^ (s + 1) := Nat.pow_pos (by decide)
      exact Nat.mul_ne_zero (by omega) (by omega)
    have hxk : x ≠ k := by omega
    have hxm : x ≠ (k + 1) / 2 - 1 := by
      intro heq
      have hpow_split : 2 ^ v2 j = 2 ^ (v2 j - (s + 1)) * 2 ^ (s + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hj_eq : j = 2 ^ (v2 j - (s + 1)) * ((k + 1) / 2 - 1) := by
        calc
          j = 2 ^ v2 j * oddPart j := (pow_v2_mul_oddPart j).symm
          _ = (2 ^ (v2 j - (s + 1)) * 2 ^ (s + 1)) * oddPart j := by rw [hpow_split]
          _ = 2 ^ (v2 j - (s + 1)) * (2 ^ (s + 1) * oddPart j) := by rw [mul_assoc]
          _ = 2 ^ (v2 j - (s + 1)) * ((k + 1) / 2 - 1) := by rw [← hx_def, heq]
      by_cases hdiff : v2 j - (s + 1) = 0
      · rw [hdiff] at hj_eq
        simp at hj_eq
        unfold mVal at hm
        omega
      · have hge2 : 2 ≤ 2 ^ (v2 j - (s + 1)) := by
          have : 1 ≤ v2 j - (s + 1) := by omega
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (v2 j - (s + 1)) := Nat.pow_le_pow_right (by decide) this
        have : 2 * ((k + 1) / 2 - 1) ≤ j := by
          rw [hj_eq]
          exact Nat.mul_le_mul_right _ hge2
        omega
    have hx_even : ¬ x % 2 = 1 := by
      have : x = 2 * (2 ^ s * oddPart j) := by rw [hx_def, pow_succ]; ring
      omega
    have hx_half : x / 2 = 2 ^ s * oddPart j := by
      have : x = 2 * (2 ^ s * oddPart j) := by rw [hx_def, pow_succ]; ring
      omega
    conv_lhs => unfold L0004a2.FDVal
    rw [dif_neg hx0, if_neg hxk, if_neg hxm, if_neg hx_even, hx_half, hrec]
    cases S ⟨fMap k j - 1, by
      have hmem := fMap_mem k hk hk8 j hm hj
      omega⟩ <;>
    · by_cases hs2 : s % 2 = 0
      · have hsucc2 : (s + 1) % 2 ≠ 0 := by omega
        simp [hs2, hsucc2]
      · have hsucc2 : (s + 1) % 2 = 0 := by omega
        simp [hs2, hsucc2]

private theorem FD_mid (k : ℕ) (hk : 9 ≤ k) (hk8 : k % 8 = 1)
    (S : Fin k → Bool) (j : ℕ) (hm : mVal k ≤ j) (hj : j ≤ k - 2) :
    L0004a2.FD k S ⟨j - 1, by unfold mVal at hm; omega⟩ =
      xor (S ⟨fMap k j - 1, by
        have hmem := fMap_mem k hk hk8 j hm hj
        omega⟩) (decide (v2 j % 2 = 0)) := by
  simp only [L0004a2.FD]
  have hsub : j - 1 + 1 = j := by unfold mVal at hm; omega
  rw [hsub]
  have h := FDVal_pow_two_mul_oddPart k hk hk8 S j hm hj (v2 j) le_rfl
  rw [pow_v2_mul_oddPart j] at h
  exact h

/-! ### 5. 主張 (3): `F_D` 連続回数上界 (S25–S35) -/

private def xSeq (k : ℕ) : ℕ → ℕ
  | 0 => mVal k
  | t + 1 => fMap k (xSeq k t)

private theorem xSeq_stop (k : ℕ) (hk : 9 ≤ k) (hk8 : k % 8 = 1) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ (k - 1) / 2 - 1 ∧
      (∀ t : ℕ, t < d → mVal k ≤ xSeq k t ∧ xSeq k t ≤ k - 2) ∧
      (xSeq k d = k - 1 ∨ xSeq k d = k) := by
  classical
  have hex : ∃ t : ℕ, t < (k - 1) / 2 ∧ ¬ (mVal k ≤ xSeq k t ∧ xSeq k t ≤ k - 2) := by
    by_contra hall
    push_neg at hall
    have hinj : Set.InjOn (xSeq k) (Finset.range ((k - 1) / 2) : Set ℕ) := by
      have haux : ∀ t₁ t₂ : ℕ, t₁ < (k - 1) / 2 → t₂ < (k - 1) / 2 →
          xSeq k t₁ = xSeq k t₂ → t₁ = t₂ := by
        intro t₁
        induction t₁ with
        | zero =>
          intro t₂ ht₁ ht₂ heq
          cases t₂ with
          | zero => rfl
          | succ t₂' =>
            have hmem := hall t₂' (by omega)
            have hf := fMap_mem k hk hk8 (xSeq k t₂') hmem.1 hmem.2
            simp only [xSeq] at heq
            omega
        | succ t₁' ih =>
          intro t₂ ht₁ ht₂ heq
          cases t₂ with
          | zero =>
            have hmem := hall t₁' (by omega)
            have hf := fMap_mem k hk hk8 (xSeq k t₁') hmem.1 hmem.2
            simp only [xSeq] at heq
            omega
          | succ t₂' =>
            have hm₁ := hall t₁' (by omega)
            have hm₂ := hall t₂' (by omega)
            simp only [xSeq] at heq
            have heq' := fMap_inj k hk hk8 _ _ hm₁.1 hm₁.2 hm₂.1 hm₂.2 heq
            congr 1
            exact ih t₂' (by omega) (by omega) heq'
      intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
      exact haux t₁ t₂ ht₁ ht₂ heq
    have hsub : (Finset.range ((k - 1) / 2)).image (xSeq k) ⊆ Finset.Ico (mVal k) (k - 1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      have hmem := hall t (Finset.mem_range.mp ht)
      exact Finset.mem_Ico.mpr ⟨hmem.1, by omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Ico] at hcard
    unfold mVal at hcard
    omega
  let d := Nat.find hex
  have hd_spec : d < (k - 1) / 2 ∧ ¬ (mVal k ≤ xSeq k d ∧ xSeq k d ≤ k - 2) := Nat.find_spec hex
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at hd_spec
    apply hd_spec.2
    simp only [xSeq, mVal]
    omega
  have hd_prev : ∀ t : ℕ, t < d → mVal k ≤ xSeq k t ∧ xSeq k t ≤ k - 2 := by
    intro t ht
    have hnot := Nat.find_min hex ht
    by_contra hbad
    exact hnot ⟨by omega, hbad⟩
  have hprev := hd_prev (d - 1) (by omega)
  have hf := fMap_mem k hk hk8 (xSeq k (d - 1)) hprev.1 hprev.2
  have hxd : xSeq k d = fMap k (xSeq k (d - 1)) := by
    have : d = (d - 1) + 1 := by omega
    conv_lhs => rw [this]
    rfl
  rw [← hxd] at hf
  refine ⟨d, hd_pos, by omega, hd_prev, ?_⟩
  omega

private def pBool (k : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => xor (pBool k t) (decide (v2 (xSeq k t) % 2 = 0))

private theorem xSeq_pos_of_le (k : ℕ) (hk : 9 ≤ k) (hk8 : k % 8 = 1) (d : ℕ)
    (hprev : ∀ t : ℕ, t < d → mVal k ≤ xSeq k t ∧ xSeq k t ≤ k - 2)
    (i : ℕ) (hi : i ≤ d) :
    1 ≤ xSeq k i ∧ xSeq k i ≤ k := by
  cases i with
  | zero =>
    simp only [xSeq, mVal]
    omega
  | succ i' =>
    have h := hprev i' (by omega)
    have hf := fMap_mem k hk hk8 (xSeq k i') h.1 h.2
    simp only [xSeq]
    unfold mVal at hf
    omega

private theorem iterate_FD_parity (k : ℕ) (hk : 9 ≤ k) (hk8 : k % 8 = 1)
    (S : Fin k → Bool) (d : ℕ)
    (hprev : ∀ t : ℕ, t < d → mVal k ≤ xSeq k t ∧ xSeq k t ≤ k - 2)
    (i t : ℕ) (hi : i ≤ d) (ht : i ≤ t) :
    ((L0004a2.FD k)^[t] S) ⟨mVal k - 1, by unfold mVal; omega⟩ =
      xor (((L0004a2.FD k)^[t - i] S) ⟨xSeq k i - 1, by
        have h := xSeq_pos_of_le k hk hk8 d hprev i hi
        omega⟩) (pBool k i) := by
  induction i with
  | zero =>
    simp [xSeq, pBool]
  | succ i ih =>
    have hrec := ih (by omega) (by omega)
    have hmid := hprev i (by omega)
    have hstep_t : t - i = (t - (i + 1)) + 1 := by omega
    rw [hstep_t, Function.iterate_succ_apply'] at hrec
    have hfd := FD_mid k hk hk8 ((L0004a2.FD k)^[t - (i + 1)] S) (xSeq k i) hmid.1 hmid.2
    rw [hfd] at hrec
    rw [hrec]
    simp only [xSeq, pBool]
    cases ((L0004a2.FD k)^[t - (i + 1)] S) ⟨fMap k (xSeq k i) - 1, by
      have hf := fMap_mem k hk hk8 (xSeq k i) hmid.1 hmid.2
      omega⟩ <;>
    cases (decide (v2 (xSeq k i) % 2 = 0)) <;>
    cases (pBool k i) <;> rfl

private theorem FD_run_bound (k : ℕ) (hk : 9 ≤ k) (hk8 : k % 8 = 1)
    (S : Fin k → Bool) (hS : L0006.InI k S) :
    ∃ r : ℕ, r ≤ (k - 1) / 2 ∧
      (∀ t : ℕ, t < r →
        ((L0004a2.FD k)^[t] S) ⟨(k + 1) / 2 - 1, by omega⟩ = true) ∧
      ((L0004a2.FD k)^[r] S) ⟨(k + 1) / 2 - 1, by omega⟩ = false := by
  classical
  rcases xSeq_stop k hk hk8 with ⟨d, hd1, hd_le, hprev, hstop⟩
  have h_dm1 := iterate_FD_parity k hk hk8 S d hprev (d - 1) (d - 1) (by omega) le_rfl
  have h_dp1 := iterate_FD_parity k hk hk8 S d hprev d (d + 1) le_rfl (by omega)
  have hxd_true : ((L0004a2.FD k)^[1] S) ⟨xSeq k d - 1, by
      have h := xSeq_pos_of_le k hk hk8 d hprev d le_rfl
      omega⟩ = true := by
    simp only [Function.iterate_one, L0004a2.FD]
    rcases hstop with hkm1 | hkeq
    · have hsub : xSeq k d - 1 + 1 = k - 1 := by omega
      rw [hsub]
      exact FDVal_k_sub_one k hk hk8 S
    · have hsub : xSeq k d - 1 + 1 = k := by omega
      rw [hsub]
      exact FDVal_k k (by omega) S
  have h_xdm1_mem := hprev (d - 1) (by omega)
  have h_xdm1_odd : xSeq k (d - 1) % 2 = 1 := by
    by_contra hnot
    have heven : xSeq k (d - 1) % 2 = 0 := by omega
    have hpos : 0 < xSeq k (d - 1) := by unfold mVal at h_xdm1_mem; omega
    have hodd_div := oddPart_div_two (xSeq k (d - 1)) heven hpos
    have hodd_le : oddPart (xSeq k (d - 1)) ≤ xSeq k (d - 1) / 2 := by
      rw [← hodd_div]
      exact oddPart_le _
    have hxd_eq : xSeq k d = fMap k (xSeq k (d - 1)) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this]
      rfl
    unfold fMap mVal at hxd_eq
    omega
  have h_S_xdm1 : S ⟨xSeq k (d - 1) - 1, by
      have h := xSeq_pos_of_le k hk hk8 d hprev (d - 1) (by omega)
      omega⟩ = true := by
    apply hS.1
    dsimp only
    have h := xSeq_pos_of_le k hk hk8 d hprev (d - 1) (by omega)
    omega
  have h_v2_zero : v2 (xSeq k (d - 1)) = 0 := v2_eq_zero_of_odd _ h_xdm1_odd
  have hp_flip : pBool k d = !(pBool k (d - 1)) := by
    have : d = (d - 1) + 1 := by omega
    conv_lhs => rw [this]
    simp only [pBool, h_v2_zero]
    cases pBool k (d - 1) <;> rfl
  have hex : ∃ t : ℕ, t ≤ d + 1 ∧
      ((L0004a2.FD k)^[t] S) ⟨(k + 1) / 2 - 1, by omega⟩ = false := by
    have h1 : ((L0004a2.FD k)^[d - 1] S) ⟨mVal k - 1, by unfold mVal; omega⟩ =
        !(pBool k (d - 1)) := by
      rw [h_dm1]
      simp only [Nat.sub_self, Function.iterate_zero_apply]
      rw [h_S_xdm1]
      cases pBool k (d - 1) <;> rfl
    have h2 : ((L0004a2.FD k)^[d + 1] S) ⟨mVal k - 1, by unfold mVal; omega⟩ =
        pBool k (d - 1) := by
      rw [h_dp1]
      have hsub1 : d + 1 - d = 1 := by omega
      simp only [hsub1]
      rw [hxd_true, hp_flip]
      cases pBool k (d - 1) <;> rfl
    cases hp : pBool k (d - 1)
    · rw [hp] at h2
      exact ⟨d + 1, le_rfl, h2⟩
    · rw [hp] at h1
      exact ⟨d - 1, by omega, h1⟩
  let r := Nat.find hex
  have hr := Nat.find_spec hex
  refine ⟨r, by omega, ?_, hr.2⟩
  intro t ht
  have hnot := Nat.find_min hex ht
  cases hb : ((L0004a2.FD k)^[t] S) ⟨(k + 1) / 2 - 1, by omega⟩
  · exfalso
    exact hnot ⟨by omega, hb⟩
  · rfl

/-! ### 6. 補助結果 C (S36–S41) -/

private theorem auxC (k : ℕ) (hk : 3 ≤ k) (hkodd : k % 2 = 1)
    (a b : ℕ) (_ha0 : 0 ≤ a) (hab : a < b)
    (ha : W k a = true) (hb : W k b = true)
    (hmin : ∀ t : ℕ, a < t → t < b → W k t = false) :
    b - a = k + 1 ∨ b - a = k + 2 := by
  have hLa : L k a = Label.top := by
    simpa [W] using ha
  have hmid : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      L k (a + j) = Label.single j ∨ L k (a + j) = Label.bot := by
    intro j hj1 hjk
    have hmem : j ∈ collectA 1 ((LHist k (a + j - 1)).take k) := by
      rw [mem_collectA_LHist_iff]
      refine ⟨hj1, hjk, by omega, Or.inl ?_⟩
      have hsub : a + j - 1 + 1 - j = a := by omega
      rw [hsub]
      exact hLa
    have hsucc : a + j - 1 + 1 = a + j := by omega
    simpa [hsucc] using L_succ_eq_single_or_bot_of_mem k (a + j - 1) j hmem
  have hge : a + k + 1 ≤ b := by
    by_contra hlt
    have hpos : 1 ≤ b - a := by omega
    have hle : b - a ≤ k := by omega
    have hW_false : W k b = false := by
      have hsb := hmid (b - a) hpos hle
      have hadd : a + (b - a) = b := by omega
      rw [hadd] at hsb
      rcases hsb with hs | hbot
      · simp [W, hs]
      · simp [W, hbot]
    rw [hb] at hW_false
    cases hW_false
  set m := (k + 1) / 2 with hm_def
  by_cases hLm : L k (a + m) = Label.single m
  · right
    have hm_mem : m ∈ collectA 1 ((LHist k (a + k)).take k) := by
      rw [mem_collectA_LHist_iff]
      refine ⟨by omega, by omega, by omega, Or.inr ?_⟩
      have hsub : a + k + 1 - m = a + m := by omega
      rw [hsub]
      exact hLm
    have huniq : ∀ y : ℕ, y ∈ collectA 1 ((LHist k (a + k)).take k) → y = m := by
      intro y hy
      rw [mem_collectA_LHist_iff] at hy
      rcases hy with ⟨hy1, hyk, _, hlbl⟩
      have hsub : a + k + 1 - y = a + (k + 1 - y) := by omega
      rw [hsub] at hlbl
      rcases hmid (k + 1 - y) (by omega) (by omega) with hs | hbot
      · rw [hs] at hlbl
        have : k + 1 - y = y := by simpa using hlbl
        omega
      · rw [hbot] at hlbl
        simp at hlbl
    have hL_kp1 : L k (a + k + 1) = Label.single m :=
      L_succ_eq_single_of_unique k (a + k) m hm_mem huniq
    have hempty : ∀ x : ℕ, x ∉ collectA 1 ((LHist k (a + k + 1)).take k) := by
      intro x hx
      rw [mem_collectA_LHist_iff] at hx
      rcases hx with ⟨hx1, hxk, _, hlbl⟩
      by_cases hx_eq1 : x = 1
      · subst hx_eq1
        have hsub : a + k + 1 + 1 - 1 = a + k + 1 := by omega
        rw [hsub, hL_kp1] at hlbl
        have : m = 1 := by simpa using hlbl
        omega
      · have hsub : a + k + 1 + 1 - x = a + (k + 2 - x) := by omega
        rw [hsub] at hlbl
        rcases hmid (k + 2 - x) (by omega) (by omega) with hs | hbot
        · rw [hs] at hlbl
          have : k + 2 - x = x := by simpa using hlbl
          omega
        · rw [hbot] at hlbl
          simp at hlbl
    have hW_kp2 : W k (a + k + 2) = true := by
      have htop : L k (a + k + 2) = Label.top := by
        simpa [Nat.add_assoc] using L_succ_eq_top_of_empty k (a + k + 1) hempty
      simp [W, htop]
    have hb_ne : b ≠ a + k + 1 := by
      intro heq
      rw [heq] at hb
      simp [W, hL_kp1] at hb
    have hge2 : a + k + 2 ≤ b := by omega
    by_cases heq2 : b = a + k + 2
    · omega
    · have hWf := hmin (a + k + 2) (by omega) (by omega)
      rw [hW_kp2] at hWf
      cases hWf
  · left
    have hempty : ∀ x : ℕ, x ∉ collectA 1 ((LHist k (a + k)).take k) := by
      intro x hx
      rw [mem_collectA_LHist_iff] at hx
      rcases hx with ⟨hx1, hxk, _, hlbl⟩
      have hsub : a + k + 1 - x = a + (k + 1 - x) := by omega
      rw [hsub] at hlbl
      rcases hmid (k + 1 - x) (by omega) (by omega) with hs | hbot
      · rw [hs] at hlbl
        have hxeq : k + 1 - x = x := by simpa using hlbl
        have hxm : x = m := by omega
        subst hxm
        have hkm : k + 1 - m = m := by omega
        rw [hkm] at hs
        exact hLm hs
      · rw [hbot] at hlbl
        simp at hlbl
    have hW_kp1 : W k (a + k + 1) = true := by
      have htop : L k (a + k + 1) = Label.top := L_succ_eq_top_of_empty k (a + k) hempty
      simp [W, htop]
    by_cases heq1 : b = a + k + 1
    · omega
    · have hWf := hmin (a + k + 1) (by omega) (by omega)
      rw [hW_kp1] at hWf
      cases hWf

/-! ### 7. 周期性ヘルパと系 (S42–S49) -/

private theorem isPeriodFrom_add_mul {α : Type*} {f : ℕ → α} {p t : ℕ}
    (hper : IsPeriodFrom f p t) (x q : ℕ) (hx : p ≤ x) :
    f (x + q * t) = f x := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : x + (q + 1) * t = (x + q * t) + t := by ring
    rw [h1, hper (x + q * t) (by omega), ih]

private theorem isPeriodFrom_mod {α : Type*} {f : ℕ → α} {p t : ℕ}
    (_ht : 0 < t) (hper : IsPeriodFrom f p t) (x : ℕ) (hx : p ≤ x) :
    f (p + (x - p) % t) = f x := by
  have hdecomp : (p + (x - p) % t) + ((x - p) / t) * t = x := by
    have h := Nat.div_add_mod (x - p) t
    have h' : ((x - p) / t) * t + (x - p) % t = x - p := by
      simpa [mul_comm] using h
    omega
  have h := isPeriodFrom_add_mul hper (p + (x - p) % t) ((x - p) / t) (by omega)
  rw [hdecomp] at h
  exact h.symm

/-! ### 8. 最終定理 `L0006` -/

theorem L0006 : L0006.Stmt := by
  refine ⟨?_, ?_, ?_⟩
  · -- 第 1 部: (1), (2), (3)
    intro k hk hk8
    exact ⟨FE_in_I k, S0_in_I k, fun S hS => FD_run_bound k hk hk8 S hS⟩
  · -- 第 2 部: 補助結果 C
    intro k hk hkodd a b ha0 hab ha hb hmin
    exact auxC k hk hkodd a b ha0 hab ha hb hmin
  · -- 第 3 部: 系 (S42–S49)
    intro k hk hk8
    rcases L0004a2 k (by omega) (by omega) 0 (fun a b ha0 hab ha hb hmin =>
        auxC k (by omega) (by omega) a b ha0 hab ha hb hmin)
      with ⟨n, hmono, hiff, hstep, hper, hN_le⟩
    set S : ℕ → (Fin k → Bool) :=
      fun i idx => decide (L k (n i + (idx.val + 1)) = Label.single (idx.val + 1))
    set PS : ℕ := minPreperiod S
    set NS : ℕ := minPeriod S
    have hstep' : ∀ i : ℕ,
        (S i ⟨(k + 1) / 2 - 1, by omega⟩ = true →
          n (i + 1) - n i = k + 2 ∧ S (i + 1) = L0004a2.FD k (S i)) ∧
        (S i ⟨(k + 1) / 2 - 1, by omega⟩ = false →
          n (i + 1) - n i = k + 1 ∧ S (i + 1) = L0004a2.FE k (S i)) :=
      fun i => hstep i (Nat.zero_le _)
    set E : Finset ℕ :=
      (Finset.Ico PS (PS + NS)).filter (fun j : ℕ => S j ⟨(k + 1) / 2 - 1, by omega⟩ = false)
    have hNS_pos : 0 < NS := by
      have hne : ({ t : ℕ | 0 < t ∧ ∃ p : ℕ, IsPeriodFrom S p t }).Nonempty := by
        rcases hper with ⟨p, t, ht, hp⟩
        exact ⟨t, ht, p, hp⟩
      exact (Nat.sInf_mem hne).1
    have hS_per : IsPeriodFrom S PS NS := by
      have hne : ({ t : ℕ | 0 < t ∧ ∃ p : ℕ, IsPeriodFrom S p t }).Nonempty := by
        rcases hper with ⟨p, t, ht, hp⟩
        exact ⟨t, ht, p, hp⟩
      have hmem := (Nat.sInf_mem hne).2
      exact Nat.sInf_mem hmem
    have hn0 : n 0 = 0 := by
      have hW0 : W k 0 = true := by simp [W, L_zero_eq_top]
      rcases (hiff 0).mp hW0 with ⟨j, hj⟩
      have hj0 : j = 0 := by
        by_contra hne
        have hlt : n 0 < n j := hmono (Nat.pos_of_ne_zero hne)
        omega
      subst hj0
      exact hj
    have hS0_in_I : L0006.InI k (S 0) := by
      have hS0_eq : S 0 = L0006.S0 k := by
        funext idx
        simp [S, L0006.S0, hn0]
      rw [hS0_eq]
      exact S0_in_I k
    have hstep_iterate : ∀ (a : ℕ) (r : ℕ),
        (∀ t : ℕ, t < r → ((L0004a2.FD k)^[t] (S a)) ⟨(k + 1) / 2 - 1, by omega⟩ = true) →
        ∀ t : ℕ, t ≤ r → S (a + t) = (L0004a2.FD k)^[t] (S a) := by
      intro a r htrue t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hrec := ih (by omega)
        have ht_true : S (a + t) ⟨(k + 1) / 2 - 1, by omega⟩ = true := by
          rw [hrec]
          exact htrue t (by omega)
        have hnext := ((hstep' (a + t)).1 ht_true).2
        have hadd : a + (t + 1) = (a + t) + 1 := by omega
        rw [hadd, hnext, hrec]
        exact (Function.iterate_succ_apply' (L0004a2.FD k) t (S a)).symm
    rcases FD_run_bound k hk hk8 (S 0) hS0_in_I with ⟨r0, hr0_le, hr0_true, hr0_false⟩
    have hSr0_false : S r0 ⟨(k + 1) / 2 - 1, by omega⟩ = false := by
      have heq : S r0 = (L0004a2.FD k)^[r0] (S 0) := by
        simpa [Nat.zero_add] using hstep_iterate 0 r0 hr0_true r0 le_rfl
      rw [heq]
      exact hr0_false
    let φ : ℕ × ℕ → ℕ := fun p => PS + (p.1 + p.2 - PS) % NS
    have hsub : Finset.Ico PS (PS + NS) ⊆ (E ×ˢ Finset.range ((k + 1) / 2)).image φ := by
      intro i hi
      have hi_ge : PS ≤ i := (Finset.mem_Ico.mp hi).1
      have hi_lt : i < PS + NS := (Finset.mem_Ico.mp hi).2
      set i' := i + ((k + 1) / 2) * NS with hi'_def
      have hr0_le_i' : r0 ≤ i' := by
        have : (k + 1) / 2 ≤ ((k + 1) / 2) * NS := Nat.le_mul_of_pos_right _ hNS_pos
        omega
      let E_le : Finset ℕ :=
        (Finset.range (i' + 1)).filter (fun j : ℕ => S j ⟨(k + 1) / 2 - 1, by omega⟩ = false)
      have hE_le_ne : E_le.Nonempty := by
        refine ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hSr0_false⟩⟩
      let j := E_le.max' hE_le_ne
      have hj_mem : j ∈ E_le := Finset.max'_mem E_le hE_le_ne
      have hj_le : j ≤ i' := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
        omega
      have hj_false : S j ⟨(k + 1) / 2 - 1, by omega⟩ = false :=
        (Finset.mem_filter.mp hj_mem).2
      have hSjp1_in_I : L0006.InI k (S (j + 1)) := by
        rw [((hstep' j).2 hj_false).2]
        exact FE_in_I k (S j)
      rcases FD_run_bound k hk hk8 (S (j + 1)) hSjp1_in_I with ⟨r, hr_le, hr_true, hr_false⟩
      have hnext_false : S (j + 1 + r) ⟨(k + 1) / 2 - 1, by omega⟩ = false := by
        rw [hstep_iterate (j + 1) r hr_true r le_rfl]
        exact hr_false
      have hi'_le : i' ≤ j + r := by
        by_contra hgt
        have hmem' : j + 1 + r ∈ E_le :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnext_false⟩
        have hle_max := Finset.le_max' E_le (j + 1 + r) hmem'
        omega
      have hd_lt : i' - j < (k + 1) / 2 := by omega
      have hj_ge_PS : PS ≤ j := by
        have : (k + 1) / 2 ≤ ((k + 1) / 2) * NS := Nat.le_mul_of_pos_right _ hNS_pos
        omega
      let j0 := PS + (j - PS) % NS
      have hj0_mem : j0 ∈ E := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
        · have := Nat.mod_lt (j - PS) hNS_pos
          omega
        · have heq := isPeriodFrom_mod hNS_pos hS_per j hj_ge_PS
          rw [heq]
          exact hj_false
      refine Finset.mem_image.mpr ⟨(j0, i' - j),
        Finset.mem_product.mpr ⟨hj0_mem, Finset.mem_range.mpr hd_lt⟩, ?_⟩
      dsimp only [φ]
      have hmod1 : (j0 + (i' - j) - PS) % NS = ((j - PS) % NS + (i' - j)) % NS := by
        congr 1
        omega
      have hmod2 : ((j - PS) % NS + (i' - j)) % NS = ((j - PS) + (i' - j)) % NS := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hmod3 : ((j - PS) + (i' - j)) % NS = ((i - PS) + ((k + 1) / 2) * NS) % NS := by
        congr 1
        omega
      rw [hmod1, hmod2, hmod3, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hE_pos : 1 ≤ E.card := by
      have hPS_mem : PS ∈ Finset.Ico PS (PS + NS) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      rcases Finset.mem_image.mp (hsub hPS_mem) with ⟨⟨j0, _⟩, hp_mem, _⟩
      exact Finset.card_pos.mpr ⟨j0, (Finset.mem_product.mp hp_mem).1⟩
    have hNS_le : NS ≤ ((k + 1) / 2) * E.card := by
      have hcard := Finset.card_le_card hsub
      calc
        NS = (Finset.Ico PS (PS + NS)).card := by
          rw [Nat.card_Ico]
          omega
        _ ≤ ((E ×ˢ Finset.range ((k + 1) / 2)).image φ).card := hcard
        _ ≤ (E ×ˢ Finset.range ((k + 1) / 2)).card := Finset.card_image_le
        _ = E.card * (Finset.range ((k + 1) / 2)).card := Finset.card_product _ _
        _ = E.card * ((k + 1) / 2) := by rw [Finset.card_range]
        _ = ((k + 1) / 2) * E.card := mul_comm _ _
    exact ⟨n, hmono, hiff, hstep', hper, hE_pos, hN_le, hNS_le⟩

end NimD
