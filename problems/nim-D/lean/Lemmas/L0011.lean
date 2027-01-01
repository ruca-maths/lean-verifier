import NimD.Defs
import NimD.Statements.L0004a2
import NimD.Statements.L0006
import NimD.Statements.L0008
import NimD.Statements.L0011

set_option autoImplicit false

namespace NimD

/-! ### 1. FDVal / FEVal / IsFirstZero の基本補題 -/

private theorem fdVal_odd {k : ℕ} {S : Fin k → Bool} {n : ℕ}
    (h0 : n ≠ 0) (hk : n ≠ k) (hm1 : n ≠ (k + 1) / 2 - 1) (hodd : n % 2 = 1)
    (hlt : (k + 1) / 2 + (n + 1) / 2 - 1 < k) :
    L0004a2.FDVal k S n = !(S ⟨(k + 1) / 2 + (n + 1) / 2 - 1, hlt⟩) := by
  rw [L0004a2.FDVal, dif_neg h0]
  dsimp only
  rw [if_neg hk, if_neg hm1, if_pos hodd, dif_pos hlt]

private theorem feVal_odd {k : ℕ} {S : Fin k → Bool} {n : ℕ}
    (hodd : n % 2 = 1) :
    L0004a2.FEVal k S n = true := by
  have h0 : n ≠ 0 := by omega
  rw [L0004a2.FEVal, dif_neg h0, if_pos hodd]

private theorem feVal_even {k : ℕ} {S : Fin k → Bool} {n : ℕ}
    (h0 : n ≠ 0) (heven : ¬ n % 2 = 1)
    (hlt : (k + 1) / 2 + n / 2 - 1 < k) :
    L0004a2.FEVal k S n =
      ((!(L0004a2.FEVal k S (n / 2))) && (!(S ⟨(k + 1) / 2 + n / 2 - 1, hlt⟩))) := by
  rw [L0004a2.FEVal, dif_neg h0, if_neg heven, dif_pos hlt]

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

/-! ### 2. 初等 2 進付値 `v2` と `padicValNat 2` の一致・基本性質 -/

private def v2 (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then v2 (n / 2) + 1
  else 0
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem v2_odd {n : ℕ} (hodd : n % 2 = 1) : v2 n = 0 := by
  have h0 : n ≠ 0 := by omega
  have hne : ¬ n % 2 = 0 := by omega
  rw [v2, dif_neg h0, if_neg hne]

private theorem v2_even {n : ℕ} (h0 : n ≠ 0) (heven : n % 2 = 0) :
    v2 n = v2 (n / 2) + 1 := by
  rw [v2, dif_neg h0, if_pos heven]

private theorem v2_eq_padicValNat (n : ℕ) : v2 n = padicValNat 2 n := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [v2, padicValNat.zero]
    · by_cases heven : n % 2 = 0
      · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        have hmul : n = 2 * (n / 2) := by omega
        have hself : padicValNat 2 2 = 1 := padicValNat.self (by decide)
        rw [v2_even h0 heven, ih (n / 2) hlt]
        conv_rhs => rw [hmul]
        rw [padicValNat.mul (by decide) (by omega), hself]
        omega
      · have hodd : n % 2 = 1 := by omega
        have hndvd : ¬ (2 ∣ n) := by omega
        rw [v2_odd hodd, padicValNat.eq_zero_of_not_dvd hndvd]

private theorem v2_add_of_lt :
    ∀ q b : ℕ, 0 < q → v2 q < v2 b → v2 (b + q) = v2 q := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro b hq hlt
    have hb0 : b ≠ 0 := by
      intro h
      subst h
      have hv0 : v2 0 = 0 := by simp [v2]
      rw [hv0] at hlt
      omega
    by_cases hqodd : q % 2 = 1
    · have hb_even : b % 2 = 0 := by
        by_contra hbne
        have hbodd : b % 2 = 1 := by omega
        rw [v2_odd hqodd, v2_odd hbodd] at hlt
        omega
      have hsum_odd : (b + q) % 2 = 1 := by omega
      rw [v2_odd hsum_odd, v2_odd hqodd]
    · have hq_even : q % 2 = 0 := by omega
      have hb_even : b % 2 = 0 := by
        by_contra hbne
        have hbodd : b % 2 = 1 := by omega
        rw [v2_odd hbodd] at hlt
        omega
      have hsum_even : (b + q) % 2 = 0 := by omega
      have hq_div : q / 2 < q := Nat.div_lt_self hq (by decide)
      have hq_pos : 0 < q / 2 := by omega
      have hv_lt : v2 (q / 2) < v2 (b / 2) := by
        rw [v2_even (by omega) hq_even, v2_even hb0 hb_even] at hlt
        omega
      have hdiv_add : (b + q) / 2 = b / 2 + q / 2 := by omega
      rw [v2_even (by omega) hsum_even, hdiv_add,
          ih (q / 2) hq_div (b / 2) hq_pos hv_lt,
          v2_even (by omega) hq_even]

private theorem v2_B_ge_three (Q : ℕ) : 3 ≤ v2 (24 * Q + 8) := by
  rw [v2_even (by omega) (by omega)]
  have h1 : (24 * Q + 8) / 2 = 12 * Q + 4 := by omega
  rw [h1, v2_even (by omega) (by omega)]
  have h2 : (12 * Q + 4) / 2 = 6 * Q + 2 := by omega
  rw [h2, v2_even (by omega) (by omega)]
  omega

private theorem v2_km1_eq_three (Q : ℕ) : v2 (32 * Q + 8) = 3 := by
  rw [v2_even (by omega) (by omega)]
  have h1 : (32 * Q + 8) / 2 = 16 * Q + 4 := by omega
  rw [h1, v2_even (by omega) (by omega)]
  have h2 : (16 * Q + 4) / 2 = 8 * Q + 2 := by omega
  rw [h2, v2_even (by omega) (by omega)]
  have h3 : (8 * Q + 2) / 2 = 4 * Q + 1 := by omega
  rw [h3, v2_odd (by omega)]

/-! ### 3. `LHist` / `collectA` / `stepLabel` と `L_char` -/

private theorem LHist_length (k n : ℕ) : (LHist k n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [LHist, ih]

private theorem LHist_getElem (k n i : ℕ) (hi : i < (LHist k n).length) :
    (LHist k n)[i] = L k (n - i) := by
  induction n generalizing i with
  | zero =>
    have hi0 : i = 0 := by
      rw [LHist_length] at hi
      omega
    subst hi0
    rfl
  | succ n ih =>
    cases i with
    | zero =>
      simp [LHist, L]
    | succ j =>
      have hj : j < (LHist k n).length := by
        rw [LHist_length] at hi ⊢
        omega
      simp only [LHist, List.getElem_cons_succ]
      rw [ih j hj]
      congr 1
      omega

private theorem LHist_take_self {k n : ℕ} (hn : n < k) :
    (LHist k n).take k = LHist k n :=
  List.take_of_length_le (by rw [LHist_length]; omega)

private theorem mem_collectA_ge {x : ℕ} {ls : List Label} {y : ℕ}
    (h : y ∈ collectA x ls) : x ≤ y := by
  induction ls generalizing x with
  | nil => simp [collectA] at h
  | cons lbl rest ih =>
    simp only [collectA] at h
    cases lbl with
    | top =>
      simp only [List.mem_cons] at h
      rcases h with rfl | hrest
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (ih hrest)
    | single q =>
      by_cases hq : q = x
      · simp only [if_pos hq, List.mem_cons] at h
        rcases h with rfl | hrest
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_succ _) (ih hrest)
      · simp only [if_neg hq] at h
        exact Nat.le_trans (Nat.le_succ _) (ih h)
    | bot =>
      exact Nat.le_trans (Nat.le_succ _) (ih h)

private theorem collectA_eq_singleton {x : ℕ} {ls : List Label} {n : ℕ}
    (hmem : n ∈ collectA x ls) (hall : ∀ y ∈ collectA x ls, y = n) :
    collectA x ls = [n] := by
  induction ls generalizing x with
  | nil => simp [collectA] at hmem
  | cons lbl rest ih =>
    simp only [collectA] at hmem hall ⊢
    cases lbl with
    | top =>
      have hx : x = n := hall x (by simp)
      subst hx
      have hnil : collectA (x + 1) rest = [] := by
        cases hc : collectA (x + 1) rest with
        | nil => rfl
        | cons z zs =>
          have hz_ge : x + 1 ≤ z := mem_collectA_ge (by rw [hc]; simp)
          have hz_eq : z = x := hall z (by simp [hc])
          omega
      simp [hnil]
    | single q =>
      by_cases hq : q = x
      · simp only [if_pos hq] at hmem hall ⊢
        have hx : x = n := hall x (by simp)
        subst hx
        have hnil : collectA (x + 1) rest = [] := by
          cases hc : collectA (x + 1) rest with
          | nil => rfl
          | cons z zs =>
            have hz_ge : x + 1 ≤ z := mem_collectA_ge (by rw [hc]; simp)
            have hz_eq : z = x := hall z (by simp [hc])
            omega
        simp [hnil]
      · simp only [if_neg hq] at hmem hall ⊢
        exact ih hmem hall
    | bot =>
      exact ih hmem hall

private theorem stepLabel_eq_single_of_eq {k : ℕ} {hist : List Label} {n : ℕ}
    (h : collectA 1 (hist.take k) = [n]) :
    stepLabel k hist = Label.single n := by
  unfold stepLabel
  rw [h]

private theorem stepLabel_eq_bot_of_two_mem {k : ℕ} {hist : List Label} {a b : ℕ}
    (ha : a ∈ collectA 1 (hist.take k)) (hb : b ∈ collectA 1 (hist.take k)) (hab : a ≠ b) :
    stepLabel k hist = Label.bot := by
  unfold stepLabel
  cases hc : collectA 1 (hist.take k) with
  | nil => simp [hc] at ha
  | cons x xs =>
    cases xs with
    | nil =>
      rw [hc] at ha hb
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    | cons y ys => rfl

private theorem mem_collectA {x : ℕ} {ls : List Label} {y : ℕ} :
    y ∈ collectA x ls ↔
      ∃ (i : ℕ) (hi : i < ls.length),
        y = x + i ∧
        (ls[i]'hi = Label.top ∨ ls[i]'hi = Label.single y) := by
  induction ls generalizing x with
  | nil => simp [collectA]
  | cons lbl rest ih =>
    simp only [collectA, List.length_cons]
    constructor
    · intro hy
      cases lbl with
      | top =>
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hrest
        · exact ⟨0, Nat.zero_lt_succ _, by omega, Or.inl rfl⟩
        · obtain ⟨i, hi, rfl, hlbl⟩ := ih.mp hrest
          exact ⟨i + 1, Nat.succ_lt_succ hi, by omega, hlbl⟩
      | single q =>
        by_cases hq : q = x
        · simp only [if_pos hq, List.mem_cons] at hy
          rcases hy with rfl | hrest
          · exact ⟨0, Nat.zero_lt_succ _, by omega, Or.inr (by simp [hq])⟩
          · obtain ⟨i, hi, rfl, hlbl⟩ := ih.mp hrest
            exact ⟨i + 1, Nat.succ_lt_succ hi, by omega, hlbl⟩
        · simp only [if_neg hq] at hy
          obtain ⟨i, hi, rfl, hlbl⟩ := ih.mp hy
          exact ⟨i + 1, Nat.succ_lt_succ hi, by omega, hlbl⟩
      | bot =>
        obtain ⟨i, hi, rfl, hlbl⟩ := ih.mp hy
        exact ⟨i + 1, Nat.succ_lt_succ hi, by omega, hlbl⟩
    · rintro ⟨i, hi, rfl, hlbl⟩
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero] at hlbl ⊢
        cases lbl with
        | top => simp
        | single q =>
          rcases hlbl with h | h
          · cases h
          · injection h with hqx
            simp [hqx]
        | bot =>
          rcases hlbl with h | h <;> cases h
      | succ j =>
        simp only [List.getElem_cons_succ] at hlbl
        have hmem_rest : x + (j + 1) ∈ collectA (x + 1) rest :=
          ih.mpr ⟨j, Nat.lt_of_succ_lt_succ hi, by omega, hlbl⟩
        cases lbl with
        | top => exact List.mem_cons_of_mem _ hmem_rest
        | single q =>
          dsimp only
          by_cases hq : q = x
          · rw [if_pos hq]; exact List.mem_cons_of_mem _ hmem_rest
          · rw [if_neg hq]; exact hmem_rest
        | bot => exact hmem_rest

private theorem L_char (k : ℕ) :
    ∀ n : ℕ, 1 ≤ n → n ≤ k →
      (L k n = Label.single n ∨ L k n = Label.bot) ∧
      (L k n = Label.single n ↔ v2 n % 2 = 0) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1 hk
    have hpred : n = (n - 1) + 1 := by omega
    have hL : L k n = stepLabel k (LHist k (n - 1)) := by
      conv_lhs => rw [hpred]
      rfl
    have htake : (LHist k (n - 1)).take k = LHist k (n - 1) :=
      LHist_take_self (by omega)
    have hmem_n : n ∈ collectA 1 ((LHist k (n - 1)).take k) := by
      rw [htake, mem_collectA]
      refine ⟨n - 1, ?_, by omega, Or.inl ?_⟩
      · rw [LHist_length]; omega
      · rw [LHist_getElem]
        have hsub : n - 1 - (n - 1) = 0 := by omega
        rw [hsub]
        rfl
    have hmem_imp : ∀ y ∈ collectA 1 ((LHist k (n - 1)).take k),
        y = n ∨ (n = 2 * y ∧ v2 y % 2 = 0) := by
      intro y hy
      rw [htake, mem_collectA] at hy
      obtain ⟨i, hi, hy_eq, hlbl⟩ := hy
      have hi_le : i ≤ n - 1 := by rw [LHist_length] at hi; omega
      rw [LHist_getElem] at hlbl
      have hdiff_lt : n - 1 - i < n := by omega
      by_cases hd0 : n - 1 - i = 0
      · left; omega
      · right
        have hdiff_ge : 1 ≤ n - 1 - i := by omega
        have hih := ih (n - 1 - i) hdiff_lt hdiff_ge (by omega)
        rcases hlbl with htop | hsing
        · rcases hih.1 with hs | hb
          · rw [hs] at htop; cases htop
          · rw [hb] at htop; cases htop
        · rcases hih.1 with hs | hb
          · rw [hs] at hsing
            injection hsing with hqy
            have hv := hih.2.mp hs
            have hn2y : n = 2 * y := by omega
            have hdy : n - 1 - i = y := by omega
            rw [hdy] at hv
            exact ⟨hn2y, hv⟩
          · rw [hb] at hsing; cases hsing
    by_cases hodd : n % 2 = 1
    · have hsingle : L k n = Label.single n := by
        rw [hL]
        apply stepLabel_eq_single_of_eq
        apply collectA_eq_singleton hmem_n
        intro y hy
        rcases hmem_imp y hy with rfl | ⟨hn2y, _⟩
        · rfl
        · omega
      refine ⟨Or.inl hsingle, ?_⟩
      simp [hsingle, v2_odd hodd]
    · have heven : n % 2 = 0 := by omega
      have hhalf_ge : 1 ≤ n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      have hih_half := ih (n / 2) hhalf_lt hhalf_ge (by omega)
      by_cases hvh : v2 (n / 2) % 2 = 0
      · have hmem_half : n / 2 ∈ collectA 1 ((LHist k (n - 1)).take k) := by
          rw [htake, mem_collectA]
          refine ⟨n / 2 - 1, ?_, by omega, Or.inr ?_⟩
          · rw [LHist_length]; omega
          · rw [LHist_getElem]
            have hsub : n - 1 - (n / 2 - 1) = n / 2 := by omega
            rw [hsub]
            exact hih_half.2.mpr hvh
        have hbot : L k n = Label.bot := by
          rw [hL]
          exact stepLabel_eq_bot_of_two_mem hmem_half hmem_n (by omega)
        have hvn : v2 n % 2 ≠ 0 := by
          rw [v2_even (by omega) heven]; omega
        refine ⟨Or.inr hbot, ?_⟩
        constructor
        · intro hs; rw [hbot] at hs; cases hs
        · intro hv; exact absurd hv hvn
      · have hsingle : L k n = Label.single n := by
          rw [hL]
          apply stepLabel_eq_single_of_eq
          apply collectA_eq_singleton hmem_n
          intro y hy
          rcases hmem_imp y hy with rfl | ⟨hn2y, hvy⟩
          · rfl
          · have hyh : y = n / 2 := by omega
            rw [hyh] at hvy
            exact absurd hvy hvh
        have hvn : v2 n % 2 = 0 := by
          rw [v2_even (by omega) heven]; omega
        exact ⟨Or.inl hsingle, by simp [hsingle, hvn]⟩

/-! ### 4. 主定理 `L0011` -/

theorem L0011 : L0011.Stmt := by
  intro k hk B v mIdx hkmod hv_even
  have hB_eq : B = 24 * (k / 32) + 8 := by
    dsimp only [B]
    omega
  have hkm1_eq : k - 1 = 32 * (k / 32) + 8 := by omega
  have hv_eq : v = v2 B := (v2_eq_padicValNat B).symm
  have hv_ge3 : 3 ≤ v := by
    rw [hv_eq, hB_eq]
    exact v2_B_ge_three (k / 32)
  have hv_ge4 : 4 ≤ v := by omega
  have hv_km1 : v2 (k - 1) = 3 := by
    rw [hkm1_eq]
    exact v2_km1_eq_three (k / 32)
  -- (1) S_0 ∈ Ω_v(k)
  have hS0_omega : L0011.InOmega k v (L0006.S0 k) := by
    intro j _
    unfold L0006.S0
    dsimp only
    rw [decide_eq_true_eq, ← v2_eq_padicValNat (j.val + 1)]
    exact (L_char k (j.val + 1) (by omega) (by omega)).2
  -- (2) X ∈ Ω_v(k) → X mIdx = true ∧ FD k X mIdx = false ∧ FE k (FD k X) ∈ Ω_v(k)
  have hstep :
      ∀ X : Fin k → Bool,
        L0011.InOmega k v X →
        X mIdx = true ∧
        L0004a2.FD k X mIdx = false ∧
        L0011.InOmega k v (L0004a2.FE k (L0004a2.FD k X)) := by
    intro X hX
    have hXm : X mIdx = true := by
      have hv_m : padicValNat 2 (mIdx.val + 1) = 0 := by
        rw [← v2_eq_padicValNat]
        exact v2_odd (by dsimp only [mIdx]; omega)
      exact (hX mIdx (by rw [hv_m]; omega)).mpr (by rw [hv_m])
    have hFDm : L0004a2.FD k X mIdx = false := by
      change L0004a2.FDVal k X ((k + 1) / 2 - 1 + 1) = false
      have hidx : (k + 1) / 2 - 1 + 1 = (k + 1) / 2 := by omega
      rw [hidx]
      rw [fdVal_odd (by omega) (by omega) (by omega) (by omega) (by omega)]
      have hB_idx : (k + 1) / 2 + ((k + 1) / 2 + 1) / 2 - 1 + 1 = B := by
        dsimp only [B]; omega
      have hX_B : X ⟨(k + 1) / 2 + ((k + 1) / 2 + 1) / 2 - 1, by omega⟩ = true := by
        have hv_B :
            padicValNat 2 ((⟨(k + 1) / 2 + ((k + 1) / 2 + 1) / 2 - 1, by omega⟩ : Fin k).val + 1) = v := by
          dsimp only [v]
          rw [hB_idx]
        exact (hX _ (by rw [hv_B])).mpr (by rw [hv_B]; exact hv_even)
      rw [hX_B]
      rfl
    have hFE_aux :
        ∀ n : ℕ, 1 ≤ n → n ≤ k → v2 n ≤ v →
          (L0004a2.FEVal k (L0004a2.FD k X) n = true ↔ v2 n % 2 = 0) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn1 hnk hvn
        by_cases hodd : n % 2 = 1
        · rw [feVal_odd hodd, v2_odd hodd]
          simp
        · have heven : n % 2 = 0 := by omega
          have hlt_idx : (k + 1) / 2 + n / 2 - 1 < k := by omega
          rw [feVal_even (by omega) hodd hlt_idx]
          have hhalf_ge : 1 ≤ n / 2 := by omega
          have hhalf_lt : n / 2 < n := by omega
          have hv_n : v2 n = v2 (n / 2) + 1 := v2_even (by omega) heven
          have hih := ih (n / 2) hhalf_lt hhalf_ge (by omega) (by omega)
          by_cases hvn_odd : v2 n % 2 = 1
          · have hvh_even : v2 (n / 2) % 2 = 0 := by omega
            have hFE_half : L0004a2.FEVal k (L0004a2.FD k X) (n / 2) = true :=
              hih.mpr hvh_even
            rw [hFE_half]
            simp [hvn_odd]
          · have hvn_even : v2 n % 2 = 0 := by omega
            have hvh_odd : v2 (n / 2) % 2 = 1 := by omega
            have hFE_half : L0004a2.FEVal k (L0004a2.FD k X) (n / 2) = false := by
              cases hc : L0004a2.FEVal k (L0004a2.FD k X) (n / 2) with
              | false => rfl
              | true =>
                have := hih.mp hc
                omega
            have hq_even : (n / 2) % 2 = 0 := by
              by_contra hqne
              have hqodd : (n / 2) % 2 = 1 := by omega
              have := v2_odd hqodd
              omega
            have hne_km1 : n ≠ k - 1 := by
              intro heq
              rw [heq, hv_km1] at hvn_even
              omega
            have hFD_arg :
                L0004a2.FD k X ⟨(k + 1) / 2 + n / 2 - 1, hlt_idx⟩ = false := by
              change L0004a2.FDVal k X ((k + 1) / 2 + n / 2 - 1 + 1) = false
              have harg : (k + 1) / 2 + n / 2 - 1 + 1 = (k + 1) / 2 + n / 2 := by omega
              rw [harg]
              rw [fdVal_odd (by omega) (by omega) (by omega) (by omega) (by omega)]
              have hBq_eq :
                  (k + 1) / 2 + ((k + 1) / 2 + n / 2 + 1) / 2 - 1 + 1 = B + n / 4 := by
                dsimp only [B]; omega
              have hv_q : v2 (n / 4) + 2 = v2 n := by
                have h1 : v2 (n / 2) = v2 (n / 4) + 1 := by
                  have := v2_even (by omega) hq_even
                  have hd : n / 2 / 2 = n / 4 := by omega
                  rw [hd] at this
                  exact this
                omega
              have hv_Bq : v2 (B + n / 4) = v2 (n / 4) :=
                v2_add_of_lt (n / 4) B (by omega) (by omega)
              have hX_Bq :
                  X ⟨(k + 1) / 2 + ((k + 1) / 2 + n / 2 + 1) / 2 - 1, by omega⟩ = true := by
                have hv_fin :
                    padicValNat 2
                      ((⟨(k + 1) / 2 + ((k + 1) / 2 + n / 2 + 1) / 2 - 1, by omega⟩ : Fin k).val + 1) =
                      v2 (n / 4) := by
                  rw [← v2_eq_padicValNat]
                  dsimp only
                  rw [hBq_eq, hv_Bq]
                exact (hX _ (by rw [hv_fin]; omega)).mpr (by rw [hv_fin]; omega)
              rw [hX_Bq]
              rfl
            rw [hFE_half, hFD_arg]
            simp [hvn_even]
    have hFE_omega : L0011.InOmega k v (L0004a2.FE k (L0004a2.FD k X)) := by
      intro j hj
      rw [← v2_eq_padicValNat] at hj ⊢
      exact hFE_aux (j.val + 1) (by omega) (by omega) hj
    exact ⟨hXm, hFDm, hFE_omega⟩
  have hfirst1 : ∀ X : Fin k → Bool, L0011.InOmega k v X → L0008.IsFirstZero k hk X 1 := by
    intro X hX
    have hs := hstep X hX
    refine ⟨by omega, ?_, hs.2.1⟩
    intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    exact hs.1
  -- (3) 存在・一意性・minPreperiod = 0・minPeriod = 1
  refine ⟨hS0_omega, hstep, ?_, ?_⟩
  · let Z : ℕ → (Fin k → Bool) :=
      Nat.rec (L0006.S0 k) (fun _ s => L0004a2.FE k (L0004a2.FD k s))
    let rk : ℕ → ℕ := fun _ => 1
    have hinv : ∀ t : ℕ, L0011.InOmega k v (Z t) := by
      intro t
      induction t with
      | zero => exact hS0_omega
      | succ t ih => exact (hstep (Z t) ih).2.2
    refine ⟨Z, rk, rfl, ?_, ?_⟩
    · intro t
      exact hfirst1 (Z t) (hinv t)
    · intro t
      rfl
  · intro Z rk hrun
    have hall : ∀ t : ℕ, L0011.InOmega k v (Z t) ∧ rk t = 1 := by
      intro t
      induction t with
      | zero =>
        have hI0 : L0011.InOmega k v (Z 0) := by
          rw [hrun.1]
          exact hS0_omega
        have hr0 : rk 0 = 1 :=
          isFirstZero_unique (hrun.2.1 0) (hfirst1 (Z 0) hI0)
        exact ⟨hI0, hr0⟩
      | succ t ih =>
        have hZt1 : Z (t + 1) = L0004a2.FE k (L0004a2.FD k (Z t)) := by
          rw [hrun.2.2 t, ih.2]
          rfl
        have hIt1 : L0011.InOmega k v (Z (t + 1)) := by
          rw [hZt1]
          exact (hstep (Z t) ih.1).2.2
        have hrt1 : rk (t + 1) = 1 :=
          isFirstZero_unique (hrun.2.1 (t + 1)) (hfirst1 (Z (t + 1)) hIt1)
        exact ⟨hIt1, hrt1⟩
    have hper1 : minPeriod rk = 1 := by
      unfold minPeriod
      have hmem1 : 1 ∈ { t : ℕ | 0 < t ∧ ∃ p : ℕ, IsPeriodFrom rk p t } := by
        refine ⟨by omega, 0, ?_⟩
        intro n _
        rw [(hall (n + 1)).2, (hall n).2]
      have hle : sInf { t : ℕ | 0 < t ∧ ∃ p : ℕ, IsPeriodFrom rk p t } ≤ 1 :=
        Nat.sInf_le hmem1
      have hge : 1 ≤ sInf { t : ℕ | 0 < t ∧ ∃ p : ℕ, IsPeriodFrom rk p t } :=
        le_csInf ⟨1, hmem1⟩ (fun t ht => ht.1)
      omega
    have hpre0 : minPreperiod rk = 0 := by
      unfold minPreperiod
      have hmem0 : 0 ∈ { p : ℕ | IsPeriodFrom rk p (minPeriod rk) } := by
        intro n _
        rw [(hall (n + minPeriod rk)).2, (hall n).2]
      have hle : sInf { p : ℕ | IsPeriodFrom rk p (minPeriod rk) } ≤ 0 :=
        Nat.sInf_le hmem0
      omega
    exact ⟨hall, hpre0, hper1⟩

end NimD
