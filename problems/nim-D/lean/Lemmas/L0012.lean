import NimD.Defs
import NimD.Statements.L0004a2
import NimD.Statements.L0006
import NimD.Statements.L0012
import NimD.Lemmas.L0004a2
import NimD.Lemmas.L0006

set_option autoImplicit false

namespace NimD

/-! ### 1. Basic helper lemmas for FDVal / FEVal -/

private theorem fdVal_odd {k : ℕ} {S : Fin k → Bool} {n : ℕ}
    (h0 : n ≠ 0) (hk : n ≠ k) (hm1 : n ≠ (k + 1) / 2 - 1) (hodd : n % 2 = 1)
    (hlt : (k + 1) / 2 + (n + 1) / 2 - 1 < k) :
    L0004a2.FDVal k S n = !(S ⟨(k + 1) / 2 + (n + 1) / 2 - 1, hlt⟩) := by
  rw [L0004a2.FDVal, dif_neg h0]
  dsimp only
  rw [if_neg hk, if_neg hm1, if_pos hodd, dif_pos hlt]

private theorem fdVal_even {k : ℕ} {S : Fin k → Bool} {n : ℕ}
    (h0 : n ≠ 0) (hk : n ≠ k) (hm1 : n ≠ (k + 1) / 2 - 1) (heven : ¬ n % 2 = 1) :
    L0004a2.FDVal k S n = !(L0004a2.FDVal k S (n / 2)) := by
  rw [L0004a2.FDVal, dif_neg h0]
  dsimp only
  rw [if_neg hk, if_neg hm1, if_neg heven]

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

/-! ### 2. Elementary 2-adic valuation `v2` -/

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

private theorem v2_pow2_mul_odd (e v : ℕ) (hv : v % 2 = 1) :
    v2 (2 ^ e * v) = e := by
  induction e with
  | zero =>
    simp [v2_odd hv]
  | succ e ih =>
    have hmul : 2 ^ (e + 1) * v = 2 * (2 ^ e * v) := by
      rw [Nat.pow_succ]
      ring
    have hpos : 0 < 2 ^ e * v := Nat.mul_pos (Nat.pos_pow_of_pos e (by decide)) (by omega)
    rw [hmul, v2_even (by omega) (by omega)]
    have hdiv : 2 * (2 ^ e * v) / 2 = 2 ^ e * v := Nat.mul_div_right _ (by decide)
    rw [hdiv, ih]

/-! ### 3. `LHist` / `collectA` / `stepLabel` and `L_char` -/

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

/-! ### 4. Invariance of Ω_1 and backward iteration formula for FD -/

private theorem inOmega1_FE (k : ℕ) (T : Fin k → Bool) :
    L0006.InI k (L0004a2.FE k T) := by
  constructor
  · intro j hodd
    change L0004a2.FEVal k T (j.val + 1) = true
    exact feVal_odd hodd
  · intro j hmod4
    change L0004a2.FEVal k T (j.val + 1) = false
    have hlt : (k + 1) / 2 + (j.val + 1) / 2 - 1 < k := by omega
    rw [feVal_even (by omega) (by omega) hlt]
    rw [feVal_odd (by omega)]
    rfl

private theorem inI_val_of_le_one {k : ℕ} {S : Fin k → Bool} (hS : L0006.InI k S)
    {e v : ℕ} (hv_odd : v % 2 = 1) (he : e ≤ 1) (hlt : 2 ^ e * v - 1 < k) :
    S ⟨2 ^ e * v - 1, hlt⟩ = decide (e = 0) := by
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · have hodd : ((⟨2 ^ 0 * v - 1, hlt⟩ : Fin k).val + 1) % 2 = 1 := by
      change (2 ^ 0 * v - 1 + 1) % 2 = 1
      have : 2 ^ 0 * v - 1 + 1 = v := by simp; omega
      rw [this]
      exact hv_odd
    exact hS.1 ⟨2 ^ 0 * v - 1, hlt⟩ hodd
  · have hmod4 : ((⟨2 ^ 1 * v - 1, hlt⟩ : Fin k).val + 1) % 4 = 2 := by
      change (2 ^ 1 * v - 1 + 1) % 4 = 2
      have hv1 : 1 ≤ v := by omega
      have : 2 ^ 1 * v - 1 + 1 = 2 * v := by omega
      rw [this]
      omega
    exact hS.2 ⟨2 ^ 1 * v - 1, hlt⟩ hmod4

private theorem fdVal_pow2_mul {m k : ℕ} (hk : k = 2 * m - 1) (hm_even : m % 2 = 0)
    (hm_ge : 2 ≤ m) (T : Fin k → Bool) (e v : ℕ)
    (hv_odd : v % 2 = 1)
    (hu_le : 2 ^ e * v ≤ k)
    (hv_ne_m : v ≠ m - 1)
    (hv_ne_k : v ≠ k)
    (hnext_lt : (2 * m + 1 + v) / 2 - 1 < k) :
    L0004a2.FDVal k T (2 ^ e * v) =
      xor (decide ((e + 1) % 2 = 1)) (T ⟨(2 * m + 1 + v) / 2 - 1, hnext_lt⟩) := by
  induction e with
  | zero =>
    have hmul : 2 ^ 0 * v = v := by simp
    rw [hmul]
    have hhalf : (k + 1) / 2 = m := by omega
    have harg : (k + 1) / 2 + (v + 1) / 2 - 1 = (2 * m + 1 + v) / 2 - 1 := by omega
    have hlt' : (k + 1) / 2 + (v + 1) / 2 - 1 < k := by omega
    rw [fdVal_odd (by omega) hv_ne_k (by omega) hv_odd hlt']
    have hfin : (⟨(k + 1) / 2 + (v + 1) / 2 - 1, hlt'⟩ : Fin k) =
        ⟨(2 * m + 1 + v) / 2 - 1, hnext_lt⟩ := Fin.ext harg
    rw [hfin]
    cases T ⟨(2 * m + 1 + v) / 2 - 1, hnext_lt⟩ <;> rfl
  | succ e ih =>
    have hpow : 2 ^ (e + 1) * v = 2 * (2 ^ e * v) := by
      rw [Nat.pow_succ]
      ring
    have hpos : 0 < 2 ^ e * v := Nat.mul_pos (Nat.pos_pow_of_pos e (by decide)) (by omega)
    have hle_prev : 2 ^ e * v ≤ k := by rw [hpow] at hu_le; omega
    have hne0 : 2 ^ (e + 1) * v ≠ 0 := by rw [hpow]; omega
    have hnek : 2 ^ (e + 1) * v ≠ k := by
      intro heq
      rw [hpow] at heq
      omega
    have hnem : 2 ^ (e + 1) * v ≠ (k + 1) / 2 - 1 := by rw [hpow]; omega
    have hne_odd : ¬ (2 ^ (e + 1) * v) % 2 = 1 := by rw [hpow]; omega
    rw [fdVal_even hne0 hnek hnem hne_odd]
    have hdiv : 2 ^ (e + 1) * v / 2 = 2 ^ e * v := by
      rw [hpow, Nat.mul_div_right _ (by decide)]
    rw [hdiv, ih hle_prev]
    by_cases he : (e + 1) % 2 = 1
    · have he' : (e + 1 + 1) % 2 ≠ 1 := by omega
      simp [he, he']
    · have he' : (e + 1 + 1) % 2 = 1 := by omega
      simp [he, he']

private theorem fd_iter_step {m k : ℕ} (hk : k = 2 * m - 1) (hm_even : m % 2 = 0)
    (hm_ge : 2 ≤ m) (S : Fin k → Bool) (j e v u' : ℕ)
    (hv_odd : v % 2 = 1)
    (hu_pos : 1 ≤ 2 ^ e * v)
    (hu_le : 2 ^ e * v ≤ k)
    (hv_ne_m : v ≠ m - 1)
    (hv_ne_k : v ≠ k)
    (hu'_eq : u' = (2 * m + 1 + v) / 2)
    (hu'_pos : 1 ≤ u')
    (hu'_le : u' ≤ k) :
    ((L0004a2.FD k)^[j + 1] S) ⟨2 ^ e * v - 1, by omega⟩ =
      xor (decide ((e + 1) % 2 = 1)) (((L0004a2.FD k)^[j] S) ⟨u' - 1, by omega⟩) := by
  rw [Function.iterate_succ_apply']
  change L0004a2.FDVal k ((L0004a2.FD k)^[j] S) (2 ^ e * v - 1 + 1) = _
  have hsub : 2 ^ e * v - 1 + 1 = 2 ^ e * v := by omega
  rw [hsub]
  have hlt : (2 * m + 1 + v) / 2 - 1 < k := by omega
  rw [fdVal_pow2_mul hk hm_even hm_ge _ e v hv_odd hu_le hv_ne_m hv_ne_k hlt]
  have hfin : (⟨(2 * m + 1 + v) / 2 - 1, hlt⟩ : Fin k) = ⟨u' - 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hfin]

private theorem three_dvd_pow4_sub_one (j : ℕ) : 3 ∣ 4 ^ j - 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨4 * c + 1, ?_⟩
    have hpos : 1 ≤ 4 ^ j := Nat.pos_pow_of_pos j (by decide)
    rw [Nat.pow_succ]
    omega


/-! ### 5. Modular helpers for `L0012` -/

private theorem L0012_L_eq {r p q s m : ℕ}
    (hr : 2 ≤ r)
    (heq : (2 ^ (2 * r + 1) - 3) * q + 1 = 2 ^ (2 * p - 1) * s)
    (hm : m = 2 ^ (2 * r) * q) :
    2 * m + 1 = 3 * q + 2 ^ (2 * p - 1) * s := by
  have hpow2r1 : 3 ≤ 2 ^ (2 * r + 1) :=
    Nat.le_trans (by decide : 3 ≤ 2 ^ 5)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have h2m : 2 * m = 2 ^ (2 * r + 1) * q := by
    rw [hm, Nat.pow_succ]
    ring
  have hsub_add : 2 ^ (2 * r + 1) - 3 + 3 = 2 ^ (2 * r + 1) := Nat.sub_add_cancel hpow2r1
  have hmul : (2 ^ (2 * r + 1) - 3) * q + 3 * q = 2 * m := by
    rw [← Nat.add_mul, hsub_add, h2m]
  omega

private theorem L0012_basic_bounds {r q m k : ℕ}
    (hr : 2 ≤ r) (hq1 : 1 ≤ q)
    (hm : m = 2 ^ (2 * r) * q) (hk : k = 2 * m - 1) :
    16 ≤ m ∧ 16 * q ≤ m ∧ m % 2 = 0 ∧ 4 ∣ m ∧ 31 ≤ k ∧ k % 2 = 1 ∧
    k + 1 = 2 ^ (2 * r + 1) * q := by
  have hpow2r : 16 ≤ 2 ^ (2 * r) :=
    Nat.le_trans (by decide : 16 ≤ 2 ^ 4)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hm_ge16 : 16 ≤ m := by
    rw [hm]
    exact Nat.le_trans (by decide : 16 ≤ 16 * 1) (Nat.mul_le_mul hpow2r hq1)
  have hm_ge16q : 16 * q ≤ m := by
    rw [hm]
    exact Nat.mul_le_mul_right q hpow2r
  have hm_even : m % 2 = 0 := by
    have h2 : 2 ∣ 2 ^ (2 * r) := Nat.dvd_pow_self 2 (by omega)
    rcases h2 with ⟨t, ht⟩
    have : m = 2 * (t * q) := by rw [hm, ht]; ring
    omega
  have hm_div4 : 4 ∣ m := by
    have h4 : 4 ∣ 2 ^ (2 * r) := by
      have : 2 ^ 2 ∣ 2 ^ (2 * r) := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    rw [hm]
    exact dvd_mul_of_dvd_left h4 q
  have hkp1_eq : k + 1 = 2 ^ (2 * r + 1) * q := by
    have : 2 ^ (2 * r + 1) * q = 2 * m := by
      rw [hm, Nat.pow_succ]
      ring
    omega
  exact ⟨hm_ge16, hm_ge16q, hm_even, hm_div4, by omega, by omega, hkp1_eq⟩

private theorem L0012_part1 {r q k : ℕ}
    (hr : 2 ≤ r) (hq1 : 1 ≤ q) (hq_odd : q % 2 = 1)
    (hk_ge31 : 31 ≤ k) (hkp1_eq : k + 1 = 2 ^ (2 * r + 1) * q) :
    k ∈ K1 ∧
    padicValNat 2 (k + 1) = 2 * r + 1 ∧
    5 ≤ padicValNat 2 (k + 1) ∧
    padicValNat 2 (k + 1) % 2 = 1 := by
  have hv_kp1 : padicValNat 2 (k + 1) = 2 * r + 1 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [hkp1_eq, padicValNat.mul (by positivity) (by omega),
        padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ q),
        Nat.add_zero]
  have hK1 : k ∈ K1 := by
    refine ⟨by omega, ?_⟩
    rw [hv_kp1]
    omega
  exact ⟨hK1, hv_kp1, by rw [hv_kp1]; omega, by rw [hv_kp1]; omega⟩

private theorem L0012_part2 {r q m k : ℕ}
    (hr : 2 ≤ r) (hq1 : 1 ≤ q) (hq_odd : q % 2 = 1)
    (hm : m = 2 ^ (2 * r) * q) (hk : k = 2 * m - 1)
    (hm_ge16 : 16 ≤ m) :
    L0012.InOmega1Plus k m (L0006.S0 k) := by
  have hS0_inI : L0006.InI k (L0006.S0 k) := by
    constructor
    · intro j hodd
      unfold L0006.S0
      rw [decide_eq_true_eq]
      exact (L_char k (j.val + 1) (by omega) (by omega)).2.mpr (by rw [v2_odd hodd])
    · intro j hmod4
      unfold L0006.S0
      rw [decide_eq_false_iff_not]
      intro hsing
      have hv := (L_char k (j.val + 1) (by omega) (by omega)).2.mp hsing
      have hv1 : v2 (j.val + 1) = 1 := by
        rw [v2_even (by omega) (by omega), v2_odd (by omega)]
      omega
  have hm_sub_lt : m - 1 < k := by omega
  have hS0_m : L0006.S0 k ⟨m - 1, hm_sub_lt⟩ = true := by
    unfold L0006.S0
    rw [decide_eq_true_eq]
    refine (L_char k (m - 1 + 1) (by omega) (by omega)).2.mpr ?_
    have hsub : m - 1 + 1 = m := by omega
    rw [hsub, hm, v2_pow2_mul_odd (2 * r) q hq_odd]
    omega
  exact ⟨hS0_inI, ⟨hm_sub_lt, hS0_m⟩⟩

private theorem L0012_part3a {r p q s m k : ℕ}
    (hp2 : 2 ≤ p) (hq_odd : q % 2 = 1) (hs_odd : s % 2 = 1)
    (hm : m = 2 ^ (2 * r) * q) (hk : k = 2 * m - 1)
    (hm_ge16 : 16 ≤ m) (hm_even : m % 2 = 0)
    (hL_eq_2m1 : 2 * m + 1 = 3 * q + 2 ^ (2 * p - 1) * s)
    (S : Fin k → Bool) (hS_inI : L0006.InI k S)
    (hm_sub_lt : m - 1 < k) (hS_m : S ⟨m - 1, hm_sub_lt⟩ = true) :
    (∀ j : ℕ, j ≤ p - 1 →
      ∃ h : m - 1 < k, ((L0004a2.FD k)^[j] S) ⟨m - 1, h⟩ = true) ∧
    (∃ h : m - 1 < k, ((L0004a2.FD k)^[p] S) ⟨m - 1, h⟩ = false) := by
  let vm : ℕ → ℕ := fun j => q + 2 ^ (2 * p - 1 - 2 * j) * s * ((4 ^ j - 1) / 3)
  let up : ℕ := 2 * q + s * ((4 ^ p - 1) / 3)
  have hvm_rel : ∀ j : ℕ, j ≤ p - 1 → 3 * vm j + 2 ^ (2 * p - 1 - 2 * j) * s = 2 * m + 1 := by
    intro j hj
    dsimp only [vm]
    have hc := Nat.mul_div_cancel' (three_dvd_pow4_sub_one j)
    have h4pos : 1 ≤ 4 ^ j := Nat.pos_pow_of_pos j (by decide)
    have hpow_mul : 2 ^ (2 * p - 1 - 2 * j) * 4 ^ j = 2 ^ (2 * p - 1) := by
      have h4 : 4 ^ j = 2 ^ (2 * j) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]
      rw [h4, ← Nat.pow_add]
      congr 1
      omega
    calc
      3 * (q + 2 ^ (2 * p - 1 - 2 * j) * s * ((4 ^ j - 1) / 3)) + 2 ^ (2 * p - 1 - 2 * j) * s
          = 3 * q + 2 ^ (2 * p - 1 - 2 * j) * s * (3 * ((4 ^ j - 1) / 3)) + 2 ^ (2 * p - 1 - 2 * j) * s := by ring
      _ = 3 * q + 2 ^ (2 * p - 1 - 2 * j) * s * (4 ^ j - 1) + 2 ^ (2 * p - 1 - 2 * j) * s := by rw [hc]
      _ = 3 * q + 2 ^ (2 * p - 1 - 2 * j) * s * 4 ^ j := by
          have : 2 ^ (2 * p - 1 - 2 * j) * s * (4 ^ j - 1) + 2 ^ (2 * p - 1 - 2 * j) * s =
              2 ^ (2 * p - 1 - 2 * j) * s * ((4 ^ j - 1) + 1) := by ring
          rw [Nat.add_assoc, this, Nat.sub_add_cancel h4pos]
      _ = 3 * q + (2 ^ (2 * p - 1 - 2 * j) * 4 ^ j) * s := by ring
      _ = 3 * q + 2 ^ (2 * p - 1) * s := by rw [hpow_mul]
      _ = 2 * m + 1 := hL_eq_2m1.symm
  have hvm_odd : ∀ j : ℕ, j ≤ p - 1 → vm j % 2 = 1 := by
    intro j hj
    have hrel := hvm_rel j hj
    have h2dvd : 2 ∣ 2 ^ (2 * p - 1 - 2 * j) := Nat.dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨t, ht⟩
    have hmul2 : 2 ^ (2 * p - 1 - 2 * j) * s = 2 * (t * s) := by rw [ht]; ring
    rw [hmul2] at hrel
    omega
  have hvm_pos : ∀ j : ℕ, j ≤ p - 1 → 1 ≤ vm j := by
    intro j hj
    have := hvm_odd j hj
    omega
  have hvm_bound : ∀ j : ℕ, j ≤ p - 1 → vm j < m - 1 ∧ 2 * vm j ≤ k := by
    intro j hj
    have hrel := hvm_rel j hj
    omega
  have hvm_step : ∀ j : ℕ, j + 1 ≤ p - 1 →
      2 * vm (j + 1) = (2 * m + 1 + vm j) / 2 := by
    intro j hj
    have h1 := hvm_rel j (by omega)
    have h2 := hvm_rel (j + 1) hj
    have hpow_step : 2 ^ (2 * p - 1 - 2 * j) * s = 4 * (2 ^ (2 * p - 1 - 2 * (j + 1)) * s) := by
      have hpow : 2 ^ (2 * p - 1 - 2 * j) = 4 * 2 ^ (2 * p - 1 - 2 * (j + 1)) := by
        calc
          2 ^ (2 * p - 1 - 2 * j) = 2 ^ ((2 * p - 1 - 2 * (j + 1)) + 2) := by congr 1; omega
          _ = 4 * 2 ^ (2 * p - 1 - 2 * (j + 1)) := by rw [Nat.pow_add]; ring
      rw [hpow]; ring
    rw [hpow_step] at h1
    omega
  have hup_rel : 3 * up + s = 2 * (2 * m + 1) := by
    dsimp only [up]
    have hc := Nat.mul_div_cancel' (three_dvd_pow4_sub_one p)
    have h4pos : 1 ≤ 4 ^ p := Nat.pos_pow_of_pos p (by decide)
    have h4p : 4 ^ p = 2 * 2 ^ (2 * p - 1) := by
      calc
        4 ^ p = (2 ^ 2) ^ p := by rw [show (4 : ℕ) = 2 ^ 2 by decide]
        _ = 2 ^ (2 * p) := by rw [← Nat.pow_mul]
        _ = 2 ^ ((2 * p - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (2 * p - 1) := by rw [Nat.pow_succ]; ring
    calc
      3 * (2 * q + s * ((4 ^ p - 1) / 3)) + s
          = 6 * q + s * (3 * ((4 ^ p - 1) / 3)) + s := by ring
      _ = 6 * q + s * (4 ^ p - 1) + s := by rw [hc]
      _ = 6 * q + s * 4 ^ p := by
          have : s * (4 ^ p - 1) + s = s * ((4 ^ p - 1) + 1) := by ring
          rw [Nat.add_assoc, this, Nat.sub_add_cancel h4pos]
      _ = 2 * (3 * q + 2 ^ (2 * p - 1) * s) := by rw [h4p]; ring
      _ = 2 * (2 * m + 1) := by rw [← hL_eq_2m1]
  have hup_odd : up % 2 = 1 := by omega
  have hup_step : up = (2 * m + 1 + vm (p - 1)) / 2 := by
    have h1 := hvm_rel (p - 1) (by omega)
    have hpow1 : 2 ^ (2 * p - 1 - 2 * (p - 1)) = 2 := by
      calc
        2 ^ (2 * p - 1 - 2 * (p - 1)) = 2 ^ 1 := by congr 1; omega
        _ = 2 := by decide
    rw [hpow1] at h1
    omega
  have hup_pos : 1 ≤ up := by omega
  have hup_le : up ≤ k := by omega
  have hvm_shift : ∀ (t j : ℕ) (_ : 1 ≤ j) (hjp : j ≤ p - 1),
      ((L0004a2.FD k)^[t + 1] S) ⟨2 * vm j - 1, by
        have := hvm_bound j hjp; omega⟩ =
      if hlt : j < p - 1 then
        ((L0004a2.FD k)^[t] S) ⟨2 * vm (j + 1) - 1, by
          have := hvm_bound (j + 1) (by omega); omega⟩
      else
        ((L0004a2.FD k)^[t] S) ⟨up - 1, by omega⟩ := by
    intro t j hj1 hjp
    have hbo := hvm_bound j hjp
    by_cases hlt : j < p - 1
    · rw [dif_pos hlt]
      have hbo2 := hvm_bound (j + 1) (by omega)
      have hstep := fd_iter_step hk hm_even (by omega) S t 1 (vm j) (2 * vm (j + 1))
        (hvm_odd j hjp)
        (by have := hvm_pos j hjp; omega)
        (by omega) (by omega) (by omega)
        (hvm_step j (by omega))
        (by have := hvm_pos (j + 1) (by omega); omega)
        (by omega)
      simpa using hstep
    · rw [dif_neg hlt]
      have hjeq : j = p - 1 := by omega
      subst hjeq
      have hstep := fd_iter_step hk hm_even (by omega) S t 1 (vm (p - 1)) up
        (hvm_odd (p - 1) hjp)
        (by have := hvm_pos (p - 1) hjp; omega)
        (by omega) (by omega) (by omega)
        hup_step hup_pos hup_le
      simpa using hstep
  have hvm_val : ∀ (t j : ℕ) (_ : 1 ≤ j) (hjp : j ≤ p - 1), t + j ≤ p →
      ((L0004a2.FD k)^[t] S) ⟨2 * vm j - 1, by
        have := hvm_bound j hjp; omega⟩ = decide (t + j = p) := by
    intro t
    induction t with
    | zero =>
      intro j hj1 hjp _
      have hlt_j : 2 ^ 1 * vm j - 1 < k := by
        have := hvm_bound j hjp; omega
      have hval := inI_val_of_le_one hS_inI (hvm_odd j hjp) (by omega) hlt_j
      have hne : 0 + j ≠ p := by omega
      rw [decide_eq_false hne]
      simpa using hval
    | succ t ih =>
      intro j hj1 hjp hsum
      rw [hvm_shift t j hj1 hjp]
      by_cases hlt : j < p - 1
      · rw [dif_pos hlt]
        have := ih (j + 1) (by omega) (by omega) (by omega)
        simpa [show t + (j + 1) = t + 1 + j by omega] using this
      · rw [dif_neg hlt]
        have hjeq : j = p - 1 := by omega
        have ht0 : t = 0 := by omega
        subst hjeq; subst ht0
        have hval := inI_val_of_le_one hS_inI (e := 0) (v := up) hup_odd (by omega) (by omega)
        have hpeq : 0 + 1 + (p - 1) = p := by omega
        rw [decide_eq_true hpeq]
        simpa using hval
  have hm_fd_succ : ∀ t : ℕ,
      ((L0004a2.FD k)^[t + 1] S) ⟨m - 1, hm_sub_lt⟩ =
      !(((L0004a2.FD k)^[t] S) ⟨2 * vm 1 - 1, by
        have := hvm_bound 1 (by omega); omega⟩) := by
    intro t
    have hvm1_eq : 2 * vm 1 = (2 * m + 1 + q) / 2 := by
      have h0 := hvm_step 0 (by omega)
      have hvm0 : vm 0 = q := by simp [vm]
      rw [hvm0] at h0
      exact h0
    have hstep := fd_iter_step hk hm_even (by omega) S t (2 * r) q (2 * vm 1)
      hq_odd
      (by rw [← hm]; omega)
      (by rw [← hm]; omega)
      (by omega) (by omega)
      hvm1_eq
      (by have := hvm_pos 1 (by omega); omega)
      (by have := hvm_bound 1 (by omega); omega)
    have hdec : decide ((2 * r + 1) % 2 = 1) = true := by
      rw [decide_eq_true_eq]; omega
    rw [hdec] at hstep
    have hfin : (⟨2 ^ (2 * r) * q - 1, by rw [← hm]; omega⟩ : Fin k) = ⟨m - 1, hm_sub_lt⟩ :=
      Fin.ext (by dsimp only; rw [← hm])
    rw [hfin] at hstep
    simpa using hstep
  have hfd_true : ∀ j : ℕ, j ≤ p - 1 →
      ∃ h : m - 1 < k, ((L0004a2.FD k)^[j] S) ⟨m - 1, h⟩ = true := by
    intro j hj
    refine ⟨hm_sub_lt, ?_⟩
    cases j with
    | zero => exact hS_m
    | succ t =>
      rw [hm_fd_succ t]
      have hval := hvm_val t 1 (by omega) (by omega) (by omega)
      have hne : t + 1 ≠ p := by omega
      rw [hval, decide_eq_false hne]
      rfl
  have hfd_false : ∃ h : m - 1 < k, ((L0004a2.FD k)^[p] S) ⟨m - 1, h⟩ = false := by
    refine ⟨hm_sub_lt, ?_⟩
    have hp_eq : p = (p - 1) + 1 := by omega
    rw [hp_eq, hm_fd_succ (p - 1)]
    have hval := hvm_val (p - 1) 1 (by omega) (by omega) (by omega)
    rw [hval, decide_eq_true (by omega : p - 1 + 1 = p)]
    rfl
  exact ⟨hfd_true, hfd_false⟩

private theorem L0012_part3b_3m2 {r p q s m k : ℕ}
    (hr : 2 ≤ r) (hp2 : 2 ≤ p) (hp_even : p % 2 = 0)
    (hq1 : 1 ≤ q) (hq_odd : q % 2 = 1) (hs1 : 1 ≤ s)
    (hm : m = 2 ^ (2 * r) * q) (hk : k = 2 * m - 1)
    (hm_ge16 : 16 ≤ m) (hm_ge16q : 16 * q ≤ m)
    (hm_even : m % 2 = 0) (hm_div4 : 4 ∣ m)
    (hL_eq_2m1 : 2 * m + 1 = 3 * q + 2 ^ (2 * p - 1) * s)
    (S : Fin k → Bool) (hS_inI : L0006.InI k S) :
    ((L0004a2.FD k)^[p] S) ⟨3 * m / 2 - 1, by omega⟩ = false := by
  let w : ℕ → ℕ := fun j => 2 * m + 1 - 2 ^ (2 * p - 1 - j) * s
  have hw_odd : ∀ j : ℕ, 1 ≤ j → j ≤ p → w j % 2 = 1 := by
    intro j hj1 hjp
    have h2dvd : 2 ∣ 2 ^ (2 * p - 1 - j) := Nat.dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨t, ht⟩
    have hmul2 : 2 ^ (2 * p - 1 - j) * s = 2 * (t * s) := by rw [ht]; ring
    have hle_L : 2 * (t * s) ≤ 2 * m + 1 := by
      have : 2 ^ (2 * p - 1 - j) ≤ 2 ^ (2 * p - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h1 := Nat.mul_le_mul_right s this
      rw [hmul2] at h1
      omega
    dsimp only [w]
    rw [hmul2]
    omega
  have hw_bounds : ∀ j : ℕ, 1 ≤ j → j ≤ p - 1 →
      1 ≤ w j ∧ w j ≤ k ∧ w j ≠ m - 1 ∧ w j ≠ k := by
    intro j hj1 hjp
    have hpow_le : 2 ^ (2 * p - 1 - j) ≤ 2 ^ (2 * p - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hpow_ge4 : 4 ≤ 2 ^ (2 * p - 1 - j) :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hterm_le : 2 ^ (2 * p - 1 - j) * s ≤ 2 ^ (2 * p - 1) * s :=
      Nat.mul_le_mul_right s hpow_le
    have hterm_ge4 : 4 ≤ 2 ^ (2 * p - 1 - j) * s :=
      Nat.le_trans (by decide : 4 ≤ 4 * 1) (Nat.mul_le_mul hpow_ge4 hs1)
    have hterm_div4 : 4 ∣ 2 ^ (2 * p - 1 - j) * s := by
      have h4 : 2 ^ 2 ∣ 2 ^ (2 * p - 1 - j) := Nat.pow_dvd_pow 2 (by omega)
      exact dvd_mul_of_dvd_left (by simpa using h4) s
    have hD_lt : 2 ^ (2 * p - 1) * s ≤ 2 * m - 2 := by omega
    have hne_m : w j ≠ m - 1 := by
      intro hweq
      dsimp only [w] at hweq
      rcases hterm_div4 with ⟨a, ha⟩
      rcases hm_div4 with ⟨b, hb⟩
      omega
    dsimp only [w]
    omega
  have hw_le_p : 1 ≤ w p ∧ w p ≤ k := by
    have hpow_le : 2 ^ (2 * p - 1 - p) ≤ 2 ^ (2 * p - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hpow_ge2 : 2 ≤ 2 ^ (2 * p - 1 - p) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hterm_le : 2 ^ (2 * p - 1 - p) * s ≤ 2 ^ (2 * p - 1) * s :=
      Nat.mul_le_mul_right s hpow_le
    have hterm_ge2 : 2 ≤ 2 ^ (2 * p - 1 - p) * s :=
      Nat.le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul hpow_ge2 hs1)
    have hD_lt : 2 ^ (2 * p - 1) * s ≤ 2 * m - 2 := by omega
    dsimp only [w]
    omega
  have hw_step : ∀ j : ℕ, 1 ≤ j → j ≤ p - 1 →
      w (j + 1) = (2 * m + 1 + w j) / 2 := by
    intro j hj1 hjp
    have hpow_s : 2 ^ (2 * p - 1 - j) * s = 2 * (2 ^ (2 * p - 1 - (j + 1)) * s) := by
      have hpow : 2 ^ (2 * p - 1 - j) = 2 * 2 ^ (2 * p - 1 - (j + 1)) := by
        calc
          2 ^ (2 * p - 1 - j) = 2 ^ ((2 * p - 1 - (j + 1)) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (2 * p - 1 - (j + 1)) := by rw [Nat.pow_succ]; ring
      rw [hpow]; ring
    have hterm_le : 2 ^ (2 * p - 1 - j) * s ≤ 2 * m + 1 := by
      have hpow_le : 2 ^ (2 * p - 1 - j) ≤ 2 ^ (2 * p - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have := Nat.mul_le_mul_right s hpow_le
      omega
    dsimp only [w]
    rw [hpow_s] at hterm_le ⊢
    omega
  have hw_val : ∀ (t j : ℕ) (hj1 : 1 ≤ j) (hjp : j ≤ p), t + j = p →
      ((L0004a2.FD k)^[t] S) ⟨w j - 1, by
        by_cases h : j ≤ p - 1
        · have := hw_bounds j hj1 h; omega
        · have : j = p := by omega
          subst this; omega⟩ = decide (t % 2 = 0) := by
    intro t
    induction t with
    | zero =>
      intro j hj1 hjp hsum
      have hjeq : j = p := by omega
      subst hjeq
      have hval := inI_val_of_le_one hS_inI (e := 0) (v := w p) (hw_odd p (by omega) (by omega))
        (by omega) (by omega)
      simpa using hval
    | succ t ih =>
      intro j hj1 hjp hsum
      have hjp1 : j ≤ p - 1 := by omega
      have hbo := hw_bounds j hj1 hjp1
      have hbo_next : 1 ≤ w (j + 1) ∧ w (j + 1) ≤ k := by
        by_cases h : j + 1 ≤ p - 1
        · have := hw_bounds (j + 1) (by omega) h; omega
        · have : j + 1 = p := by omega
          subst this; exact hw_le_p
      have hstep := fd_iter_step hk hm_even (by omega) S t 0 (w j) (w (j + 1))
        (hw_odd j hj1 (by omega))
        (by simpa using hbo.1)
        (by simpa using hbo.2.1)
        hbo.2.2.1 hbo.2.2.2
        (hw_step j hj1 hjp1)
        hbo_next.1 hbo_next.2
      have hih := ih (j + 1) (by omega) (by omega) (by omega)
      simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add, decide_true, Bool.true_xor] at hstep
      rw [hstep, hih]
      by_cases ht : t % 2 = 0
      · have ht1 : (t + 1) % 2 ≠ 0 := by omega
        simp [ht, ht1]
      · have ht1 : (t + 1) % 2 = 0 := by omega
        simp [ht, ht1]
  have h3m2_eq : 3 * m / 2 = 2 ^ (2 * r - 1) * (3 * q) := by
    have hpow : 2 ^ (2 * r) = 2 * 2 ^ (2 * r - 1) := by
      calc
        2 ^ (2 * r) = 2 ^ ((2 * r - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (2 * r - 1) := by rw [Nat.pow_succ]; ring
    rw [hm, hpow]
    have : 3 * (2 * 2 ^ (2 * r - 1) * q) = 2 * (2 ^ (2 * r - 1) * (3 * q)) := by ring
    rw [this, Nat.mul_div_right _ (by decide)]
  have hw1_step : w 1 = (2 * m + 1 + 3 * q) / 2 := by
    dsimp only [w]
    have hpow_s : 2 ^ (2 * p - 1) * s = 2 * (2 ^ (2 * p - 1 - 1) * s) := by
      have hpow : 2 ^ (2 * p - 1) = 2 * 2 ^ (2 * p - 1 - 1) := by
        calc
          2 ^ (2 * p - 1) = 2 ^ ((2 * p - 1 - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (2 * p - 1 - 1) := by rw [Nat.pow_succ]; ring
      rw [hpow]; ring
    have hL := hL_eq_2m1
    rw [hpow_s] at hL
    omega
  have hT_step := fd_iter_step hk hm_even (by omega) S (p - 1) (2 * r - 1) (3 * q) (w 1)
    (by omega)
    (by rw [← h3m2_eq]; omega)
    (by rw [← h3m2_eq]; omega)
    (by omega) (by omega)
    hw1_step
    (hw_bounds 1 (by omega) (by omega)).1
    (hw_bounds 1 (by omega) (by omega)).2.1
  have hdec : decide ((2 * r - 1 + 1) % 2 = 1) = false := by
    rw [decide_eq_false_iff_not]; omega
  have hfin : (⟨2 ^ (2 * r - 1) * (3 * q) - 1, by rw [← h3m2_eq]; omega⟩ : Fin k) =
      ⟨3 * m / 2 - 1, by omega⟩ := Fin.ext (by dsimp only; rw [← h3m2_eq])
  have hp_eq : p = (p - 1) + 1 := by omega
  rw [hp_eq, ← hfin, hT_step, hdec, Bool.false_xor]
  rw [hw_val (p - 1) 1 (by omega) (by omega) (by omega)]
  rw [decide_eq_false_iff_not]
  omega

private theorem L0012_part3b_5m4_p2 {r q s m k u1 : ℕ}
    (hr : 2 ≤ r) (hq1 : 1 ≤ q) (hs1 : 1 ≤ s)
    (hs16 : s % 16 = 1 ∨ s % 16 = 3)
    (hm : m = 2 ^ (2 * r) * q) (hk : k = 2 * m - 1)
    (hm_ge16 : 16 ≤ m) (hm_ge16q : 16 * q ≤ m) (hm_even : m % 2 = 0)
    (hL8 : 2 * m + 1 = 3 * q + 8 * s)
    (hu1_eq2 : u1 = 4 * (q + s)) (hu1_pos : 1 ≤ u1) (hu1_le : u1 ≤ k)
    (S : Fin k → Bool) (hS_inI : L0006.InI k S) :
    ((L0004a2.FD k)^[1] S) ⟨u1 - 1, by omega⟩ = false := by
  have hpow32 : 32 ∣ 2 ^ (2 * r + 1) := by
    have : 2 ^ 5 ∣ 2 ^ (2 * r + 1) := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  have h2m_mod32 : (2 * m) % 32 = 0 := by
    rcases hpow32 with ⟨t, ht⟩
    have h2m_eq : 2 * m = 32 * (t * q) := by
      have h1 : 2 * m = 2 ^ (2 * r + 1) * q := by rw [hm, Nat.pow_succ]; ring
      rw [h1, ht]; ring
    omega
  have hq_mod16 : q % 16 = 3 := by
    rcases hs16 with hs1' | hs3' <;> omega
  have hD_le : 8 * s ≤ 2 * m - 2 := by omega
  rcases hs16 with hs1' | hs3'
  · let v1 : ℕ := (q + s) / 4
    have hv1_odd : v1 % 2 = 1 := by dsimp only [v1]; omega
    have hu1_pow : u1 = 2 ^ 4 * v1 := by rw [hu1_eq2]; dsimp only [v1]; omega
    let u2 : ℕ := (2 * m + 1 + v1) / 2
    have hu2_mul : 8 * u2 = 13 * q + 33 * s := by dsimp only [u2, v1]; omega
    have hu2_odd : u2 % 2 = 1 := by omega
    have hstep1 := fd_iter_step hk hm_even (by omega) S 0 4 v1 u2
      hv1_odd
      (by rw [← hu1_pow]; exact hu1_pos)
      (by rw [← hu1_pow]; exact hu1_le)
      (by dsimp only [v1]; omega)
      (by dsimp only [v1]; omega)
      rfl
      (by dsimp only [u2, v1]; omega)
      (by dsimp only [u2, v1]; omega)
    have hfin1 : (⟨2 ^ 4 * v1 - 1, by rw [← hu1_pow]; omega⟩ : Fin k) = ⟨u1 - 1, by omega⟩ :=
      Fin.ext (by dsimp only; rw [← hu1_pow])
    have hS_u2 := inI_val_of_le_one hS_inI (e := 0) (v := u2) hu2_odd (by omega)
      (by dsimp only [u2, v1]; omega)
    have hS_u2' : S ⟨u2 - 1, by dsimp only [u2, v1]; omega⟩ = true := by simpa using hS_u2
    rw [← hfin1, hstep1]
    change xor (decide ((4 + 1) % 2 = 1)) (S ⟨u2 - 1, by dsimp only [u2, v1]; omega⟩) = false
    rw [hS_u2']
    decide
  · let v1 : ℕ := (q + s) / 2
    have hv1_odd : v1 % 2 = 1 := by dsimp only [v1]; omega
    have hu1_pow : u1 = 2 ^ 3 * v1 := by rw [hu1_eq2]; dsimp only [v1]; omega
    let u2 : ℕ := (2 * m + 1 + v1) / 2
    have hu2_mul : 4 * u2 = 7 * q + 17 * s := by dsimp only [u2, v1]; omega
    have hu2_mod4 : u2 % 4 = 2 := by omega
    have hstep1 := fd_iter_step hk hm_even (by omega) S 0 3 v1 u2
      hv1_odd
      (by rw [← hu1_pow]; exact hu1_pos)
      (by rw [← hu1_pow]; exact hu1_le)
      (by dsimp only [v1]; omega)
      (by dsimp only [v1]; omega)
      rfl
      (by dsimp only [u2, v1]; omega)
      (by dsimp only [u2, v1]; omega)
    have hfin1 : (⟨2 ^ 3 * v1 - 1, by rw [← hu1_pow]; omega⟩ : Fin k) = ⟨u1 - 1, by omega⟩ :=
      Fin.ext (by dsimp only; rw [← hu1_pow])
    have hS_u2 : S ⟨u2 - 1, by dsimp only [u2, v1]; omega⟩ = false :=
      hS_inI.2 ⟨u2 - 1, by dsimp only [u2, v1]; omega⟩ (by
        change (u2 - 1 + 1) % 4 = 2
        have : u2 - 1 + 1 = u2 := by dsimp only [u2, v1]; omega
        rw [this]; exact hu2_mod4)
    rw [← hfin1, hstep1]
    change xor (decide ((3 + 1) % 2 = 1)) (S ⟨u2 - 1, by dsimp only [u2, v1]; omega⟩) = false
    rw [hS_u2]
    decide

private theorem L0012_part3b_5m4_p4 {r p q s m k u1 : ℕ}
    (hr : 2 ≤ r) (hp4 : 4 ≤ p) (hp_even : p % 2 = 0)
    (hq1 : 1 ≤ q) (hs1 : 1 ≤ s) (hs16 : s % 16 = 1 ∨ s % 16 = 3)
    (hm : m = 2 ^ (2 * r) * q) (hk : k = 2 * m - 1)
    (hm_ge16 : 16 ≤ m) (hm_ge16q : 16 * q ≤ m) (hm_even : m % 2 = 0)
    (hL_eq_2m1 : 2 * m + 1 = 3 * q + 2 ^ (2 * p - 1) * s)
    (hu1_def : u1 = 4 * (q + 2 ^ (2 * p - 4) * s))
    (hu1_pos : 1 ≤ u1) (hu1_le : u1 ≤ k)
    (S : Fin k → Bool) (hS_inI : L0006.InI k S) :
    ((L0004a2.FD k)^[p - 1] S) ⟨u1 - 1, by omega⟩ = false := by
  have hpow16_D : 16 ∣ 2 ^ (2 * p - 1) := by
    have : 2 ^ 4 ∣ 2 ^ (2 * p - 1) := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  have hpow16_2m : 16 ∣ 2 * m := by
    rw [show 2 * m = 2 ^ (2 * r + 1) * q by rw [hm, Nat.pow_succ]; ring]
    have : 2 ^ 4 ∣ 2 ^ (2 * r + 1) := Nat.pow_dvd_pow 2 (by omega)
    exact dvd_mul_of_dvd_left (by simpa using this) q
  have hL_mod16 : (2 * m + 1) % 16 = 1 := by
    rcases hpow16_2m with ⟨t, ht⟩; omega
  have hq_mod16 : q % 16 = 11 := by
    rcases hpow16_D with ⟨a, ha⟩
    have hL := hL_eq_2m1
    have hmul16 : 2 ^ (2 * p - 1) * s = 16 * (a * s) := by rw [ha]; ring
    rw [hmul16] at hL
    omega
  let vv : ℕ → ℕ := fun j => (2 * m + 1 - 5 * 2 ^ (2 * p - 2 - 2 * j) * s) / 3
  let A : ℕ := (2 * m + 1 - 5 * s) / 3
  have hvv_rel : ∀ j : ℕ, 1 ≤ j → j ≤ p - 2 →
      3 * vv j + 5 * 2 ^ (2 * p - 2 - 2 * j) * s = 2 * m + 1 := by
    intro j hj1 hjp
    have hdvd3 : 3 ∣ 2 * m + 1 - 5 * 2 ^ (2 * p - 2 - 2 * j) * s := by
      have hpow : 2 ^ (2 * p - 1) = 2 ^ (2 * p - 2 - 2 * j) * 2 ^ (2 * j + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hge5 : 5 ≤ 2 ^ (2 * j + 1) :=
        Nat.le_trans (by decide : 5 ≤ 2 ^ 3)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have h3dvd : 3 ∣ 2 ^ (2 * j + 1) - 5 := by
        have h8 : 2 ^ (2 * j + 1) = 2 * 4 ^ j := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul, Nat.pow_succ]; ring
        rcases three_dvd_pow4_sub_one j with ⟨c, hc⟩
        have h4pos : 1 ≤ 4 ^ j := Nat.pos_pow_of_pos j (by decide)
        refine ⟨2 * c - 1, ?_⟩
        omega
      rcases h3dvd with ⟨c, hc⟩
      refine ⟨q + 2 ^ (2 * p - 2 - 2 * j) * s * c, ?_⟩
      have hL := hL_eq_2m1
      rw [hpow] at hL
      have hsub : 2 ^ (2 * j + 1) = 3 * c + 5 := by omega
      rw [hsub] at hL
      have hsum : 3 * (q + 2 ^ (2 * p - 2 - 2 * j) * s * c) +
          5 * 2 ^ (2 * p - 2 - 2 * j) * s = 2 * m + 1 := by
        rw [hL]; ring
      omega
    have hmul := Nat.mul_div_cancel' hdvd3
    have hterm_le : 5 * 2 ^ (2 * p - 2 - 2 * j) * s ≤ 2 * m + 1 := by
      have hpow : 2 ^ (2 * p - 1) = 2 ^ (2 * p - 2 - 2 * j) * 2 ^ (2 * j + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hge5 : 5 ≤ 2 ^ (2 * j + 1) :=
        Nat.le_trans (by decide : 5 ≤ 2 ^ 3)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have h1 := Nat.mul_le_mul_left (2 ^ (2 * p - 2 - 2 * j)) hge5
      have h2 := Nat.mul_le_mul_right s h1
      have hL := hL_eq_2m1
      rw [hpow] at hL
      have hcomm : 5 * 2 ^ (2 * p - 2 - 2 * j) * s = 2 ^ (2 * p - 2 - 2 * j) * 5 * s := by ring
      omega
    dsimp only [vv]
    omega
  have hvv_odd : ∀ j : ℕ, 1 ≤ j → j ≤ p - 2 → vv j % 2 = 1 := by
    intro j hj1 hjp
    have hrel := hvv_rel j hj1 hjp
    have h2dvd : 2 ∣ 2 ^ (2 * p - 2 - 2 * j) := Nat.dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨t, ht⟩
    have hmul2 : 5 * 2 ^ (2 * p - 2 - 2 * j) * s = 2 * (5 * t * s) := by rw [ht]; ring
    rw [hmul2] at hrel
    omega
  have hvv_bounds : ∀ j : ℕ, 1 ≤ j → j ≤ p - 2 →
      1 ≤ vv j ∧ vv j < m - 1 ∧ 2 * vv j ≤ k := by
    intro j hj1 hjp
    have hrel := hvv_rel j hj1 hjp
    have hodd := hvv_odd j hj1 hjp
    omega
  have hvv1_eq : 4 * vv 1 = u1 := by
    have hrel := hvv_rel 1 (by omega) (by omega)
    have hpow : 2 ^ (2 * p - 1) * s = 8 * (2 ^ (2 * p - 4) * s) := by
      have hp' : 2 ^ (2 * p - 1) = 8 * 2 ^ (2 * p - 4) := by
        calc
          2 ^ (2 * p - 1) = 2 ^ ((2 * p - 4) + 3) := by congr 1; omega
          _ = 8 * 2 ^ (2 * p - 4) := by rw [Nat.pow_add]; ring
      rw [hp']; ring
    have hsub : 2 * p - 2 - 2 * 1 = 2 * p - 4 := by omega
    rw [hsub] at hrel
    have h5 : 5 * 2 ^ (2 * p - 4) * s = 5 * (2 ^ (2 * p - 4) * s) := by ring
    rw [h5] at hrel
    have hL := hL_eq_2m1
    rw [hpow] at hL
    omega
  have hvv_step : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ p - 2 →
      2 * vv (j + 1) = (2 * m + 1 + vv j) / 2 := by
    intro j hj1 hjp
    have h1 := hvv_rel j hj1 (by omega)
    have h2 := hvv_rel (j + 1) (by omega) hjp
    have hpow_s : 5 * 2 ^ (2 * p - 2 - 2 * j) * s =
        4 * (5 * 2 ^ (2 * p - 2 - 2 * (j + 1)) * s) := by
      have hp' : 2 ^ (2 * p - 2 - 2 * j) = 4 * 2 ^ (2 * p - 2 - 2 * (j + 1)) := by
        calc
          2 ^ (2 * p - 2 - 2 * j) = 2 ^ ((2 * p - 2 - 2 * (j + 1)) + 2) := by congr 1; omega
          _ = 4 * 2 ^ (2 * p - 2 - 2 * (j + 1)) := by rw [Nat.pow_add]; ring
      rw [hp']; ring
    rw [hpow_s] at h1
    omega
  have hA_rel : 3 * A + 5 * s = 2 * m + 1 := by
    have hdvd3 : 3 ∣ 2 * m + 1 - 5 * s := by
      have hge5 : 5 ≤ 2 ^ (2 * p - 1) :=
        Nat.le_trans (by decide : 5 ≤ 2 ^ 7)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have h3dvd : 3 ∣ 2 ^ (2 * p - 1) - 5 := by
        have h8 : 2 ^ (2 * p - 1) = 2 * 4 ^ (p - 1) := by
          calc
            2 ^ (2 * p - 1) = 2 ^ (2 * (p - 1) + 1) := by congr 1; omega
            _ = 2 * 2 ^ (2 * (p - 1)) := by rw [Nat.pow_succ]; ring
            _ = 2 * (2 ^ 2) ^ (p - 1) := by rw [Nat.pow_mul]
            _ = 2 * 4 ^ (p - 1) := by rw [show (4 : ℕ) = 2 ^ 2 by decide]
        rcases three_dvd_pow4_sub_one (p - 1) with ⟨c, hc⟩
        have h4pos : 1 ≤ 4 ^ (p - 1) := Nat.pos_pow_of_pos (p - 1) (by decide)
        refine ⟨2 * c - 1, ?_⟩
        omega
      rcases h3dvd with ⟨c, hc⟩
      refine ⟨q + s * c, ?_⟩
      have hL := hL_eq_2m1
      have hsub : 2 ^ (2 * p - 1) = 3 * c + 5 := by omega
      rw [hsub] at hL
      have hsum : 3 * (q + s * c) + 5 * s = 2 * m + 1 := by rw [hL]; ring
      omega
    have hmul := Nat.mul_div_cancel' hdvd3
    have hterm_le : 5 * s ≤ 2 * m + 1 := by
      have hge5 : 5 ≤ 2 ^ (2 * p - 1) :=
        Nat.le_trans (by decide : 5 ≤ 2 ^ 7)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have := Nat.mul_le_mul_right s hge5
      omega
    dsimp only [A]
    omega
  have hA_step : 2 * A = (2 * m + 1 + vv (p - 2)) / 2 := by
    have h1 := hvv_rel (p - 2) (by omega) (by omega)
    have hpow : 5 * 2 ^ (2 * p - 2 - 2 * (p - 2)) * s = 20 * s := by
      have hp' : 2 ^ (2 * p - 2 - 2 * (p - 2)) = 4 := by
        calc
          2 ^ (2 * p - 2 - 2 * (p - 2)) = 2 ^ 2 := by congr 1; omega
          _ = 4 := by decide
      rw [hp']; ring
    rw [hpow] at h1
    omega
  have hA_bounds : 1 ≤ A ∧ A < m - 1 ∧ 2 * A ≤ k := by omega
  have hshift_vv : ∀ (t j : ℕ) (_ : 2 ≤ j) (hjp : j ≤ p - 2),
      ((L0004a2.FD k)^[t + 1] S) ⟨2 * vv j - 1, by
        have := hvv_bounds j (by omega) hjp; omega⟩ =
      if hlt : j < p - 2 then
        ((L0004a2.FD k)^[t] S) ⟨2 * vv (j + 1) - 1, by
          have := hvv_bounds (j + 1) (by omega) (by omega); omega⟩
      else
        ((L0004a2.FD k)^[t] S) ⟨2 * A - 1, by omega⟩ := by
    intro t j hj2 hjp
    have hbo := hvv_bounds j (by omega) hjp
    by_cases hlt : j < p - 2
    · rw [dif_pos hlt]
      have hbo2 := hvv_bounds (j + 1) (by omega) (by omega)
      have hstep := fd_iter_step hk hm_even (by omega) S t 1 (vv j) (2 * vv (j + 1))
        (hvv_odd j (by omega) hjp)
        (by omega) (by omega) (by omega) (by omega)
        (hvv_step j (by omega) (by omega))
        (by omega) (by omega)
      simpa using hstep
    · rw [dif_neg hlt]
      have hjeq : j = p - 2 := by omega
      subst hjeq
      have hstep := fd_iter_step hk hm_even (by omega) S t 1 (vv (p - 2)) (2 * A)
        (hvv_odd (p - 2) (by omega) hjp)
        (by omega) (by omega) (by omega) (by omega)
        hA_step (by omega) (by omega)
      simpa using hstep
  have hchain : ∀ (d j : ℕ) (_ : 2 ≤ j) (hjp : j ≤ p - 2), j + d = p - 2 →
      ((L0004a2.FD k)^[d + 2] S) ⟨2 * vv j - 1, by
        have := hvv_bounds j (by omega) hjp; omega⟩ =
      ((L0004a2.FD k)^[1] S) ⟨2 * A - 1, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro j hj2 hjp hsum
      have hjeq : j = p - 2 := by omega
      subst hjeq
      have hsh := hshift_vv 1 (p - 2) (by omega) (by omega)
      simpa using hsh
    | succ d ih =>
      intro j hj2 hjp hsum
      have hlt : j < p - 2 := by omega
      have hsh := hshift_vv (d + 2) j hj2 hjp
      rw [dif_pos hlt] at hsh
      rw [show d + 1 + 2 = (d + 2) + 1 by omega, hsh]
      exact ih (j + 1) (by omega) (by omega) (by omega)
  have hstep_u1 :
      ((L0004a2.FD k)^[p - 1] S) ⟨u1 - 1, by omega⟩ =
      !(((L0004a2.FD k)^[p - 2] S) ⟨2 * vv 2 - 1, by
        have := hvv_bounds 2 (by omega) (by omega); omega⟩) := by
    have hbo1 := hvv_bounds 1 (by omega) (by omega)
    have hbo2 := hvv_bounds 2 (by omega) (by omega)
    have hp_m1 : p - 1 = (p - 2) + 1 := by omega
    have hu1_pow : 2 ^ 2 * vv 1 = u1 := by simpa using hvv1_eq
    have hstep := fd_iter_step hk hm_even (by omega) S (p - 2) 2 (vv 1) (2 * vv 2)
      (hvv_odd 1 (by omega) (by omega))
      (by rw [hu1_pow]; exact hu1_pos)
      (by rw [hu1_pow]; exact hu1_le)
      (by omega) (by omega)
      (hvv_step 1 (by omega) (by omega))
      (by omega) (by omega)
    have hfin : (⟨2 ^ 2 * vv 1 - 1, by rw [hu1_pow]; omega⟩ : Fin k) = ⟨u1 - 1, by omega⟩ :=
      Fin.ext (by dsimp only; rw [hu1_pow])
    rw [hp_m1, ← hfin, hstep]
    simp
  rw [hstep_u1]
  have hred := hchain (p - 4) 2 (by omega) (by omega) (by omega)
  rw [show p - 2 = p - 4 + 2 by omega, hred]
  suffices hgoalA : ((L0004a2.FD k)^[1] S) ⟨2 * A - 1, by omega⟩ = true by
    rw [hgoalA]; rfl
  rcases hs16 with hs1' | hs3'
  · let vA : ℕ := A / 4
    have hA4 : 2 * A = 2 ^ 3 * vA := by dsimp only [vA]; omega
    have hvA_odd : vA % 2 = 1 := by dsimp only [vA]; omega
    let uA : ℕ := (2 * m + 1 + vA) / 2
    have huA_mul : 24 * uA = 13 * (2 * m + 1) - 5 * s := by dsimp only [uA, vA]; omega
    have huA_odd : uA % 2 = 1 := by omega
    have hstepA := fd_iter_step hk hm_even (by omega) S 0 3 vA uA
      hvA_odd
      (by rw [← hA4]; omega)
      (by rw [← hA4]; omega)
      (by dsimp only [vA]; omega)
      (by dsimp only [vA]; omega)
      rfl
      (by dsimp only [uA, vA]; omega)
      (by dsimp only [uA, vA]; omega)
    have hfinA : (⟨2 ^ 3 * vA - 1, by rw [← hA4]; omega⟩ : Fin k) = ⟨2 * A - 1, by omega⟩ :=
      Fin.ext (by dsimp only; rw [← hA4])
    have hS_uA := inI_val_of_le_one hS_inI (e := 0) (v := uA) huA_odd (by omega)
      (by dsimp only [uA, vA]; omega)
    have hS_uA' : S ⟨uA - 1, by dsimp only [uA, vA]; omega⟩ = true := by simpa using hS_uA
    rw [← hfinA, hstepA]
    change xor (decide ((3 + 1) % 2 = 1)) (S ⟨uA - 1, by dsimp only [uA, vA]; omega⟩) = true
    rw [hS_uA']
    decide
  · let vA : ℕ := A / 2
    have hA2 : 2 * A = 2 ^ 2 * vA := by dsimp only [vA]; omega
    have hvA_odd : vA % 2 = 1 := by dsimp only [vA]; omega
    let uA : ℕ := (2 * m + 1 + vA) / 2
    have huA_mul : 12 * uA = 7 * (2 * m + 1) - 5 * s := by dsimp only [uA, vA]; omega
    have huA_mod4 : uA % 4 = 2 := by omega
    have hstepA := fd_iter_step hk hm_even (by omega) S 0 2 vA uA
      hvA_odd
      (by rw [← hA2]; omega)
      (by rw [← hA2]; omega)
      (by dsimp only [vA]; omega)
      (by dsimp only [vA]; omega)
      rfl
      (by dsimp only [uA, vA]; omega)
      (by dsimp only [uA, vA]; omega)
    have hfinA : (⟨2 ^ 2 * vA - 1, by rw [← hA2]; omega⟩ : Fin k) = ⟨2 * A - 1, by omega⟩ :=
      Fin.ext (by dsimp only; rw [← hA2])
    have hS_uA : S ⟨uA - 1, by dsimp only [uA, vA]; omega⟩ = false :=
      hS_inI.2 ⟨uA - 1, by dsimp only [uA, vA]; omega⟩ (by
        change (uA - 1 + 1) % 4 = 2
        have : uA - 1 + 1 = uA := by dsimp only [uA, vA]; omega
        rw [this]; exact huA_mod4)
    rw [← hfinA, hstepA]
    change xor (decide ((2 + 1) % 2 = 1)) (S ⟨uA - 1, by dsimp only [uA, vA]; omega⟩) = true
    rw [hS_uA]
    decide

private theorem L0012_part3b_5m4 {r p q s m k : ℕ}
    (hr : 2 ≤ r) (hp2 : 2 ≤ p) (hp_even : p % 2 = 0)
    (hq1 : 1 ≤ q) (hq_odd : q % 2 = 1) (hs1 : 1 ≤ s)
    (hs16 : s % 16 = 1 ∨ s % 16 = 3)
    (hm : m = 2 ^ (2 * r) * q) (hk : k = 2 * m - 1)
    (hm_ge16 : 16 ≤ m) (hm_ge16q : 16 * q ≤ m) (hm_even : m % 2 = 0)
    (hL_eq_2m1 : 2 * m + 1 = 3 * q + 2 ^ (2 * p - 1) * s)
    (S : Fin k → Bool) (hS_inI : L0006.InI k S) :
    ((L0004a2.FD k)^[p] S) ⟨5 * m / 4 - 1, by omega⟩ = true := by
  have h5m4_eq : 5 * m / 4 = 2 ^ (2 * r - 2) * (5 * q) := by
    have hpow : 2 ^ (2 * r) = 4 * 2 ^ (2 * r - 2) := by
      calc
        2 ^ (2 * r) = 2 ^ ((2 * r - 2) + 2) := by congr 1; omega
        _ = 4 * 2 ^ (2 * r - 2) := by rw [Nat.pow_add]; ring
    rw [hm, hpow]
    have : 5 * (4 * 2 ^ (2 * r - 2) * q) = 4 * (2 ^ (2 * r - 2) * (5 * q)) := by ring
    rw [this, Nat.mul_div_right _ (by decide)]
  let u1 : ℕ := 4 * (q + 2 ^ (2 * p - 4) * s)
  have hu1_step : u1 = (2 * m + 1 + 5 * q) / 2 := by
    dsimp only [u1]
    have hpow : 2 ^ (2 * p - 1) * s = 8 * (2 ^ (2 * p - 4) * s) := by
      have hp' : 2 ^ (2 * p - 1) = 8 * 2 ^ (2 * p - 4) := by
        calc
          2 ^ (2 * p - 1) = 2 ^ ((2 * p - 4) + 3) := by congr 1; omega
          _ = 8 * 2 ^ (2 * p - 4) := by rw [Nat.pow_add]; ring
      rw [hp']; ring
    have hL := hL_eq_2m1
    rw [hpow] at hL
    omega
  have hu1_pos : 1 ≤ u1 := by dsimp only [u1]; omega
  have hu1_le : u1 ≤ k := by omega
  have hT_step0 := fd_iter_step hk hm_even (by omega) S (p - 1) (2 * r - 2) (5 * q) u1
    (by omega)
    (by rw [← h5m4_eq]; omega)
    (by rw [← h5m4_eq]; omega)
    (by omega) (by omega)
    hu1_step hu1_pos hu1_le
  have hdec0 : decide ((2 * r - 2 + 1) % 2 = 1) = true := by
    rw [decide_eq_true_eq]; omega
  have hfin0 : (⟨2 ^ (2 * r - 2) * (5 * q) - 1, by rw [← h5m4_eq]; omega⟩ : Fin k) =
      ⟨5 * m / 4 - 1, by omega⟩ := Fin.ext (by dsimp only; rw [← h5m4_eq])
  have hp_eq : p = (p - 1) + 1 := by omega
  rw [hp_eq, ← hfin0, hT_step0, hdec0, Bool.true_xor]
  suffices hgoal : ((L0004a2.FD k)^[p - 1] S) ⟨u1 - 1, by omega⟩ = false by
    rw [hgoal]; rfl
  by_cases hp2eq : p = 2
  · subst hp2eq
    have hL8 : 2 * m + 1 = 3 * q + 8 * s := by simpa using hL_eq_2m1
    have hu1_eq2 : u1 = 4 * (q + s) := by simp [u1]
    exact L0012_part3b_5m4_p2 hr hq1 hs1 hs16 hm hk hm_ge16 hm_ge16q hm_even
      hL8 hu1_eq2 hu1_pos hu1_le S hS_inI
  · exact L0012_part3b_5m4_p4 hr (by omega) hp_even hq1 hs1 hs16 hm hk hm_ge16 hm_ge16q hm_even
      hL_eq_2m1 rfl hu1_pos hu1_le S hS_inI

private theorem L0012_part3 {r p q s m k : ℕ}
    (hr : 2 ≤ r) (hp2 : 2 ≤ p) (hp_even : p % 2 = 0)
    (hq1 : 1 ≤ q) (hq_odd : q % 2 = 1) (hs_odd : s % 2 = 1)
    (hs16 : s % 16 = 1 ∨ s % 16 = 3)
    (hm : m = 2 ^ (2 * r) * q) (hk : k = 2 * m - 1)
    (hm_ge16 : 16 ≤ m) (hm_ge16q : 16 * q ≤ m)
    (hm_even : m % 2 = 0) (hm_div4 : 4 ∣ m)
    (hL_eq_2m1 : 2 * m + 1 = 3 * q + 2 ^ (2 * p - 1) * s) :
    ∀ S : Fin k → Bool,
      L0012.InOmega1Plus k m S →
        (∀ j : ℕ, j ≤ p - 1 →
          ∃ h : m - 1 < k, ((L0004a2.FD k)^[j] S) ⟨m - 1, h⟩ = true) ∧
        (∃ h : m - 1 < k, ((L0004a2.FD k)^[p] S) ⟨m - 1, h⟩ = false) ∧
        L0012.InOmega1Plus k m (L0004a2.FE k ((L0004a2.FD k)^[p] S)) := by
  intro S hS
  rcases hS with ⟨hS_inI, ⟨hm_sub_lt, hS_m⟩⟩
  have hs1 : 1 ≤ s := by omega
  obtain ⟨hfd_true, hfd_false⟩ :=
    L0012_part3a hp2 hq_odd hs_odd hm hk hm_ge16 hm_even hL_eq_2m1 S hS_inI hm_sub_lt hS_m
  let T : Fin k → Bool := (L0004a2.FD k)^[p] S
  have h3m2_lt : 3 * m / 2 - 1 < k := by omega
  have h5m4_lt : 5 * m / 4 - 1 < k := by omega
  have hT_3m2 : T ⟨3 * m / 2 - 1, h3m2_lt⟩ = false :=
    L0012_part3b_3m2 hr hp2 hp_even hq1 hq_odd hs1 hm hk hm_ge16 hm_ge16q hm_even hm_div4
      hL_eq_2m1 S hS_inI
  have hT_5m4 : T ⟨5 * m / 4 - 1, h5m4_lt⟩ = true :=
    L0012_part3b_5m4 hr hp2 hp_even hq1 hq_odd hs1 hs16 hm hk hm_ge16 hm_ge16q hm_even
      hL_eq_2m1 S hS_inI
  have hFE_m : L0004a2.FE k T ⟨m - 1, hm_sub_lt⟩ = true := by
    rcases hm_div4 with ⟨t, ht⟩
    have hm_div2 : m / 2 = 2 * t := by omega
    have hm_div4_eq : m / 2 / 2 = t := by rw [hm_div2]; omega
    change L0004a2.FEVal k T (m - 1 + 1) = true
    have hsub : m - 1 + 1 = m := by omega
    rw [hsub]
    have hm_ne : m ≠ 0 := by omega
    have hm_not_odd : ¬ m % 2 = 1 := by omega
    have hlt1 : (k + 1) / 2 + m / 2 - 1 < k := by omega
    rw [feVal_even (n := m) hm_ne hm_not_odd hlt1]
    have hm2_ne : m / 2 ≠ 0 := by omega
    have hm2_not_odd : ¬ (m / 2) % 2 = 1 := by rw [hm_div2]; omega
    have hlt2 : (k + 1) / 2 + m / 2 / 2 - 1 < k := by omega
    rw [feVal_even (n := m / 2) hm2_ne hm2_not_odd hlt2]
    have hfin1 : (⟨(k + 1) / 2 + m / 2 - 1, hlt1⟩ : Fin k) = ⟨3 * m / 2 - 1, h3m2_lt⟩ :=
      Fin.ext (by dsimp only; omega)
    have hfin2 : (⟨(k + 1) / 2 + m / 2 / 2 - 1, hlt2⟩ : Fin k) = ⟨5 * m / 4 - 1, h5m4_lt⟩ :=
      Fin.ext (by dsimp only; rw [hm_div4_eq]; omega)
    rw [hfin1, hfin2, hT_3m2, hT_5m4]
    simp
  exact ⟨hfd_true, hfd_false, ⟨inOmega1_FE k T, ⟨hm_sub_lt, hFE_m⟩⟩⟩

private theorem L0012_part4 {p m k T0Val : ℕ}
    (hp2 : 2 ≤ p) (hk : k = 2 * m - 1) (hm_ge16 : 16 ≤ m)
    (hT0Val : T0Val = (p + 1) * (k + 1) + p)
    (hpart2 : L0012.InOmega1Plus k m (L0006.S0 k))
    (hpart3 : ∀ S : Fin k → Bool,
      L0012.InOmega1Plus k m S →
        (∀ j : ℕ, j ≤ p - 1 →
          ∃ h : m - 1 < k, ((L0004a2.FD k)^[j] S) ⟨m - 1, h⟩ = true) ∧
        (∃ h : m - 1 < k, ((L0004a2.FD k)^[p] S) ⟨m - 1, h⟩ = false) ∧
        L0012.InOmega1Plus k m (L0004a2.FE k ((L0004a2.FD k)^[p] S))) :
    (∀ n : ℕ → ℕ,
      StrictMono n →
      n 0 = 0 →
      (∀ x : ℕ, W k x = true ↔ ∃ i : ℕ, n i = x) →
      ∀ i : ℕ,
        (i % (p + 1) ≤ p - 1 → n (i + 1) - n i = k + 2) ∧
        (i % (p + 1) = p → n (i + 1) - n i = k + 1)) ∧
    IsPeriodFrom (W k) 0 T0Val ∧
    P0 k = 0 ∧
    T0 k = T0Val ∧
    L0006.N k = p + 1 := by
  have hk_ge3 : 3 ≤ k := by omega
  have hk_odd : k % 2 = 1 := by omega
  have hm_sub_lt : m - 1 < k := by omega
  have hgap : ∀ a b : ℕ, 0 ≤ a → a < b → W k a = true → W k b = true →
      (∀ t : ℕ, a < t → t < b → W k t = false) → (b - a = k + 1 ∨ b - a = k + 2) :=
    L0006.2.1 k hk_ge3 hk_odd
  obtain ⟨n0, hn0_strict, hn0_mem, htrans, _, _⟩ := L0004a2 k hk_ge3 hk_odd 0 hgap
  let Sseq : ℕ → (Fin k → Bool) :=
    fun i idx => decide (L k (n0 i + (idx.val + 1)) = Label.single (idx.val + 1))
  have hW0 : W k 0 = true := by simp [W, L]
  have hn0_zero : n0 0 = 0 := by
    obtain ⟨i, hi⟩ := (hn0_mem 0).mp hW0
    have hle := hn0_strict.monotone (Nat.zero_le i)
    omega
  have hSseq_zero : Sseq 0 = L0006.S0 k := by
    funext idx
    change decide (L k (n0 0 + (idx.val + 1)) = Label.single (idx.val + 1)) =
      decide (L k (idx.val + 1) = Label.single (idx.val + 1))
    rw [hn0_zero, Nat.zero_add]
  have hblock : ∀ b : ℕ,
      L0012.InOmega1Plus k m (Sseq (b * (p + 1))) ∧
      (∀ j : ℕ, j ≤ p → Sseq (b * (p + 1) + j) = (L0004a2.FD k)^[j] (Sseq (b * (p + 1)))) ∧
      (∀ j : ℕ, j ≤ p - 1 → n0 (b * (p + 1) + j + 1) - n0 (b * (p + 1) + j) = k + 2) ∧
      n0 (b * (p + 1) + p + 1) - n0 (b * (p + 1) + p) = k + 1 := by
    intro b
    induction b with
    | zero =>
      have h0 : L0012.InOmega1Plus k m (Sseq 0) := by rw [hSseq_zero]; exact hpart2
      have hp3 := hpart3 (Sseq 0) h0
      have hiter : ∀ j : ℕ, j ≤ p → Sseq j = (L0004a2.FD k)^[j] (Sseq 0) := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hjp
          have hS_j := ih (by omega)
          obtain ⟨_, htrue_j⟩ := hp3.1 j (by omega)
          have hcond : Sseq j ⟨(k + 1) / 2 - 1, by omega⟩ = true := by
            rw [hS_j]
            have hfin : (⟨(k + 1) / 2 - 1, by omega⟩ : Fin k) = ⟨m - 1, hm_sub_lt⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin]; exact htrue_j
          have hstep : Sseq (j + 1) = L0004a2.FD k (Sseq j) :=
            ((htrans j (Nat.zero_le _)).1 hcond).2
          rw [hstep, hS_j]
          exact (Function.iterate_succ_apply' (L0004a2.FD k) j (Sseq 0)).symm
      have hgap_d : ∀ j : ℕ, j ≤ p - 1 → n0 (j + 1) - n0 j = k + 2 := by
        intro j hjp
        have hS_j := hiter j (by omega)
        obtain ⟨_, htrue_j⟩ := hp3.1 j hjp
        have hcond : Sseq j ⟨(k + 1) / 2 - 1, by omega⟩ = true := by
          rw [hS_j]
          have hfin : (⟨(k + 1) / 2 - 1, by omega⟩ : Fin k) = ⟨m - 1, hm_sub_lt⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]; exact htrue_j
        exact ((htrans j (Nat.zero_le _)).1 hcond).1
      have hgap_e : n0 (p + 1) - n0 p = k + 1 := by
        have hS_p := hiter p (Nat.le_refl p)
        obtain ⟨_, hfalse_p⟩ := hp3.2.1
        have hcond : Sseq p ⟨(k + 1) / 2 - 1, by omega⟩ = false := by
          rw [hS_p]
          have hfin : (⟨(k + 1) / 2 - 1, by omega⟩ : Fin k) = ⟨m - 1, hm_sub_lt⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]; exact hfalse_p
        exact ((htrans p (Nat.zero_le _)).2 hcond).1
      simpa using ⟨h0, hiter, hgap_d, hgap_e⟩
    | succ b ih =>
      obtain ⟨hb_omega, hb_iter, _, _⟩ := ih
      have hp3_b := hpart3 (Sseq (b * (p + 1))) hb_omega
      have hS_bp : Sseq (b * (p + 1) + p) = (L0004a2.FD k)^[p] (Sseq (b * (p + 1))) :=
        hb_iter p (Nat.le_refl p)
      have hcond_bp : Sseq (b * (p + 1) + p) ⟨(k + 1) / 2 - 1, by omega⟩ = false := by
        rw [hS_bp]
        obtain ⟨_, hfalse_p⟩ := hp3_b.2.1
        have hfin : (⟨(k + 1) / 2 - 1, by omega⟩ : Fin k) = ⟨m - 1, hm_sub_lt⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]; exact hfalse_p
      have hS_next : Sseq ((b + 1) * (p + 1)) =
          L0004a2.FE k ((L0004a2.FD k)^[p] (Sseq (b * (p + 1)))) := by
        have hidx : (b + 1) * (p + 1) = (b * (p + 1) + p) + 1 := by ring
        have hstep : Sseq ((b * (p + 1) + p) + 1) = L0004a2.FE k (Sseq (b * (p + 1) + p)) :=
          ((htrans (b * (p + 1) + p) (Nat.zero_le _)).2 hcond_bp).2
        rw [hidx, hstep, hS_bp]
      have hnext_omega : L0012.InOmega1Plus k m (Sseq ((b + 1) * (p + 1))) := by
        rw [hS_next]; exact hp3_b.2.2
      have hp3 := hpart3 (Sseq ((b + 1) * (p + 1))) hnext_omega
      have hiter : ∀ j : ℕ, j ≤ p →
          Sseq ((b + 1) * (p + 1) + j) = (L0004a2.FD k)^[j] (Sseq ((b + 1) * (p + 1))) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ihj =>
          intro hjp
          have hS_j := ihj (by omega)
          obtain ⟨_, htrue_j⟩ := hp3.1 j (by omega)
          have hcond : Sseq ((b + 1) * (p + 1) + j) ⟨(k + 1) / 2 - 1, by omega⟩ = true := by
            rw [hS_j]
            have hfin : (⟨(k + 1) / 2 - 1, by omega⟩ : Fin k) = ⟨m - 1, hm_sub_lt⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin]; exact htrue_j
          have hidx : (b + 1) * (p + 1) + (j + 1) = ((b + 1) * (p + 1) + j) + 1 := by omega
          have hstep : Sseq (((b + 1) * (p + 1) + j) + 1) =
              L0004a2.FD k (Sseq ((b + 1) * (p + 1) + j)) :=
            ((htrans ((b + 1) * (p + 1) + j) (Nat.zero_le _)).1 hcond).2
          rw [hidx, hstep, hS_j]
          exact (Function.iterate_succ_apply' (L0004a2.FD k) j (Sseq ((b + 1) * (p + 1)))).symm
      have hgap_d : ∀ j : ℕ, j ≤ p - 1 →
          n0 ((b + 1) * (p + 1) + j + 1) - n0 ((b + 1) * (p + 1) + j) = k + 2 := by
        intro j hjp
        have hS_j := hiter j (by omega)
        obtain ⟨_, htrue_j⟩ := hp3.1 j hjp
        have hcond : Sseq ((b + 1) * (p + 1) + j) ⟨(k + 1) / 2 - 1, by omega⟩ = true := by
          rw [hS_j]
          have hfin : (⟨(k + 1) / 2 - 1, by omega⟩ : Fin k) = ⟨m - 1, hm_sub_lt⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]; exact htrue_j
        exact ((htrans _ (Nat.zero_le _)).1 hcond).1
      have hgap_e : n0 ((b + 1) * (p + 1) + p + 1) - n0 ((b + 1) * (p + 1) + p) = k + 1 := by
        have hS_p := hiter p (Nat.le_refl p)
        obtain ⟨_, hfalse_p⟩ := hp3.2.1
        have hcond : Sseq ((b + 1) * (p + 1) + p) ⟨(k + 1) / 2 - 1, by omega⟩ = false := by
          rw [hS_p]
          have hfin : (⟨(k + 1) / 2 - 1, by omega⟩ : Fin k) = ⟨m - 1, hm_sub_lt⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]; exact hfalse_p
        exact ((htrans _ (Nat.zero_le _)).2 hcond).1
      exact ⟨hnext_omega, hiter, hgap_d, hgap_e⟩
  have hn0_gaps : ∀ i : ℕ,
      (i % (p + 1) ≤ p - 1 → n0 (i + 1) - n0 i = k + 2) ∧
      (i % (p + 1) = p → n0 (i + 1) - n0 i = k + 1) := by
    intro i
    have hdiv : i = (i / (p + 1)) * (p + 1) + i % (p + 1) := by
      have := Nat.div_add_mod i (p + 1)
      rw [Nat.mul_comm] at this
      exact this.symm
    have hb := hblock (i / (p + 1))
    constructor
    · intro hle
      have := hb.2.2.1 (i % (p + 1)) hle
      rwa [← hdiv] at this
    · intro heqj
      have hi_eq : (i / (p + 1)) * (p + 1) + p = i := by
        calc
          (i / (p + 1)) * (p + 1) + p = (i / (p + 1)) * (p + 1) + i % (p + 1) := by rw [heqj]
          _ = i := hdiv.symm
      have := hb.2.2.2
      rwa [hi_eq] at this
  have hn_unique : ∀ n : ℕ → ℕ,
      StrictMono n → n 0 = 0 →
      (∀ x : ℕ, W k x = true ↔ ∃ i : ℕ, n i = x) →
      ∀ i : ℕ, n i = n0 i := by
    intro n hn_strict hn0 hn_mem i
    induction i with
    | zero => rw [hn0, hn0_zero]
    | succ i ih =>
      have h1 : n0 (i + 1) ≤ n (i + 1) := by
        obtain ⟨j, hj⟩ := (hn0_mem (n (i + 1))).mp ((hn_mem (n (i + 1))).mpr ⟨i + 1, rfl⟩)
        have hlt : n0 i < n0 j := by rw [hj, ← ih]; exact hn_strict (Nat.lt_succ_self i)
        have hij : i < j := hn0_strict.lt_iff_lt.mp hlt
        rw [← hj]
        exact hn0_strict.monotone (by omega)
      have h2 : n (i + 1) ≤ n0 (i + 1) := by
        obtain ⟨j, hj⟩ := (hn_mem (n0 (i + 1))).mp ((hn0_mem (n0 (i + 1))).mpr ⟨i + 1, rfl⟩)
        have hlt : n i < n j := by rw [hj, ih]; exact hn0_strict (Nat.lt_succ_self i)
        have hij : i < j := hn_strict.lt_iff_lt.mp hlt
        rw [← hj]
        exact hn_strict.monotone (by omega)
      exact le_antisymm h2 h1
  have hT0Val_eq : T0Val = p * (k + 2) + (k + 1) := by rw [hT0Val]; ring
  have hT0Val_pos : 0 < T0Val := by rw [hT0Val_eq]; exact Nat.add_pos_right _ (Nat.succ_pos k)
  have hn0_inner : ∀ (b j : ℕ), j ≤ p →
      n0 (b * (p + 1) + j) = n0 (b * (p + 1)) + j * (k + 2) := by
    intro b j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hjp
      have hgap_j := (hblock b).2.2.1 j (by omega)
      have hle_j : n0 (b * (p + 1) + j) ≤ n0 (b * (p + 1) + j + 1) :=
        hn0_strict.monotone (by omega)
      have hadd : n0 (b * (p + 1) + j + 1) = n0 (b * (p + 1) + j) + (k + 2) := by omega
      have hidx : b * (p + 1) + (j + 1) = b * (p + 1) + j + 1 := by omega
      rw [hidx, hadd, ih (by omega)]
      ring
  have hn0_block_add : ∀ b : ℕ, n0 ((b + 1) * (p + 1)) = n0 (b * (p + 1)) + T0Val := by
    intro b
    have hidx : (b + 1) * (p + 1) = b * (p + 1) + p + 1 := by ring
    have hgap_p := (hblock b).2.2.2
    have hle_p : n0 (b * (p + 1) + p) ≤ n0 (b * (p + 1) + p + 1) :=
      hn0_strict.monotone (by omega)
    rw [hidx, show n0 (b * (p + 1) + p + 1) = n0 (b * (p + 1) + p) + (k + 1) by omega,
        hn0_inner b p (Nat.le_refl p), hT0Val_eq]
    ring
  have hn0_block : ∀ b : ℕ, n0 (b * (p + 1)) = b * T0Val := by
    intro b
    induction b with
    | zero => simpa using hn0_zero
    | succ b ih => rw [hn0_block_add b, ih]; ring
  have hn0_shift : ∀ i : ℕ, n0 (i + (p + 1)) = n0 i + T0Val := by
    intro i
    let b := i / (p + 1)
    let j := i % (p + 1)
    have hjp : j ≤ p := by
      have : j < p + 1 := Nat.mod_lt i (Nat.succ_pos p)
      omega
    have hi_eq : i = b * (p + 1) + j := by
      have := Nat.div_add_mod i (p + 1)
      rw [Nat.mul_comm] at this
      exact this.symm
    have hi_add : i + (p + 1) = (b + 1) * (p + 1) + j := by rw [hi_eq]; ring
    rw [hi_add, hn0_inner (b + 1) j hjp, hn0_block (b + 1),
        hi_eq, hn0_inner b j hjp, hn0_block b]
    ring
  have hper : IsPeriodFrom (W k) 0 T0Val := by
    intro x _
    cases hWx : W k x with
    | true =>
      obtain ⟨i, hi⟩ := (hn0_mem x).mp hWx
      refine (hn0_mem (x + T0Val)).mpr ⟨i + (p + 1), ?_⟩
      rw [hn0_shift, hi]
    | false =>
      cases hWxt : W k (x + T0Val) with
      | false => rfl
      | true =>
        obtain ⟨j, hj⟩ := (hn0_mem (x + T0Val)).mp hWxt
        by_cases hge : p + 1 ≤ j
        · have hsub : n0 (j - (p + 1)) + T0Val = n0 j := by
            rw [← hn0_shift (j - (p + 1)), Nat.sub_add_cancel hge]
          have hx_eq : n0 (j - (p + 1)) = x := by omega
          have hWt : W k x = true := (hn0_mem x).mpr ⟨j - (p + 1), hx_eq⟩
          rw [hWx] at hWt; cases hWt
        · have hlt : n0 j < n0 (p + 1) := hn0_strict (by omega)
          have hp1_val : n0 (p + 1) = T0Val := by
            have := hn0_block 1; simpa using this
          omega
  have hT0_eq : T0 k = T0Val := by
    unfold T0 minPeriod
    have hmem : T0Val ∈ { t : ℕ | 0 < t ∧ ∃ p0 : ℕ, IsPeriodFrom (W k) p0 t } :=
      ⟨hT0Val_pos, 0, hper⟩
    have hle : sInf { t : ℕ | 0 < t ∧ ∃ p0 : ℕ, IsPeriodFrom (W k) p0 t } ≤ T0Val :=
      Nat.sInf_le hmem
    rcases Nat.sInf_mem ⟨T0Val, hmem⟩ with ⟨hdpos, p0, hp0_per⟩
    let d : ℕ := sInf { t : ℕ | 0 < t ∧ ∃ p0 : ℕ, IsPeriodFrom (W k) p0 t }
    change 0 < d at hdpos
    change IsPeriodFrom (W k) p0 d at hp0_per
    let d' : ℕ := d % T0Val
    have hper_mul : ∀ c y : ℕ, W k (y + c * T0Val) = W k y := by
      intro c
      induction c with
      | zero => intro y; simp
      | succ c ih =>
        intro y
        have : y + (c + 1) * T0Val = (y + c * T0Val) + T0Val := by ring
        rw [this, hper _ (Nat.zero_le _), ih]
    have hper_mod : ∀ x : ℕ, p0 ≤ x → W k (x + d') = W k x := by
      intro x hx
      have hdiv_d : d = d' + (d / T0Val) * T0Val := by
        have := Nat.div_add_mod d T0Val
        rw [Nat.mul_comm] at this
        omega
      calc
        W k (x + d') = W k (x + d' + (d / T0Val) * T0Val) := (hper_mul _ _).symm
        _ = W k (x + d) := by rw [Nat.add_assoc, ← hdiv_d]
        _ = W k x := hp0_per x hx
    have hd'_zero : d' = 0 := by
      by_contra hne
      have hd'_pos : 0 < d' := Nat.pos_of_ne_zero hne
      have hd'_lt : d' < T0Val := Nat.mod_lt d hT0Val_pos
      let x0 : ℕ := p0 * T0Val
      have hx0_ge : p0 ≤ x0 := by
        calc
          p0 = p0 * 1 := (Nat.mul_one p0).symm
          _ ≤ p0 * T0Val := Nat.mul_le_mul_left p0 hT0Val_pos
      have hx0_eq : n0 (p0 * (p + 1)) = x0 := hn0_block p0
      have hWx0 : W k x0 = true := (hn0_mem x0).mpr ⟨p0 * (p + 1), hx0_eq⟩
      have hWx0d : W k (x0 + d') = true := by rw [hper_mod x0 hx0_ge, hWx0]
      obtain ⟨j, hj⟩ := (hn0_mem (x0 + d')).mp hWx0d
      have hj_gt : p0 * (p + 1) < j :=
        hn0_strict.lt_iff_lt.mp (by omega)
      have hj_lt : j < (p0 + 1) * (p + 1) :=
        hn0_strict.lt_iff_lt.mp (by
          rw [hn0_block (p0 + 1)]
          have : (p0 + 1) * T0Val = x0 + T0Val := by dsimp only [x0]; ring
          omega)
      have hr_exp : (p0 + 1) * (p + 1) = p0 * (p + 1) + (p + 1) := by ring
      let r0 : ℕ := j - p0 * (p + 1)
      have hr0_ge : 1 ≤ r0 := by omega
      have hr0_le : r0 ≤ p := by omega
      have hd'_eq : d' = r0 * (k + 2) := by
        have hjeq : j = p0 * (p + 1) + r0 := by omega
        rw [hjeq, hn0_inner p0 r0 hr0_le, hx0_eq] at hj
        omega
      let j1 : ℕ := p + 1 - r0
      have hj1_ge : 1 ≤ j1 := by omega
      have hj1_le : j1 ≤ p := by omega
      let x1 : ℕ := n0 (p0 * (p + 1) + j1)
      have hx1_eq : x1 = x0 + j1 * (k + 2) := by
        dsimp only [x1]
        rw [hn0_inner p0 j1 hj1_le, hx0_eq]
      have hWx1 : W k x1 = true := (hn0_mem x1).mpr ⟨p0 * (p + 1) + j1, rfl⟩
      have hWx1d : W k (x1 + d') = true := by rw [hper_mod x1 (by omega), hWx1]
      have hx1d_eq : x1 + d' = (p0 + 1) * T0Val + 1 := by
        rw [hx1_eq, hd'_eq]
        have : j1 * (k + 2) + r0 * (k + 2) = (p + 1) * (k + 2) := by
          rw [← Nat.add_mul]; congr 1; omega
        have hp1_k2 : (p + 1) * (k + 2) = T0Val + 1 := by rw [hT0Val_eq]; ring
        have hp01 : (p0 + 1) * T0Val = x0 + T0Val := by dsimp only [x0]; ring
        omega
      have hW_one : W k 1 = true := by
        rw [hx1d_eq, Nat.add_comm, hper_mul (p0 + 1) 1] at hWx1d
        exact hWx1d
      obtain ⟨u, hu⟩ := (hn0_mem 1).mp hW_one
      cases u with
      | zero => rw [hn0_zero] at hu; omega
      | succ u =>
        have hge1 : n0 1 ≤ n0 (u + 1) := hn0_strict.monotone (by omega)
        have hn0_1 : n0 1 = k + 2 := by
          have := hn0_inner 0 1 (by omega)
          simpa [hn0_zero] using this
        omega
    have hge : T0Val ≤ d := Nat.le_of_dvd hdpos (Nat.dvd_of_mod_eq_zero hd'_zero)
    exact le_antisymm hle hge
  have hP0_eq : P0 k = 0 := by
    unfold P0 minPreperiod
    have hmem0 : 0 ∈ { p0 : ℕ | IsPeriodFrom (W k) p0 (minPeriod (W k)) } := by
      change IsPeriodFrom (W k) 0 (T0 k)
      rw [hT0_eq]
      exact hper
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le hmem0)
  have hN_eq : L0006.N k = p + 1 := by
    unfold L0006.N
    rw [hP0_eq, hT0_eq, Nat.zero_add]
    have hset : (Finset.Ico 0 T0Val).filter (fun x : ℕ => W k x = true) =
        (Finset.range (p + 1)).image n0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Nat.zero_le, true_and,
                 Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hx_lt, hWx⟩
        obtain ⟨i, rfl⟩ := (hn0_mem x).mp hWx
        refine ⟨i, ?_, rfl⟩
        have hp1_val : n0 (p + 1) = T0Val := by
          have := hn0_block 1; simpa using this
        exact hn0_strict.lt_iff_lt.mp (by omega)
      · rintro ⟨i, hi, rfl⟩
        refine ⟨?_, (hn0_mem (n0 i)).mpr ⟨i, rfl⟩⟩
        have hp1_val : n0 (p + 1) = T0Val := by
          have := hn0_block 1; simpa using this
        rw [← hp1_val]
        exact hn0_strict hi
    rw [hset, Finset.card_image_of_injective _ hn0_strict.injective, Finset.card_range]
  refine ⟨?_, hper, hP0_eq, hT0_eq, hN_eq⟩
  intro n hn_strict hn0 hn_mem i
  rw [hn_unique n hn_strict hn0 hn_mem i, hn_unique n hn_strict hn0 hn_mem (i + 1)]
  exact hn0_gaps i

/-! ### 6. Main theorem `L0012` -/

theorem L0012 : L0012.Stmt := by
  intro r p q s hr hp2 hp_even hq1 hq_odd hs_odd hs16 heq m k T0Val
  have hL_eq := L0012_L_eq hr heq rfl
  obtain ⟨hm_ge16, hm_ge16q, hm_even, hm_div4, hk_ge31, _, hkp1_eq⟩ :=
    L0012_basic_bounds hr hq1 rfl rfl
  have hpart1 := L0012_part1 hr hq1 hq_odd hk_ge31 hkp1_eq
  have hpart2 := L0012_part2 hr hq1 hq_odd rfl rfl hm_ge16
  have hpart3 := L0012_part3 hr hp2 hp_even hq1 hq_odd hs_odd hs16 rfl rfl
    hm_ge16 hm_ge16q hm_even hm_div4 hL_eq
  have hpart4 := L0012_part4 hp2 rfl hm_ge16 rfl hpart2 hpart3
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end NimD
