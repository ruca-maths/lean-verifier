import NimD.Defs
import NimD.Statements.L0004a2
import NimD.Statements.L0006
import NimD.Lemmas.L0006
import NimD.Statements.L0008
import NimD.Statements.L0010

set_option autoImplicit false

namespace NimD

private theorem fdVal_odd {k : ℕ} {S : Fin k → Bool} {n : ℕ}
    (h0 : n ≠ 0) (hk : n ≠ k) (hm1 : n ≠ (k + 1) / 2 - 1) (hodd : n % 2 = 1)
    (hlt : (k + 1) / 2 + (n + 1) / 2 - 1 < k) :
    L0004a2.FDVal k S n = !(S ⟨(k + 1) / 2 + (n + 1) / 2 - 1, hlt⟩) := by
  rw [L0004a2.FDVal, dif_neg h0]
  dsimp only
  rw [if_neg hk, if_neg hm1, if_pos hodd, dif_pos hlt]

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

private theorem v2_target (Q : ℕ) : v2 (24 * Q + 20) = 2 := by
  rw [v2_even (by omega) (by omega)]
  have h1 : (24 * Q + 20) / 2 = 12 * Q + 10 := by omega
  rw [h1, v2_even (by omega) (by omega)]
  have h2 : (12 * Q + 10) / 2 = 6 * Q + 5 := by omega
  rw [h2, v2_odd (by omega)]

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

private theorem isFirstZero_one {k : ℕ} (hk : 25 ≤ k) (hkmod : k % 32 = 25)
    {S : Fin k → Bool}
    (hInI : L0006.InI k S)
    (hP : S ⟨24 * (k / 32) + 20 - 1, by omega⟩ = true) :
    L0008.IsFirstZero k (by omega) S 1 := by
  refine ⟨by omega, ?_, ?_⟩
  · intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    exact hInI.1 ⟨(k + 1) / 2 - 1, by omega⟩ (by dsimp; omega)
  · change L0004a2.FDVal k S ((k + 1) / 2 - 1 + 1) = false
    have hidx : (k + 1) / 2 - 1 + 1 = (k + 1) / 2 := by omega
    rw [hidx]
    rw [fdVal_odd (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hfin :
        (⟨(k + 1) / 2 + ((k + 1) / 2 + 1) / 2 - 1, by omega⟩ : Fin k) =
          ⟨24 * (k / 32) + 20 - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin, hP]
    rfl

private theorem step_preserves {k : ℕ} (hk : 25 ≤ k) (hkmod : k % 32 = 25)
    (hFE : ∀ T, L0006.InI k (L0004a2.FE k T))
    {S : Fin k → Bool}
    (hInI : L0006.InI k S) :
    L0004a2.FE k (L0004a2.FD k S) ⟨24 * (k / 32) + 20 - 1, by omega⟩ = true := by
  change L0004a2.FEVal k (L0004a2.FD k S) (24 * (k / 32) + 20 - 1 + 1) = true
  have hp : 24 * (k / 32) + 20 - 1 + 1 = 24 * (k / 32) + 20 := by omega
  rw [hp]
  rw [feVal_even (by omega) (by omega) (by omega)]
  have hfirst : L0004a2.FEVal k (L0004a2.FD k S) ((24 * (k / 32) + 20) / 2) = false := by
    have hval := (hFE (L0004a2.FD k S)).2 ⟨12 * (k / 32) + 10 - 1, by omega⟩ (by dsimp; omega)
    change L0004a2.FEVal k (L0004a2.FD k S) (12 * (k / 32) + 10 - 1 + 1) = false at hval
    have heq : (24 * (k / 32) + 20) / 2 = 12 * (k / 32) + 10 - 1 + 1 := by omega
    rw [heq]
    exact hval
  have hsecond :
      L0004a2.FD k S ⟨(k + 1) / 2 + (24 * (k / 32) + 20) / 2 - 1, by omega⟩ = false := by
    change L0004a2.FDVal k S ((k + 1) / 2 + (24 * (k / 32) + 20) / 2 - 1 + 1) = false
    have hidx :
        (k + 1) / 2 + (24 * (k / 32) + 20) / 2 - 1 + 1 = 28 * (k / 32) + 23 := by omega
    rw [hidx]
    rw [fdVal_odd (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hStrue := hInI.1
      ⟨(k + 1) / 2 + (28 * (k / 32) + 23 + 1) / 2 - 1, by omega⟩ (by dsimp; omega)
    rw [hStrue]
    rfl
  rw [hfirst, hsecond]
  rfl

theorem L0010 : L0010.Stmt := by
  intro k hk hkmod
  have hL6 := L0006.1 k (by omega) (by omega)
  have hFE : ∀ S : Fin k → Bool, L0006.InI k (L0004a2.FE k S) := hL6.1
  have hS0 : L0006.InI k (L0006.S0 k) := hL6.2.1
  have hS0_target : L0006.S0 k ⟨24 * (k / 32) + 20 - 1, by omega⟩ = true := by
    unfold L0006.S0
    dsimp only
    have hp : 24 * (k / 32) + 20 - 1 + 1 = 24 * (k / 32) + 20 := by omega
    rw [hp]
    have hLchar := (L_char k (24 * (k / 32) + 20) (by omega) (by omega)).2
    have hsingle : L k (24 * (k / 32) + 20) = Label.single (24 * (k / 32) + 20) :=
      hLchar.mpr (by have hv := v2_target (k / 32); omega)
    exact decide_eq_true hsingle
  constructor
  · let Z : ℕ → (Fin k → Bool) :=
      Nat.rec (L0006.S0 k) (fun _ s => L0004a2.FE k (L0004a2.FD k s))
    let rk : ℕ → ℕ := fun _ => 1
    have hinv : ∀ t : ℕ,
        L0006.InI k (Z t) ∧ Z t ⟨24 * (k / 32) + 20 - 1, by omega⟩ = true := by
      intro t
      induction t with
      | zero => exact ⟨hS0, hS0_target⟩
      | succ t ih =>
        exact ⟨hFE (L0004a2.FD k (Z t)), step_preserves hk hkmod hFE ih.1⟩
    refine ⟨Z, rk, rfl, ?_, ?_⟩
    · intro t
      exact isFirstZero_one hk hkmod (hinv t).1 (hinv t).2
    · intro t
      rfl
  · intro Z rk hrun
    have hall : ∀ t : ℕ,
        L0006.InI k (Z t) ∧ Z t ⟨24 * (k / 32) + 20 - 1, by omega⟩ = true ∧ rk t = 1 := by
      intro t
      induction t with
      | zero =>
        have hZ0 : Z 0 = L0006.S0 k := hrun.1
        have hI0 : L0006.InI k (Z 0) := by rw [hZ0]; exact hS0
        have hP0 : Z 0 ⟨24 * (k / 32) + 20 - 1, by omega⟩ = true := by rw [hZ0]; exact hS0_target
        have hr0 : rk 0 = 1 :=
          isFirstZero_unique (hrun.2.1 0) (isFirstZero_one hk hkmod hI0 hP0)
        exact ⟨hI0, hP0, hr0⟩
      | succ t ih =>
        have hZt1 : Z (t + 1) = L0004a2.FE k (L0004a2.FD k (Z t)) := by
          rw [hrun.2.2 t, ih.2.2]
          rfl
        have hIt1 : L0006.InI k (Z (t + 1)) := by
          rw [hZt1]; exact hFE (L0004a2.FD k (Z t))
        have hPt1 : Z (t + 1) ⟨24 * (k / 32) + 20 - 1, by omega⟩ = true := by
          rw [hZt1]; exact step_preserves hk hkmod hFE ih.1
        have hrt1 : rk (t + 1) = 1 :=
          isFirstZero_unique (hrun.2.1 (t + 1)) (isFirstZero_one hk hkmod hIt1 hPt1)
        exact ⟨hIt1, hPt1, hrt1⟩
    exact ⟨0, fun t _ => (hall t).2.2⟩

end NimD
