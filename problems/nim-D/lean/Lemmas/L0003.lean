import NimD.Defs
import NimD.Statements.L0003

set_option autoImplicit false

namespace NimD

private lemma L_succ (k n : ℕ) : L k (n + 1) = stepLabel k (LHist k n) := rfl

private lemma LHist_length (k n : ℕ) : (LHist k n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [LHist, List.length_cons, ih]

private lemma LHist_getElem? (k n i : ℕ) (hi : i ≤ n) :
    (LHist k n)[i]? = some (L k (n - i)) := by
  induction n generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ n ih =>
    cases i with
    | zero =>
      simp only [L, LHist, List.getElem?_cons_zero, Nat.sub_zero]
    | succ i =>
      simp only [LHist, List.getElem?_cons_succ, Nat.succ_sub_succ]
      exact ih i (by omega)

private lemma getElem?_take_lt (l : List Label) (k d : ℕ) (h : d < k) :
    (l.take k)[d]? = l[d]? := by
  induction k generalizing l d with
  | zero => omega
  | succ k ih =>
    cases l with
    | nil => simp
    | cons a rest =>
      cases d with
      | zero => simp
      | succ d =>
        simp only [List.take_succ_cons, List.getElem?_cons_succ]
        exact ih rest d (by omega)

private lemma mem_collectA (x : ℕ) (l : List Label) (y : ℕ) :
    y ∈ collectA x l ↔
      ∃ d : ℕ, d < l.length ∧ y = x + d ∧
        (l[d]? = some Label.top ∨ l[d]? = some (Label.single (x + d))) := by
  induction l generalizing x with
  | nil =>
    simp [collectA]
  | cons lbl rest ih =>
    cases lbl with
    | top =>
      simp only [collectA, List.mem_cons, ih (x + 1)]
      constructor
      · rintro (rfl | ⟨d, hd, hy, hlbl⟩)
        · exact ⟨0, by simp, by omega, Or.inl (by simp)⟩
        · refine ⟨d + 1, by simp only [List.length_cons]; omega, by omega, ?_⟩
          have hadd : x + 1 + d = x + (d + 1) := by omega
          simp only [List.getElem?_cons_succ]
          rw [← hadd]
          exact hlbl
      · rintro ⟨d, hd, hy, hlbl⟩
        cases d with
        | zero =>
          left; omega
        | succ d =>
          right
          refine ⟨d, by simp only [List.length_cons] at hd; omega, by omega, ?_⟩
          have hadd : x + (d + 1) = x + 1 + d := by omega
          simp only [List.getElem?_cons_succ] at hlbl
          rw [← hadd]
          exact hlbl
    | bot =>
      simp only [collectA, ih (x + 1)]
      constructor
      · rintro ⟨d, hd, hy, hlbl⟩
        refine ⟨d + 1, by simp only [List.length_cons]; omega, by omega, ?_⟩
        have hadd : x + 1 + d = x + (d + 1) := by omega
        simp only [List.getElem?_cons_succ]
        rw [← hadd]
        exact hlbl
      · rintro ⟨d, hd, hy, hlbl⟩
        cases d with
        | zero =>
          simp at hlbl
        | succ d =>
          refine ⟨d, by simp only [List.length_cons] at hd; omega, by omega, ?_⟩
          have hadd : x + (d + 1) = x + 1 + d := by omega
          simp only [List.getElem?_cons_succ] at hlbl
          rw [← hadd]
          exact hlbl
    | single q =>
      by_cases hq : q = x
      · subst hq
        simp only [collectA, ↓reduceIte, List.mem_cons, ih (q + 1)]
        constructor
        · rintro (rfl | ⟨d, hd, hy, hlbl⟩)
          · exact ⟨0, by simp, by omega, Or.inr (by simp)⟩
          · refine ⟨d + 1, by simp only [List.length_cons]; omega, by omega, ?_⟩
            have hadd : q + 1 + d = q + (d + 1) := by omega
            simp only [List.getElem?_cons_succ]
            rw [← hadd]
            exact hlbl
        · rintro ⟨d, hd, hy, hlbl⟩
          cases d with
          | zero =>
            left; omega
          | succ d =>
            right
            refine ⟨d, by simp only [List.length_cons] at hd; omega, by omega, ?_⟩
            have hadd : q + (d + 1) = q + 1 + d := by omega
            simp only [List.getElem?_cons_succ] at hlbl
            rw [← hadd]
            exact hlbl
      · simp only [collectA, hq, ↓reduceIte, ih (x + 1)]
        constructor
        · rintro ⟨d, hd, hy, hlbl⟩
          refine ⟨d + 1, by simp only [List.length_cons]; omega, by omega, ?_⟩
          have hadd : x + 1 + d = x + (d + 1) := by omega
          simp only [List.getElem?_cons_succ]
          rw [← hadd]
          exact hlbl
        · rintro ⟨d, hd, hy, hlbl⟩
          cases d with
          | zero =>
            simp at hlbl
            exact absurd hlbl hq
          | succ d =>
            refine ⟨d, by simp only [List.length_cons] at hd; omega, by omega, ?_⟩
            have hadd : x + (d + 1) = x + 1 + d := by omega
            simp only [List.getElem?_cons_succ] at hlbl
            rw [← hadd]
            exact hlbl

private lemma collectA_ge (x : ℕ) (l : List Label) (y : ℕ) (hy : y ∈ collectA x l) :
    x ≤ y := by
  rw [mem_collectA] at hy
  rcases hy with ⟨d, _, rfl, _⟩
  omega

private lemma collectA_nodup (x : ℕ) (l : List Label) :
    (collectA x l).Nodup := by
  induction l generalizing x with
  | nil =>
    simp [collectA]
  | cons lbl rest ih =>
    have hnotmem : x ∉ collectA (x + 1) rest := by
      intro hmem
      have hge := collectA_ge (x + 1) rest x hmem
      omega
    cases lbl with
    | top =>
      exact List.nodup_cons.mpr ⟨hnotmem, ih (x + 1)⟩
    | bot =>
      exact ih (x + 1)
    | single q =>
      by_cases hq : q = x
      · subst hq
        simp only [collectA, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨hnotmem, ih (q + 1)⟩
      · simp only [collectA, hq, ↓reduceIte]
        exact ih (x + 1)

private lemma eq_nil_of_forall_not_mem (l : List ℕ) (h : ∀ y : ℕ, y ∉ l) : l = [] := by
  cases l with
  | nil => rfl
  | cons a rest => exact absurd (by simp) (h a)

private lemma eq_singleton_of_nodup_of_mem_iff (l : List ℕ) (m : ℕ)
    (hnd : l.Nodup) (hmem : ∀ y : ℕ, y ∈ l ↔ y = m) : l = [m] := by
  cases l with
  | nil =>
    have hm : m ∈ ([] : List ℕ) := (hmem m).mpr rfl
    simp at hm
  | cons a rest =>
    have ha : a = m := (hmem a).mp (by simp)
    subst ha
    cases rest with
    | nil => rfl
    | cons b rest' =>
      have hb : b = a := (hmem b).mp (by simp)
      subst hb
      have hnot : b ∉ b :: rest' := (List.nodup_cons.mp hnd).1
      exact absurd (by simp) hnot

private lemma mem_collectA_LHist_take (k n y : ℕ) :
    y ∈ collectA 1 ((LHist k n).take k) ↔
      1 ≤ y ∧ y ≤ k ∧ y ≤ n + 1 ∧
        (L k (n + 1 - y) = Label.top ∨ L k (n + 1 - y) = Label.single y) := by
  rw [mem_collectA]
  have hlen : ((LHist k n).take k).length = min k (n + 1) := by
    rw [List.length_take, LHist_length]
  constructor
  · rintro ⟨d, hd, hy, hlbl⟩
    rw [hlen] at hd
    have hdk : d < k := lt_of_lt_of_le hd (min_le_left _ _)
    have hdn : d ≤ n := by
      have : d < n + 1 := lt_of_lt_of_le hd (min_le_right _ _)
      omega
    have hget : ((LHist k n).take k)[d]? = some (L k (n - d)) := by
      rw [getElem?_take_lt (LHist k n) k d hdk, LHist_getElem? k n d hdn]
    rw [hget] at hlbl
    have hsub : n + 1 - y = n - d := by omega
    rw [hsub]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rcases hlbl with h | h
    · left; exact Option.some.inj h
    · right; rw [hy]; exact Option.some.inj h
  · rintro ⟨hy1, hyk, hyn, hlbl⟩
    refine ⟨y - 1, ?_, by omega, ?_⟩
    · rw [hlen]
      omega
    · have hdk : y - 1 < k := by omega
      have hdn : y - 1 ≤ n := by omega
      have hget : ((LHist k n).take k)[y - 1]? = some (L k (n - (y - 1))) := by
        rw [getElem?_take_lt (LHist k n) k (y - 1) hdk, LHist_getElem? k n (y - 1) hdn]
      rw [hget]
      have hsub : n - (y - 1) = n + 1 - y := by omega
      have hadd : 1 + (y - 1) = y := by omega
      rw [hsub, hadd]
      rcases hlbl with h | h
      · left; rw [h]
      · right; rw [h]

theorem L0003 : L0003.Stmt := by
  -- S1: K0 := 2, pk := 0
  refine ⟨2, le_refl 2, ?_⟩
  intro k hk hk2
  refine ⟨0, ?_⟩
  intro n1 n2 _ hlt hW1 hW2 hmid
  -- S2: k ∈ K1, k ≥ 2 より k は 3 以上の奇数
  have h2dvd : 2 ∣ k + 1 := by
    by_contra hnot
    have h0 : padicValNat 2 (k + 1) = 0 := padicValNat.eq_zero_of_not_dvd hnot
    have hmod : padicValNat 2 (k + 1) % 2 = 1 := hk.2
    omega
  rcases h2dvd with ⟨q, hq⟩
  have hk_odd : k % 2 = 1 := by omega
  have hk3 : 3 ≤ k := by omega
  -- S3: m := (k + 1) / 2
  let m : ℕ := (k + 1) / 2
  have hm_eq : 2 * m = k + 1 := by omega
  have hm_ge2 : 2 ≤ m := by omega
  have hm_lek : m ≤ k - 1 := by omega
  -- S4: L k n1 = Label.top
  have hL_n1 : L k n1 = Label.top := by
    unfold W at hW1
    exact of_decide_eq_true hW1
  -- S5: 1 ≤ j ≤ k に対し L k (n1 + j) は single j または bot
  have hS5 : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      L k (n1 + j) = Label.single j ∨ L k (n1 + j) = Label.bot := by
    intro j hj1 hjk
    have hsucc : n1 + j = (n1 + j - 1) + 1 := by omega
    rw [hsucc, L_succ]
    unfold stepLabel
    have hmem_j : j ∈ collectA 1 ((LHist k (n1 + j - 1)).take k) := by
      rw [mem_collectA_LHist_take]
      refine ⟨hj1, hjk, by omega, ?_⟩
      have hsub : n1 + j - 1 + 1 - j = n1 := by omega
      rw [hsub, hL_n1]
      left; rfl
    cases hcol : collectA 1 ((LHist k (n1 + j - 1)).take k) with
    | nil =>
      rw [hcol] at hmem_j
      simp at hmem_j
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hcol] at hmem_j
        simp only [List.mem_singleton] at hmem_j
        left
        rw [hmem_j]
      | cons b rest' =>
        right
        rfl
  -- S6: 1 ≤ j ≤ k に対し W k (n1 + j) = false
  have hS6 : ∀ j : ℕ, 1 ≤ j → j ≤ k → W k (n1 + j) = false := by
    intro j hj1 hjk
    have h := hS5 j hj1 hjk
    unfold W
    rcases h with h | h <;> simp [h]
  -- S7: A_k(n1 + k + 1) の要素の特徴づけ
  have hS7 : ∀ y : ℕ, y ∈ collectA 1 ((LHist k (n1 + k)).take k) ↔
      y = m ∧ L k (n1 + m) = Label.single m := by
    intro y
    rw [mem_collectA_LHist_take]
    constructor
    · rintro ⟨hy1, hyk, _, hlbl⟩
      let j : ℕ := k + 1 - y
      have hj1 : 1 ≤ j := by omega
      have hjk : j ≤ k := by omega
      have hsub : n1 + k + 1 - y = n1 + j := by omega
      rw [hsub] at hlbl
      have hLj := hS5 j hj1 hjk
      rcases hlbl with htop | hsingle
      · rcases hLj with hs | hb
        · rw [hs] at htop; cases htop
        · rw [hb] at htop; cases htop
      · rcases hLj with hs | hb
        · rw [hs] at hsingle
          have hjeq : j = y := Label.single.inj hsingle
          have hym : y = m := by omega
          have hjm : j = m := by omega
          rw [hjm] at hs
          exact ⟨hym, hs⟩
        · rw [hb] at hsingle; cases hsingle
    · rintro ⟨rfl, hLm⟩
      refine ⟨by omega, by omega, by omega, ?_⟩
      have hsub : n1 + k + 1 - m = n1 + m := by omega
      rw [hsub, hLm]
      right; rfl
  -- S8: L k (n1 + m) の場合分け
  rcases hS5 m (by omega) (by omega) with hLm_single | hLm_bot
  · -- S11–S13: 場合2 L k (n1 + m) = Label.single m
    have hcol1 : collectA 1 ((LHist k (n1 + k)).take k) = [m] :=
      eq_singleton_of_nodup_of_mem_iff
        (collectA 1 ((LHist k (n1 + k)).take k))
        m
        (collectA_nodup 1 ((LHist k (n1 + k)).take k))
        (fun y => by rw [hS7 y]; exact ⟨fun h => h.1, fun h => ⟨h, hLm_single⟩⟩)
    have hL_k1 : L k (n1 + k + 1) = Label.single m := by
      rw [L_succ]
      unfold stepLabel
      rw [hcol1]
    have hW_k1_false : W k (n1 + k + 1) = false := by
      unfold W
      simp [hL_k1]
    have hcol2 : collectA 1 ((LHist k (n1 + k + 1)).take k) = [] := by
      apply eq_nil_of_forall_not_mem
      intro y hy
      rw [mem_collectA_LHist_take] at hy
      rcases hy with ⟨hy1, hyk, _, hlbl⟩
      by_cases hy_eq1 : y = 1
      · subst hy_eq1
        have hsub : n1 + k + 1 + 1 - 1 = n1 + k + 1 := by omega
        rw [hsub, hL_k1] at hlbl
        rcases hlbl with htop | hsingle
        · cases htop
        · have hm1 : m = 1 := Label.single.inj hsingle
          omega
      · let j : ℕ := k + 2 - y
        have hj1 : 1 ≤ j := by omega
        have hjk : j ≤ k := by omega
        have hsub : n1 + k + 1 + 1 - y = n1 + j := by omega
        rw [hsub] at hlbl
        have hLj := hS5 j hj1 hjk
        rcases hlbl with htop | hsingle
        · rcases hLj with hs | hb
          · rw [hs] at htop; cases htop
          · rw [hb] at htop; cases htop
        · rcases hLj with hs | hb
          · rw [hs] at hsingle
            have hjeq : j = y := Label.single.inj hsingle
            omega
          · rw [hb] at hsingle; cases hsingle
    have hL_k2 : L k (n1 + k + 2) = Label.top := by
      rw [L_succ]
      unfold stepLabel
      rw [hcol2]
    have hW_k2_true : W k (n1 + k + 2) = true := by
      unfold W
      simp [hL_k2]
    have hn2_eq : n2 = n1 + k + 2 := by
      by_contra hne
      by_cases hlt' : n2 < n1 + k + 2
      · by_cases heq1 : n2 = n1 + k + 1
        · rw [heq1, hW_k1_false] at hW2
          cases hW2
        · have hf := hS6 (n2 - n1) (by omega) (by omega)
          have hadd : n1 + (n2 - n1) = n2 := by omega
          rw [hadd] at hf
          rw [hf] at hW2
          cases hW2
      · have hf := hmid (n1 + k + 2) (by omega) (by omega)
        rw [hW_k2_true] at hf
        cases hf
    -- S14
    right
    omega
  · -- S9–S10: 場合1 L k (n1 + m) = Label.bot
    have hcol1 : collectA 1 ((LHist k (n1 + k)).take k) = [] := by
      apply eq_nil_of_forall_not_mem
      intro y hy
      have hsingle : L k (n1 + m) = Label.single m := ((hS7 y).mp hy).2
      rw [hLm_bot] at hsingle
      cases hsingle
    have hL_k1 : L k (n1 + k + 1) = Label.top := by
      rw [L_succ]
      unfold stepLabel
      rw [hcol1]
    have hW_k1_true : W k (n1 + k + 1) = true := by
      unfold W
      simp [hL_k1]
    have hn2_eq : n2 = n1 + k + 1 := by
      by_contra hne
      by_cases hlt' : n2 < n1 + k + 1
      · have hf := hS6 (n2 - n1) (by omega) (by omega)
        have hadd : n1 + (n2 - n1) = n2 := by omega
        rw [hadd] at hf
        rw [hf] at hW2
        cases hW2
      · have hf := hmid (n1 + k + 1) (by omega) (by omega)
        rw [hW_k1_true] at hf
        cases hf
    -- S14
    left
    omega

end NimD
