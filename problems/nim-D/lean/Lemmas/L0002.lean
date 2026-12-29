import NimD.Defs
import NimD.Statements.L0002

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

private lemma L_eq_top_of_forall_not_mem (k n : ℕ)
    (h : ∀ y : ℕ, y ∉ collectA 1 ((LHist k n).take k)) :
    L k (n + 1) = Label.top := by
  rw [L_succ, stepLabel, eq_nil_of_forall_not_mem _ h]

private lemma L_eq_single_of_mem_iff (k n q : ℕ)
    (h : ∀ y : ℕ, y ∈ collectA 1 ((LHist k n).take k) ↔ y = q) :
    L k (n + 1) = Label.single q := by
  rw [L_succ, stepLabel, eq_singleton_of_nodup_of_mem_iff _ q (collectA_nodup _ _) h]

private lemma L_eq_bot_of_two_mem (k n x y : ℕ) (hxy : x ≠ y)
    (hx : x ∈ collectA 1 ((LHist k n).take k))
    (hy : y ∈ collectA 1 ((LHist k n).take k)) :
    L k (n + 1) = Label.bot := by
  rw [L_succ, stepLabel]
  generalize collectA 1 ((LHist k n).take k) = l at hx hy
  cases l with
  | nil => simp at hx
  | cons a rest =>
    cases rest with
    | nil =>
      simp at hx hy
      exact absurd (hx.trans hy.symm) hxy
    | cons b rest' => rfl

private lemma L_eq_bot_or_single_of_mem (k n j : ℕ)
    (hj : j ∈ collectA 1 ((LHist k n).take k)) :
    L k (n + 1) = Label.bot ∨ L k (n + 1) = Label.single j := by
  rw [L_succ, stepLabel]
  generalize collectA 1 ((LHist k n).take k) = l at hj
  cases l with
  | nil => simp at hj
  | cons a rest =>
    cases rest with
    | nil =>
      simp at hj
      right; rw [hj]
    | cons b rest' =>
      left; rfl

-- パート 1: T0 1 = 1
private lemma L_one_succ (n : ℕ) : L 1 (n + 1) = Label.single 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply L_eq_single_of_mem_iff
    intro y
    rw [mem_collectA_LHist_take]
    constructor
    · rintro ⟨hy1, hyk, _, _⟩
      omega
    · rintro rfl
      refine ⟨le_refl 1, le_refl 1, by omega, Or.inr ?_⟩
      simpa using ih

private lemma W_one_eq_false (n : ℕ) (hn : 1 ≤ n) : W 1 n = false := by
  cases n with
  | zero => omega
  | succ n =>
    unfold W
    rw [L_one_succ n]
    rfl

private lemma T0_one : T0 1 = 1 := by
  have hmem1 : 1 ∈ { t : ℕ | 0 < t ∧ ∃ p : ℕ, IsPeriodFrom (W 1) p t } := by
    refine ⟨by omega, 1, ?_⟩
    intro n hn
    rw [W_one_eq_false (n + 1) (by omega), W_one_eq_false n hn]
  have hle : T0 1 ≤ 1 := Nat.sInf_le hmem1
  have hpos : 0 < T0 1 := (Nat.sInf_mem ⟨1, hmem1⟩).1
  omega

-- パート 2: k ≥ 5 ∧ k % 8 = 5 → T0 k = 2 * k + 3
private lemma L_after_top (k u j : ℕ) (hL : L k u = Label.top)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    L k (u + j) = Label.bot ∨ L k (u + j) = Label.single j := by
  have heq : u + j = (u + j - 1) + 1 := by omega
  rw [heq]
  apply L_eq_bot_or_single_of_mem
  rw [mem_collectA_LHist_take]
  refine ⟨hj1, hjk, by omega, Or.inl ?_⟩
  have hsub : u + j - 1 + 1 - j = u := by omega
  rw [hsub]
  exact hL

private def CondD (k s : ℕ) : Prop :=
  L k s = Label.top ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ k → j % 2 = 1 → L k (s + j) = Label.single j) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ k → L k (s + j) = Label.bot ∨ L k (s + j) = Label.single j) ∧
  L k (s + k + 1) = Label.single ((k + 1) / 2)

private def CondE (k t : ℕ) : Prop :=
  L k t = Label.top ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ k → L k (t + j) = Label.bot ∨ L k (t + j) = Label.single j) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ k → j % 4 = 3 → L k (t + j) = Label.bot)

private lemma condD_zero (k : ℕ) (hk5 : 5 ≤ k) (hk8 : k % 8 = 5) : CondD k 0 := by
  have hD1 : L k 0 = Label.top := rfl
  have hD3 : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      L k (0 + j) = Label.bot ∨ L k (0 + j) = Label.single j :=
    fun j hj1 hjk => L_after_top k 0 j hD1 hj1 hjk
  have hD2 : ∀ j : ℕ, 1 ≤ j → j ≤ k → j % 2 = 1 → L k (0 + j) = Label.single j := by
    intro j hj1 hjk hjodd
    have heq : 0 + j = (j - 1) + 1 := by omega
    rw [heq]
    apply L_eq_single_of_mem_iff
    intro y
    rw [mem_collectA_LHist_take]
    have hsub : j - 1 + 1 - j = 0 := by omega
    constructor
    · rintro ⟨hy1, _, hyj, hlbl⟩
      by_cases hy : y = j
      · exact hy
      · have hi1 : 1 ≤ j - y := by omega
        have hik : j - y ≤ k := by omega
        have hsub : j - 1 + 1 - y = 0 + (j - y) := by omega
        rw [hsub] at hlbl
        rcases hD3 (j - y) hi1 hik with hbot | hsing
        · rw [hbot] at hlbl
          rcases hlbl with h | h <;> cases h
        · rw [hsing] at hlbl
          rcases hlbl with h | h
          · cases h
          · injection h with hij
            omega
    · rintro rfl
      refine ⟨hj1, hjk, by omega, Or.inl ?_⟩
      rw [hsub]
      exact hD1
  have hD4 : L k (0 + k + 1) = Label.single ((k + 1) / 2) := by
    have heq : 0 + k + 1 = k + 1 := by omega
    rw [heq]
    apply L_eq_single_of_mem_iff
    intro y
    rw [mem_collectA_LHist_take]
    constructor
    · rintro ⟨hy1, hyk, _, hlbl⟩
      have hi1 : 1 ≤ k + 1 - y := by omega
      have hik : k + 1 - y ≤ k := by omega
      have hsub : k + 1 - y = 0 + (k + 1 - y) := by omega
      rw [hsub] at hlbl
      rcases hD3 (k + 1 - y) hi1 hik with hbot | hsing
      · rw [hbot] at hlbl
        rcases hlbl with h | h <;> cases h
      · rw [hsing] at hlbl
        rcases hlbl with h | h
        · cases h
        · injection h with hij
          omega
    · rintro rfl
      refine ⟨by omega, by omega, by omega, Or.inr ?_⟩
      have hsub : k + 1 - (k + 1) / 2 = 0 + (k + 1) / 2 := by omega
      rw [hsub]
      exact hD2 ((k + 1) / 2) (by omega) (by omega) (by omega)
  exact ⟨hD1, hD2, hD3, hD4⟩

private lemma condE_of_condD (k s : ℕ) (_hk5 : 5 ≤ k) (hk8 : k % 8 = 5)
    (hD : CondD k s) : CondE k (s + k + 2) := by
  rcases hD with ⟨hD1, hD2, hD3, hD4⟩
  have hE1 : L k (s + k + 2) = Label.top := by
    have heq : s + k + 2 = (s + k + 1) + 1 := by omega
    rw [heq]
    apply L_eq_top_of_forall_not_mem
    intro y hy
    rw [mem_collectA_LHist_take] at hy
    rcases hy with ⟨hy1, hyk, _, hlbl⟩
    by_cases hy_eq1 : y = 1
    · subst hy_eq1
      have hsub : s + k + 1 + 1 - 1 = s + k + 1 := by omega
      rw [hsub, hD4] at hlbl
      rcases hlbl with h | h
      · cases h
      · injection h with hval
        omega
    · have hj1 : 1 ≤ k + 2 - y := by omega
      have hjk : k + 2 - y ≤ k := by omega
      have hsub : s + k + 1 + 1 - y = s + (k + 2 - y) := by omega
      rw [hsub] at hlbl
      rcases hD3 (k + 2 - y) hj1 hjk with hbot | hsing
      · rw [hbot] at hlbl
        rcases hlbl with h | h <;> cases h
      · rw [hsing] at hlbl
        rcases hlbl with h | h
        · cases h
        · injection h with hval
          omega
  have hE2 : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      L k (s + k + 2 + j) = Label.bot ∨ L k (s + k + 2 + j) = Label.single j :=
    fun j hj1 hjk => L_after_top k (s + k + 2) j hE1 hj1 hjk
  have hE3 : ∀ j : ℕ, 1 ≤ j → j ≤ k → j % 4 = 3 → L k (s + k + 2 + j) = Label.bot := by
    intro j hj1 hjk hj4
    let x : ℕ := (k + 2 + j) / 2
    have hx_eq : 2 * x = k + 2 + j := by omega
    have hx1 : 1 ≤ x := by omega
    have hxk : x ≤ k := by omega
    have hxodd : x % 2 = 1 := by omega
    have hjx : j ≠ x := by omega
    have heq : s + k + 2 + j = (s + k + 2 + j - 1) + 1 := by omega
    rw [heq]
    apply L_eq_bot_of_two_mem k (s + k + 2 + j - 1) j x hjx
    · rw [mem_collectA_LHist_take]
      refine ⟨hj1, hjk, by omega, Or.inl ?_⟩
      have hsub : s + k + 2 + j - 1 + 1 - j = s + k + 2 := by omega
      rw [hsub]
      exact hE1
    · rw [mem_collectA_LHist_take]
      refine ⟨hx1, hxk, by omega, Or.inr ?_⟩
      have hsub : s + k + 2 + j - 1 + 1 - x = s + x := by omega
      rw [hsub]
      exact hD2 x hx1 hxk hxodd
  exact ⟨hE1, hE2, hE3⟩

private lemma condD_of_condE (k t : ℕ) (hk5 : 5 ≤ k) (hk8 : k % 8 = 5)
    (hE : CondE k t) : CondD k (t + k + 1) := by
  rcases hE with ⟨hE1, hE2, hE3⟩
  have hD1 : L k (t + k + 1) = Label.top := by
    have heq : t + k + 1 = (t + k) + 1 := by omega
    rw [heq]
    apply L_eq_top_of_forall_not_mem
    intro y hy
    rw [mem_collectA_LHist_take] at hy
    rcases hy with ⟨hy1, hyk, _, hlbl⟩
    have hj1 : 1 ≤ k + 1 - y := by omega
    have hjk : k + 1 - y ≤ k := by omega
    have hsub : t + k + 1 - y = t + (k + 1 - y) := by omega
    rw [hsub] at hlbl
    rcases hE2 (k + 1 - y) hj1 hjk with hbot | hsing
    · rw [hbot] at hlbl
      rcases hlbl with h | h <;> cases h
    · rw [hsing] at hlbl
      rcases hlbl with h | h
      · cases h
      · injection h with hval
        have hj_eq : k + 1 - y = (k + 1) / 2 := by omega
        have hbot := hE3 (k + 1 - y) hj1 hjk (by omega)
        rw [hbot] at hsing
        cases hsing
  have hD3 : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      L k (t + k + 1 + j) = Label.bot ∨ L k (t + k + 1 + j) = Label.single j :=
    fun j hj1 hjk => L_after_top k (t + k + 1) j hD1 hj1 hjk
  have hD2 : ∀ j : ℕ, 1 ≤ j → j ≤ k → j % 2 = 1 →
      L k (t + k + 1 + j) = Label.single j := by
    intro j hj1 hjk hjodd
    have heq : t + k + 1 + j = (t + k + 1 + j - 1) + 1 := by omega
    rw [heq]
    apply L_eq_single_of_mem_iff
    intro y
    rw [mem_collectA_LHist_take]
    have hsub : t + k + 1 + j - 1 + 1 - j = t + k + 1 := by omega
    constructor
    · rintro ⟨hy1, hyk, _, hlbl⟩
      by_cases hy : y = j
      · exact hy
      · by_cases hlt : y < j
        · have hi1 : 1 ≤ j - y := by omega
          have hik : j - y ≤ k := by omega
          have hsub : t + k + 1 + j - 1 + 1 - y = t + k + 1 + (j - y) := by omega
          rw [hsub] at hlbl
          rcases hD3 (j - y) hi1 hik with hbot | hsing
          · rw [hbot] at hlbl
            rcases hlbl with h | h <;> cases h
          · rw [hsing] at hlbl
            rcases hlbl with h | h
            · cases h
            · injection h with hij
              omega
        · have hi1 : 1 ≤ k + 1 + j - y := by omega
          have hik : k + 1 + j - y ≤ k := by omega
          have hsub : t + k + 1 + j - 1 + 1 - y = t + (k + 1 + j - y) := by omega
          rw [hsub] at hlbl
          rcases hE2 (k + 1 + j - y) hi1 hik with hbot | hsing
          · rw [hbot] at hlbl
            rcases hlbl with h | h <;> cases h
          · rw [hsing] at hlbl
            rcases hlbl with h | h
            · cases h
            · injection h with hij
              omega
    · rintro rfl
      refine ⟨hj1, hjk, by omega, Or.inl ?_⟩
      rw [hsub]
      exact hD1
  have hD4 : L k (t + k + 1 + k + 1) = Label.single ((k + 1) / 2) := by
    have heq : t + k + 1 + k + 1 = (t + k + 1 + k) + 1 := by omega
    rw [heq]
    apply L_eq_single_of_mem_iff
    intro y
    rw [mem_collectA_LHist_take]
    constructor
    · rintro ⟨hy1, hyk, _, hlbl⟩
      have hi1 : 1 ≤ k + 1 - y := by omega
      have hik : k + 1 - y ≤ k := by omega
      have hsub : t + k + 1 + k + 1 - y = t + k + 1 + (k + 1 - y) := by omega
      rw [hsub] at hlbl
      rcases hD3 (k + 1 - y) hi1 hik with hbot | hsing
      · rw [hbot] at hlbl
        rcases hlbl with h | h <;> cases h
      · rw [hsing] at hlbl
        rcases hlbl with h | h
        · cases h
        · injection h with hij
          omega
    · rintro rfl
      refine ⟨by omega, by omega, by omega, Or.inr ?_⟩
      have hsub : t + k + 1 + k + 1 - (k + 1) / 2 = t + k + 1 + (k + 1) / 2 := by omega
      rw [hsub]
      exact hD2 ((k + 1) / 2) (by omega) (by omega) (by omega)
  exact ⟨hD1, hD2, hD3, hD4⟩

private lemma condDE_nat (k : ℕ) (hk5 : 5 ≤ k) (hk8 : k % 8 = 5) (q : ℕ) :
    CondD k (q * (2 * k + 3)) ∧ CondE k (q * (2 * k + 3) + k + 2) := by
  induction q with
  | zero =>
    have hD0 := condD_zero k hk5 hk8
    have hE0 := condE_of_condD k 0 hk5 hk8 hD0
    simpa using And.intro hD0 hE0
  | succ q ih =>
    have hD' := condD_of_condE k (q * (2 * k + 3) + k + 2) hk5 hk8 ih.2
    have hstep : (q + 1) * (2 * k + 3) = q * (2 * k + 3) + k + 2 + k + 1 := by ring
    rw [← hstep] at hD'
    exact ⟨hD', condE_of_condD k ((q + 1) * (2 * k + 3)) hk5 hk8 hD'⟩

private lemma W_mod8_5_iff (k : ℕ) (hk5 : 5 ≤ k) (hk8 : k % 8 = 5) (n : ℕ) :
    W k n = true ↔ n % (2 * k + 3) = 0 ∨ n % (2 * k + 3) = k + 2 := by
  let M : ℕ := 2 * k + 3
  let q : ℕ := n / M
  let r : ℕ := n % M
  have hdiv : n = q * M + r := by
    have h := Nat.div_add_mod n M
    rw [Nat.mul_comm] at h
    exact h.symm
  have hrlt : r < M := Nat.mod_lt n (by omega)
  rcases condDE_nat k hk5 hk8 q with ⟨hD, hE⟩
  have hW_iff : W k n = true ↔ L k n = Label.top := by
    unfold W
    simp
  rw [hW_iff]
  change L k n = Label.top ↔ r = 0 ∨ r = k + 2
  by_cases hr0 : r = 0
  · rw [hdiv, hr0, Nat.add_zero]
    exact ⟨fun _ => Or.inl rfl, fun _ => hD.1⟩
  · by_cases hrk : r ≤ k
    · have hnot : L k n ≠ Label.top := by
        rw [hdiv]
        rcases hD.2.2.1 r (by omega) hrk with hbot | hsing
        · rw [hbot]; intro h; cases h
        · rw [hsing]; intro h; cases h
      exact ⟨fun h => absurd h hnot, fun h => by omega⟩
    · by_cases hrk1 : r = k + 1
      · have hnot : L k n ≠ Label.top := by
          have heq : n = q * M + k + 1 := by omega
          rw [heq, hD.2.2.2]
          intro h; cases h
        exact ⟨fun h => absurd h hnot, fun h => by omega⟩
      · by_cases hrk2 : r = k + 2
        · have heq : n = q * M + k + 2 := by omega
          rw [heq]
          exact ⟨fun _ => Or.inr hrk2, fun _ => hE.1⟩
        · have hnot : L k n ≠ Label.top := by
            let j : ℕ := r - (k + 2)
            have heq : n = q * M + k + 2 + j := by omega
            rw [heq]
            rcases hE.2.1 j (by omega) (by omega) with hbot | hsing
            · rw [hbot]; intro h; cases h
            · rw [hsing]; intro h; cases h
          exact ⟨fun h => absurd h hnot, fun h => by omega⟩

private lemma W_mod8_5_periodic (k : ℕ) (hk5 : 5 ≤ k) (hk8 : k % 8 = 5) :
    IsPeriodFrom (W k) 0 (2 * k + 3) := by
  intro n _
  have hiff : W k (n + (2 * k + 3)) = true ↔ W k n = true := by
    rw [W_mod8_5_iff k hk5 hk8, W_mod8_5_iff k hk5 hk8, Nat.add_mod_right]
  cases h1 : W k (n + (2 * k + 3)) <;> cases h2 : W k n <;> simp_all

private lemma T0_mod8_5 (k : ℕ) (hk5 : 5 ≤ k) (hk8 : k % 8 = 5) :
    T0 k = 2 * k + 3 := by
  let M : ℕ := 2 * k + 3
  have hmem : M ∈ { t : ℕ | 0 < t ∧ ∃ p : ℕ, IsPeriodFrom (W k) p t } :=
    ⟨by omega, 0, W_mod8_5_periodic k hk5 hk8⟩
  have hle : T0 k ≤ M := Nat.sInf_le hmem
  rcases Nat.sInf_mem ⟨M, hmem⟩ with ⟨hdpos, p, hper⟩
  let d : ℕ := T0 k
  change 0 < d at hdpos
  change IsPeriodFrom (W k) p d at hper
  let s : ℕ := p * M
  have hps : p ≤ s := by
    calc
      p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * M := Nat.mul_le_mul_left p (by omega)
  have hs_mod : s % M = 0 := Nat.mul_mod_left p M
  have hWs : W k s = true := (W_mod8_5_iff k hk5 hk8 s).mpr (Or.inl hs_mod)
  have hWsd : W k (s + d) = true := by
    rw [hper s hps, hWs]
  have hsd_mod : (s + d) % M = d % M := by
    rw [Nat.add_mod, hs_mod, Nat.zero_add, Nat.mod_mod]
  have hd_cases : d % M = 0 ∨ d % M = k + 2 := by
    rw [← hsd_mod]
    exact (W_mod8_5_iff k hk5 hk8 (s + d)).mp hWsd
  have hsk_mod : (s + (k + 2)) % M = k + 2 := by
    rw [Nat.add_mod, hs_mod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hWsk : W k (s + (k + 2)) = true :=
    (W_mod8_5_iff k hk5 hk8 (s + (k + 2))).mpr (Or.inr hsk_mod)
  have hWskd : W k (s + (k + 2) + d) = true := by
    rw [hper (s + (k + 2)) (by omega), hWsk]
  have hskd_cases : (s + (k + 2) + d) % M = 0 ∨ (s + (k + 2) + d) % M = k + 2 :=
    (W_mod8_5_iff k hk5 hk8 (s + (k + 2) + d)).mp hWskd
  rcases hd_cases with hd0 | hdk2
  · have hge : M ≤ d := Nat.le_of_dvd hdpos (Nat.dvd_of_mod_eq_zero hd0)
    exact le_antisymm hle hge
  · have h1 : (s + (k + 2) + d) % M = 1 := by
      rw [Nat.add_assoc, Nat.add_mod, hs_mod, Nat.zero_add, Nat.mod_mod, Nat.add_mod, hdk2]
      have heq : (k + 2) % M = k + 2 := Nat.mod_eq_of_lt (by omega)
      rw [heq]
      have hsum : k + 2 + (k + 2) = 1 + M := by omega
      rw [hsum, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1] at hskd_cases
    omega

theorem L0002 : L0002.Stmt :=
  ⟨T0_one, T0_mod8_5⟩

end NimD
