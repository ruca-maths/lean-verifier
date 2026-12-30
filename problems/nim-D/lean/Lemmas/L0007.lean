import NimD.Defs
import NimD.Statements.L0007

set_option autoImplicit false

namespace NimD

open scoped Classical

/-! ### 2-adic valuation and odd part helpers -/

private def v2 (n : ℕ) : ℕ :=
  padicValNat 2 n

private def oddPart (n : ℕ) : ℕ :=
  n / 2 ^ v2 n

private lemma v2_and_oddPart_of_decomp {n e b : ℕ} (hb : b % 2 = 1) (hn : n = 2 ^ e * b) :
    v2 n = e ∧ oddPart n = b := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hb_pos : 0 < b := by omega
  have h2dvd : ¬ (2 ∣ b) := by omega
  have hvb : padicValNat 2 b = 0 := padicValNat.eq_zero_of_not_dvd h2dvd
  have hve : padicValNat 2 (2 ^ e) = e := padicValNat.prime_pow e
  have hv : v2 n = e := by
    simp only [v2, hn]
    rw [padicValNat.mul (pow_ne_zero e (by decide)) (Nat.ne_of_gt hb_pos), hve, hvb, add_zero]
  refine ⟨hv, ?_⟩
  simp only [oddPart]
  rw [hv, hn]
  exact Nat.mul_div_right b (Nat.pos_pow_of_pos e (show 0 < (2 : ℕ) by decide))

private lemma exists_two_pow_mul_odd (n : ℕ) (hn : 0 < n) :
    ∃ e b : ℕ, b % 2 = 1 ∧ n = 2 ^ e * b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n % 2 = 1
    · exact ⟨0, n, h, by simp⟩
    · have hpos : 0 < n / 2 := by omega
      have hlt : n / 2 < n := by omega
      rcases ih (n / 2) hlt hpos with ⟨e, b, hb, hEq⟩
      refine ⟨e + 1, b, hb, ?_⟩
      calc n = 2 * (n / 2) := by omega
        _ = 2 * (2 ^ e * b) := by rw [hEq]
        _ = 2 ^ (e + 1) * b := by ring

private lemma eq_two_pow_mul_oddPart {n : ℕ} (hn : 0 < n) :
    n = 2 ^ v2 n * oddPart n ∧ oddPart n % 2 = 1 := by
  rcases exists_two_pow_mul_odd n hn with ⟨e, b, hb, hEq⟩
  rcases v2_and_oddPart_of_decomp hb hEq with ⟨hv, ho⟩
  exact ⟨by rw [hv, ho]; exact hEq, by rw [ho]; exact hb⟩

private lemma v2_pow_two (e : ℕ) : v2 (2 ^ e) = e :=
  (v2_and_oddPart_of_decomp (n := 2 ^ e) (e := e) (b := 1) (by decide) (by simp)).1

private lemma v2_odd {n : ℕ} (h : n % 2 = 1) : v2 n = 0 :=
  (v2_and_oddPart_of_decomp (n := n) (e := 0) (b := n) h (by simp)).1

private lemma oddPart_odd {n : ℕ} (h : n % 2 = 1) : oddPart n = n :=
  (v2_and_oddPart_of_decomp (n := n) (e := 0) (b := n) h (by simp)).2

private lemma v2_two_mul {n : ℕ} (hn : 0 < n) : v2 (2 * n) = v2 n + 1 := by
  rcases eq_two_pow_mul_oddPart hn with ⟨hEq, hb⟩
  have h : 2 * n = 2 ^ (v2 n + 1) * oddPart n := by
    calc 2 * n = 2 * (2 ^ v2 n * oddPart n) := by rw [← hEq]
      _ = 2 ^ (v2 n + 1) * oddPart n := by ring
  exact (v2_and_oddPart_of_decomp hb h).1

private lemma oddPart_two_mul {n : ℕ} (hn : 0 < n) : oddPart (2 * n) = oddPart n := by
  rcases eq_two_pow_mul_oddPart hn with ⟨hEq, hb⟩
  have h : 2 * n = 2 ^ (v2 n + 1) * oddPart n := by
    calc 2 * n = 2 * (2 ^ v2 n * oddPart n) := by rw [← hEq]
      _ = 2 ^ (v2 n + 1) * oddPart n := by ring
  exact (v2_and_oddPart_of_decomp hb h).2

private lemma v2_two_pow_mul {e n : ℕ} (hn : 0 < n) : v2 (2 ^ e * n) = e + v2 n := by
  rcases eq_two_pow_mul_oddPart hn with ⟨hEq, hb⟩
  have h : 2 ^ e * n = 2 ^ (e + v2 n) * oddPart n := by
    calc 2 ^ e * n = 2 ^ e * (2 ^ v2 n * oddPart n) := by rw [← hEq]
      _ = 2 ^ (e + v2 n) * oddPart n := by rw [pow_add]; ring
  exact (v2_and_oddPart_of_decomp hb h).1

private lemma oddPart_two_pow_mul {e n : ℕ} (hn : 0 < n) : oddPart (2 ^ e * n) = oddPart n := by
  rcases eq_two_pow_mul_oddPart hn with ⟨hEq, hb⟩
  have h : 2 ^ e * n = 2 ^ (e + v2 n) * oddPart n := by
    calc 2 ^ e * n = 2 ^ e * (2 ^ v2 n * oddPart n) := by rw [← hEq]
      _ = 2 ^ (e + v2 n) * oddPart n := by rw [pow_add]; ring
  exact (v2_and_oddPart_of_decomp hb h).2

private lemma dvd_two_pow_iff_le_v2 {e n : ℕ} (hn : 0 < n) : 2 ^ e ∣ n ↔ e ≤ v2 n := by
  constructor
  · rintro ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra h0
      have : q = 0 := by omega
      subst this
      simp at hq
      omega
    rw [hq, v2_two_pow_mul hq_pos]
    omega
  · intro hle
    rcases eq_two_pow_mul_oddPart hn with ⟨hEq, _⟩
    refine ⟨2 ^ (v2 n - e) * oddPart n, ?_⟩
    calc n = 2 ^ v2 n * oddPart n := hEq
      _ = 2 ^ (e + (v2 n - e)) * oddPart n := by congr 2; omega
      _ = 2 ^ e * (2 ^ (v2 n - e) * oddPart n) := by rw [pow_add]; ring

private lemma v2_add_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : v2 b < v2 a) :
    v2 (a + b) = v2 b := by
  rcases eq_two_pow_mul_oddPart ha with ⟨hEqA, _⟩
  rcases eq_two_pow_mul_oddPart hb with ⟨hEqB, hOddB⟩
  set d := v2 a - v2 b
  have hd : 1 ≤ d := by omega
  have hsum : a + b = 2 ^ v2 b * (2 ^ d * oddPart a + oddPart b) := by
    calc a + b = 2 ^ v2 a * oddPart a + 2 ^ v2 b * oddPart b := by rw [← hEqA, ← hEqB]
      _ = 2 ^ (v2 b + d) * oddPart a + 2 ^ v2 b * oddPart b := by congr 3; omega
      _ = 2 ^ v2 b * (2 ^ d * oddPart a + oddPart b) := by rw [pow_add]; ring
  have hodd : (2 ^ d * oddPart a + oddPart b) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨q, hq⟩
    rw [hq, mul_assoc, Nat.mul_add_mod, hOddB]
  exact (v2_and_oddPart_of_decomp hodd hsum).1

private lemma v2_lt_of_lt_two_pow {a e : ℕ} (ha : 0 < a) (hlt : a < 2 ^ e) : v2 a < e := by
  by_contra hge
  push_neg at hge
  have hdvd : 2 ^ e ∣ a := (dvd_two_pow_iff_le_v2 ha).2 hge
  have hle : 2 ^ e ≤ a := Nat.le_of_dvd ha hdvd
  omega

private lemma v2_sub_eq_of_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    (hlt : v2 b < v2 a) : v2 (a - b) = v2 b := by
  have hsub : 0 < a - b := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have := v2_add_lt hb hsub h1
    rw [Nat.add_sub_of_le (le_of_lt hba)] at this
    omega
  · have := v2_add_lt hsub hb h2
    rw [Nat.sub_add_cancel (le_of_lt hba)] at this
    omega

/-! ### `collectA` / `LHist` infrastructure (CI-verified pattern from `L0004a2.lean`) -/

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

private lemma L_eq_single_iff_collectA (k n q : ℕ) :
    L k (n + 1) = Label.single q ↔
      ∀ y : ℕ, y ∈ collectA 1 ((LHist k n).take k) ↔ y = q := by
  rw [L_succ]
  unfold stepLabel
  constructor
  · intro h
    cases hcol : collectA 1 ((LHist k n).take k) with
    | nil =>
      rw [hcol] at h; cases h
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hcol] at h
        have haq : a = q := Label.single.inj h
        subst haq
        intro y
        simp
      | cons b rest' =>
        rw [hcol] at h; cases h
  · intro hmem
    have hcol : collectA 1 ((LHist k n).take k) = [q] :=
      eq_singleton_of_nodup_of_mem_iff _ q (collectA_nodup 1 _) hmem
    rw [hcol]

private lemma L_eq_top_iff_collectA (k n : ℕ) :
    L k (n + 1) = Label.top ↔ ∀ y : ℕ, y ∉ collectA 1 ((LHist k n).take k) := by
  rw [L_succ]
  unfold stepLabel
  constructor
  · intro h
    cases hcol : collectA 1 ((LHist k n).take k) with
    | nil => intro y; simp
    | cons a rest =>
      cases rest with
      | nil => rw [hcol] at h; cases h
      | cons b rest' => rw [hcol] at h; cases h
  · intro h
    rw [eq_nil_of_forall_not_mem _ h]

private lemma L_eq_top_iff (k n : ℕ) (hn : 1 ≤ n) :
    L k n = Label.top ↔
      ∀ y : ℕ, 1 ≤ y → y ≤ k → y ≤ n →
        ¬ (L k (n - y) = Label.top ∨ L k (n - y) = Label.single y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [L_eq_top_iff_collectA]
  constructor
  · intro h y h1 hyk hyn hlbl
    exact h y ((mem_collectA_LHist_take k m y).2 ⟨h1, hyk, hyn, hlbl⟩)
  · intro h y hmem
    rcases (mem_collectA_LHist_take k m y).1 hmem with ⟨h1, hyk, hyn, hlbl⟩
    exact h y h1 hyk hyn hlbl

private lemma L_eq_single_iff (k n y : ℕ) (hn : 1 ≤ n) :
    L k n = Label.single y ↔
      1 ≤ y ∧ y ≤ k ∧ y ≤ n ∧
      (L k (n - y) = Label.top ∨ L k (n - y) = Label.single y) ∧
      ∀ z : ℕ, 1 ≤ z → z ≤ k → z ≤ n →
        (L k (n - z) = Label.top ∨ L k (n - z) = Label.single z) → z = y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [L_eq_single_iff_collectA]
  constructor
  · intro h
    have hmem : y ∈ collectA 1 ((LHist k m).take k) := (h y).2 rfl
    rcases (mem_collectA_LHist_take k m y).1 hmem with ⟨h1, hyk, hyn, hlbl⟩
    refine ⟨h1, hyk, hyn, hlbl, ?_⟩
    intro z hz1 hzk hzn hzlbl
    exact (h z).1 ((mem_collectA_LHist_take k m z).2 ⟨hz1, hzk, hzn, hzlbl⟩)
  · rintro ⟨h1, hyk, hyn, hlbl, huniq⟩ z
    rw [mem_collectA_LHist_take]
    constructor
    · rintro ⟨hz1, hzk, hzn, hzlbl⟩
      exact huniq z hz1 hzk hzn hzlbl
    · rintro rfl
      exact ⟨h1, hyk, hyn, hlbl⟩

/-! ### S3, S4, S5: Local structure after a `top` position -/

private lemma S3_after_top (k n0 d : ℕ) (hd1 : 1 ≤ d) (hdk : d ≤ k)
    (htop : L k n0 = Label.top) :
    L k (n0 + d) = Label.single d ∨ L k (n0 + d) = Label.bot := by
  have hmem : d ∈ collectA 1 ((LHist k (n0 + d - 1)).take k) := by
    rw [mem_collectA_LHist_take]
    refine ⟨hd1, hdk, by omega, Or.inl ?_⟩
    have : n0 + d - 1 + 1 - d = n0 := by omega
    rw [this]; exact htop
  have hrew : L k (n0 + d) = stepLabel k (LHist k (n0 + d - 1)) := by
    have : n0 + d = (n0 + d - 1) + 1 := by omega
    rw [this, L_succ, Nat.add_sub_cancel]
  rw [hrew, stepLabel]
  cases hl : collectA 1 ((LHist k (n0 + d - 1)).take k) with
  | nil => rw [hl] at hmem; simp at hmem
  | cons a rest =>
    cases rest with
    | nil =>
      left
      rw [hl] at hmem
      simp only [List.mem_singleton] at hmem
      simp [hmem]
    | cons b rest' =>
      right; rfl

private lemma S3_ne_top {k n0 d : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k)
    (htop : L k n0 = Label.top) : L k (n0 + d) ≠ Label.top := by
  rcases S3_after_top k n0 d hd1 hdk htop with h | h <;> rw [h] <;> simp

private lemma S3_single_eq {k n0 d y : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k)
    (htop : L k n0 = Label.top) (hs : L k (n0 + d) = Label.single y) : y = d := by
  rcases S3_after_top k n0 d hd1 hdk htop with h | h
  · rw [h] at hs; injection hs with h'; exact h'.symm
  · rw [h] at hs; cases hs

private lemma S4_bot_next_top {k m n0 : ℕ} (hm : 2 ≤ m) (hk : k = 2 * m - 1)
    (htop : L k n0 = Label.top) (hbot : L k (n0 + m) = Label.bot) :
    L k (n0 + k + 1) = Label.top := by
  rw [L_eq_top_iff k (n0 + k + 1) (by omega)]
  intro y hy1 hyk _ hlbl
  set d := k + 1 - y
  have hd1 : 1 ≤ d := by omega
  have hdk : d ≤ k := by omega
  have hsub : n0 + k + 1 - y = n0 + d := by omega
  rw [hsub] at hlbl
  rcases hlbl with ht | hs
  · exact S3_ne_top hd1 hdk htop ht
  · have hy_eq : y = d := S3_single_eq hd1 hdk htop hs
    have hym : y = m := by omega
    have hdm : d = m := by omega
    rw [hdm, hym, hbot] at hs
    cases hs

private lemma S5_single_next_top {k m n0 : ℕ} (hm : 2 ≤ m) (hk : k = 2 * m - 1)
    (htop : L k n0 = Label.top) (hs : L k (n0 + m) = Label.single m) :
    L k (n0 + k + 1) = Label.single m ∧ L k (n0 + k + 2) = Label.top := by
  have h1 : L k (n0 + k + 1) = Label.single m := by
    rw [L_eq_single_iff k (n0 + k + 1) m (by omega)]
    refine ⟨by omega, by omega, by omega, Or.inr ?_, ?_⟩
    · have : n0 + k + 1 - m = n0 + m := by omega
      rw [this]; exact hs
    · intro z hz1 hzk _ hzlbl
      set d := k + 1 - z
      have hd1 : 1 ≤ d := by omega
      have hdk : d ≤ k := by omega
      have hsub : n0 + k + 1 - z = n0 + d := by omega
      rw [hsub] at hzlbl
      rcases hzlbl with ht | hsz
      · exact absurd ht (S3_ne_top hd1 hdk htop)
      · have hz_eq : z = d := S3_single_eq hd1 hdk htop hsz
        omega
  refine ⟨h1, ?_⟩
  rw [L_eq_top_iff k (n0 + k + 2) (by omega)]
  intro y hy1 hyk _ hlbl
  by_cases hy_one : y = 1
  · subst hy_one
    have hsub : n0 + k + 2 - 1 = n0 + k + 1 := by omega
    rw [hsub, h1] at hlbl
    rcases hlbl with ht | hs'
    · cases ht
    · injection hs' with hm1; omega
  · set d := k + 2 - y
    have hd1 : 1 ≤ d := by omega
    have hdk : d ≤ k := by omega
    have hsub : n0 + k + 2 - y = n0 + d := by omega
    rw [hsub] at hlbl
    rcases hlbl with ht | hsy
    · exact S3_ne_top hd1 hdk htop ht
    · have hy_eq : y = d := S3_single_eq hd1 hdk htop hsy
      omega

/-! ### S6: Sequence `p`, gap `g`, state `S` -/

private noncomputable def pSeq (k m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if L k (pSeq k m t + m) = Label.single m
             then pSeq k m t + k + 2
             else pSeq k m t + k + 1

private noncomputable def gSeq (k m t : ℕ) : ℕ :=
  pSeq k m (t + 1) - pSeq k m t

private noncomputable def SSeq (k m t j : ℕ) : Bool :=
  decide (L k (pSeq k m t + j) = Label.single j)

private lemma pSeq_strictMono (k m : ℕ) : StrictMono (pSeq k m) := by
  refine strictMono_nat_of_lt_succ ?_
  intro t
  simp only [pSeq]
  split_ifs <;> omega

private lemma pSeq_ge_id (k m t : ℕ) : t ≤ pSeq k m t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have hlt : pSeq k m t < pSeq k m (t + 1) := pSeq_strictMono k m (Nat.lt_succ_self t)
    omega

private lemma pSeq_top (k m t : ℕ) (hm : 2 ≤ m) (hk : k = 2 * m - 1) :
    L k (pSeq k m t) = Label.top := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pSeq]
    split_ifs with h
    · exact (S5_single_next_top hm hk ih h).2
    · have hbot : L k (pSeq k m t + m) = Label.bot := by
        rcases S3_after_top k (pSeq k m t) m (by omega) (by omega) ih with hs | hb
        · exact absurd hs h
        · exact hb
      exact S4_bot_next_top hm hk ih hbot

private lemma W_eq_true_iff_exists_pSeq (k m n : ℕ) (hm : 2 ≤ m) (hk : k = 2 * m - 1) :
    W k n = true ↔ ∃ t : ℕ, n = pSeq k m t := by
  constructor
  · intro hw
    have htop : L k n = Label.top := by
      simpa [W] using hw
    have hex : ∃ t : ℕ, n < pSeq k m t :=
      ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (pSeq_ge_id k m (n + 1))⟩
    let s := Nat.find hex
    have hs_gt : n < pSeq k m s := Nat.find_spec hex
    have hs_pos : 0 < s := by
      by_contra h0
      have : s = 0 := by omega
      rw [this] at hs_gt
      simp [pSeq] at hs_gt
    let t := s - 1
    have ht_le : pSeq k m t ≤ n := by
      have hmin := Nat.find_min hex (by omega : t < s)
      omega
    have ht_lt : n < pSeq k m (t + 1) := by
      have : t + 1 = s := by omega
      rw [this]; exact hs_gt
    by_cases heq : n = pSeq k m t
    · exact ⟨t, heq⟩
    · set d := n - pSeq k m t
      have hd1 : 1 ≤ d := by omega
      have hn_eq : n = pSeq k m t + d := by omega
      by_cases hdk : d ≤ k
      · rw [hn_eq] at htop
        exact absurd htop (S3_ne_top hd1 hdk (pSeq_top k m t hm hk))
      · have hstep : pSeq k m (t + 1) = if L k (pSeq k m t + m) = Label.single m
            then pSeq k m t + k + 2 else pSeq k m t + k + 1 := rfl
        split_ifs at hstep with hs
        · have hd_eq : d = k + 1 := by omega
          have hsm : L k (pSeq k m t + k + 1) = Label.single m :=
            (S5_single_next_top hm hk (pSeq_top k m t hm hk) hs).1
          rw [hn_eq, hd_eq, ← Nat.add_assoc, hsm] at htop
          cases htop
        · omega
  · rintro ⟨t, rfl⟩
    simp [W, pSeq_top k m t hm hk]

private lemma gSeq_of_false {k m t : ℕ} (h : SSeq k m t m = false) :
    gSeq k m t = k + 1 ∧ pSeq k m (t + 1) = pSeq k m t + k + 1 := by
  have hne : L k (pSeq k m t + m) ≠ Label.single m := by
    simpa [SSeq] using h
  have hnext : pSeq k m (t + 1) = pSeq k m t + k + 1 := by
    simp [pSeq, hne]
  exact ⟨by simp [gSeq, hnext]; omega, hnext⟩

private lemma gSeq_of_true {k m t : ℕ} (h : SSeq k m t m = true) :
    gSeq k m t = k + 2 ∧ pSeq k m (t + 1) = pSeq k m t + k + 2 := by
  have heq : L k (pSeq k m t + m) = Label.single m := by
    simpa [SSeq] using h
  have hnext : pSeq k m (t + 1) = pSeq k m t + k + 2 := by
    simp [pSeq, heq]
  exact ⟨by simp [gSeq, hnext]; omega, hnext⟩

/-! ### S7: Initial state `S_0` -/

private lemma S0_eq_v2_even {k m : ℕ} (hm : 2 ≤ m) (hk : k = 2 * m - 1)
    {u : ℕ} (hu1 : 1 ≤ u) (huk : u ≤ k) :
    SSeq k m 0 u = decide (v2 u % 2 = 0) := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    have h0top : L k 0 = Label.top := rfl
    have hiff : L k u = Label.single u ↔
        ∀ y : ℕ, 1 ≤ y → y < u → L k (u - y) ≠ Label.single y := by
      rw [L_eq_single_iff k u u (by omega)]
      constructor
      · rintro ⟨_, _, _, _, huniq⟩ y hy1 hyu hs
        have hsub : u - y = 0 + (u - y) := by omega
        rw [hsub] at hs
        have hy_eq := S3_single_eq (by omega) (by omega) h0top hs
        have : y = u := huniq y hy1 (by omega) (by omega) (Or.inr (by rwa [hsub]))
        omega
      · intro h
        refine ⟨hu1, huk, le_rfl, Or.inl (by simp; exact h0top), ?_⟩
        intro z hz1 _ hzu hzlbl
        by_cases heq : z = u
        · exact heq
        · rcases hzlbl with ht | hs
          · have hsub : u - z = 0 + (u - z) := by omega
            rw [hsub] at ht
            exact absurd ht (S3_ne_top (by omega) (by omega) h0top)
          · exact absurd hs (h z hz1 (by omega))
    by_cases hodd : u % 2 = 1
    · have hv0 : v2 u = 0 := v2_odd hodd
      have hl : L k u = Label.single u := by
        rw [hiff]
        intro y hy1 hyu hs
        have hsub : u - y = 0 + (u - y) := by omega
        rw [hsub] at hs
        have hy_eq := S3_single_eq (by omega) (by omega) h0top hs
        omega
      simp [SSeq, pSeq, hl, hv0]
    · set j := u / 2
      have hj1 : 1 ≤ j := by omega
      have hju : j < u := by omega
      have huj : u = 2 * j := by omega
      have hih : SSeq k m 0 j = decide (v2 j % 2 = 0) := ih j hju hj1 (by omega)
      have hv_eq : v2 u = v2 j + 1 := by rw [huj]; exact v2_two_mul (by omega)
      have hs_iff : L k u = Label.single u ↔ L k j ≠ Label.single j := by
        rw [hiff]
        constructor
        · intro h hs
          have hsub : u - j = j := by omega
          exact h j hj1 hju (by rw [hsub]; exact hs)
        · intro hnot y hy1 hyu hs
          have hsub : u - y = 0 + (u - y) := by omega
          rw [hsub] at hs
          have hy_eq := S3_single_eq (by omega) (by omega) h0top hs
          have hyj : y = j := by omega
          rw [hyj] at hs hsub
          rw [← hsub] at hs
          have : u - j = j := by omega
          rw [this] at hs
          exact hnot hs
      simp only [SSeq, pSeq, zero_add] at hih ⊢
      rw [hv_eq]
      by_cases hj : L k j = Label.single j
      · have hne : L k u ≠ Label.single u := fun hu => (hs_iff.1 hu) hj
        simp [hj] at hih
        have hvj : v2 j % 2 = 0 := hih
        simp [hne]
        omega
      · have hu : L k u = Label.single u := hs_iff.2 hj
        simp [hj] at hih
        have hvj : v2 j % 2 ≠ 0 := by omega
        simp [hu]
        omega

/-! ### S8 & S9: Transition recurrences `F_E` and `F_D` -/

private lemma S8_FE {k m t u : ℕ} (hm : 2 ≤ m) (hk : k = 2 * m - 1)
    (hfalse : SSeq k m t m = false) (hu1 : 1 ≤ u) (huk : u ≤ k) :
    SSeq k m (t + 1) u =
      if u % 2 = 1 then true
      else (!SSeq k m (t + 1) (u / 2)) && (!SSeq k m t (m + u / 2)) := by
  have hp_t : L k (pSeq k m t) = Label.top := pSeq_top k m t hm hk
  have hp_t1 : L k (pSeq k m (t + 1)) = Label.top := pSeq_top k m (t + 1) hm hk
  have hp_eq : pSeq k m (t + 1) = pSeq k m t + 2 * m := by
    have := (gSeq_of_false hfalse).2; omega
  have hiff : L k (pSeq k m (t + 1) + u) = Label.single u ↔
      ∀ y : ℕ, 1 ≤ y → y ≤ k → y ≠ u →
        L k (pSeq k m (t + 1) + u - y) ≠ Label.single y := by
    rw [L_eq_single_iff k (pSeq k m (t + 1) + u) u (by omega)]
    constructor
    · rintro ⟨_, _, _, _, huniq⟩ y hy1 hyk hne hs
      have hyle : y ≤ pSeq k m (t + 1) + u := by omega
      exact hne (huniq y hy1 hyk hyle (Or.inr hs))
    · intro h
      refine ⟨hu1, huk, by omega, Or.inl (by simp; exact hp_t1), ?_⟩
      intro z hz1 hzk _ hzlbl
      by_cases heq : z = u
      · exact heq
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · set d := u - z
          have hsub : pSeq k m (t + 1) + u - z = pSeq k m (t + 1) + d := by omega
          rw [hsub] at hzlbl
          rcases hzlbl with ht | hs
          · exact absurd ht (S3_ne_top (by omega) (by omega) hp_t1)
          · exact absurd (by rwa [hsub]) (h z hz1 hzk heq)
        · set d := 2 * m + u - z
          have hsub : pSeq k m (t + 1) + u - z = pSeq k m t + d := by omega
          rw [hsub] at hzlbl
          rcases hzlbl with ht | hs
          · exact absurd ht (S3_ne_top (by omega) (by omega) hp_t)
          · exact absurd (by rwa [hsub]) (h z hz1 hzk heq)
  by_cases hodd : u % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hl : L k (pSeq k m (t + 1) + u) = Label.single u := by
      rw [hiff]
      intro y hy1 hyk hne hs
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · set d := u - y
        have hsub : pSeq k m (t + 1) + u - y = pSeq k m (t + 1) + d := by omega
        rw [hsub] at hs
        have := S3_single_eq (by omega) (by omega) hp_t1 hs
        omega
      · set d := 2 * m + u - y
        have hsub : pSeq k m (t + 1) + u - y = pSeq k m t + d := by omega
        rw [hsub] at hs
        have := S3_single_eq (by omega) (by omega) hp_t hs
        omega
    simp [SSeq, hl]
  · simp only [hodd, ↓reduceIte]
    set j := u / 2
    have huj : u = 2 * j := by omega
    have hj1 : 1 ≤ j := by omega
    have hjm : j < m := by omega
    have hiff_even : L k (pSeq k m (t + 1) + u) = Label.single u ↔
        L k (pSeq k m (t + 1) + j) ≠ Label.single j ∧
        L k (pSeq k m t + (m + j)) ≠ Label.single (m + j) := by
      rw [hiff]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · intro hs
          have hsub : pSeq k m (t + 1) + u - j = pSeq k m (t + 1) + j := by omega
          exact h j hj1 (by omega) (by omega) (by rw [hsub]; exact hs)
        · intro hs
          have hsub : pSeq k m (t + 1) + u - (m + j) = pSeq k m t + (m + j) := by omega
          exact h (m + j) (by omega) (by omega) (by omega) (by rw [hsub]; exact hs)
      · rintro ⟨h1, h2⟩ y hy1 hyk hne hs
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · set d := u - y
          have hsub : pSeq k m (t + 1) + u - y = pSeq k m (t + 1) + d := by omega
          rw [hsub] at hs
          have hy_eq := S3_single_eq (by omega) (by omega) hp_t1 hs
          have hyj : y = j := by omega
          have hdj : d = j := by omega
          rw [hdj, hyj] at hs
          exact h1 hs
        · set d := 2 * m + u - y
          have hsub : pSeq k m (t + 1) + u - y = pSeq k m t + d := by omega
          rw [hsub] at hs
          have hy_eq := S3_single_eq (by omega) (by omega) hp_t hs
          have hymj : y = m + j := by omega
          have hdmj : d = m + j := by omega
          rw [hdmj, hymj] at hs
          exact h2 hs
    simp only [SSeq]
    by_cases h1 : L k (pSeq k m (t + 1) + j) = Label.single j <;>
    by_cases h2 : L k (pSeq k m t + (m + j)) = Label.single (m + j)
    · have : L k (pSeq k m (t + 1) + u) ≠ Label.single u := fun hu => (hiff_even.1 hu).1 h1
      simp [h1, h2, this]
    · have : L k (pSeq k m (t + 1) + u) ≠ Label.single u := fun hu => (hiff_even.1 hu).1 h1
      simp [h1, h2, this]
    · have : L k (pSeq k m (t + 1) + u) ≠ Label.single u := fun hu => (hiff_even.1 hu).2 h2
      simp [h1, h2, this]
    · have : L k (pSeq k m (t + 1) + u) = Label.single u := hiff_even.2 ⟨h1, h2⟩
      simp [h1, h2, this]

private lemma S9_FD {k m t u : ℕ} (hm : 2 ≤ m) (hk : k = 2 * m - 1)
    (htrue : SSeq k m t m = true) (hu1 : 1 ≤ u) (huk : u ≤ k) :
    SSeq k m (t + 1) u =
      if u = m - 1 then false
      else if u = k then true
      else if u % 2 = 0 then !SSeq k m (t + 1) (u / 2)
      else !SSeq k m t (m + (u + 1) / 2) := by
  have hp_t : L k (pSeq k m t) = Label.top := pSeq_top k m t hm hk
  have hp_t1 : L k (pSeq k m (t + 1)) = Label.top := pSeq_top k m (t + 1) hm hk
  have hp_eq : pSeq k m (t + 1) = pSeq k m t + 2 * m + 1 := by
    have := (gSeq_of_true htrue).2; omega
  have hsm_t : L k (pSeq k m t + m) = Label.single m := by
    simpa [SSeq] using htrue
  have hmid : L k (pSeq k m t + 2 * m) = Label.single m := by
    have h1 := (S5_single_next_top hm hk hp_t hsm_t).1
    have : pSeq k m t + 2 * m = pSeq k m t + k + 1 := by omega
    rw [this]; exact h1
  have hiff : L k (pSeq k m (t + 1) + u) = Label.single u ↔
      ∀ y : ℕ, 1 ≤ y → y ≤ k → y ≠ u →
        L k (pSeq k m (t + 1) + u - y) ≠ Label.single y := by
    rw [L_eq_single_iff k (pSeq k m (t + 1) + u) u (by omega)]
    constructor
    · rintro ⟨_, _, _, _, huniq⟩ y hy1 hyk hne hs
      exact hne (huniq y hy1 hyk (by omega) (Or.inr hs))
    · intro h
      refine ⟨hu1, huk, by omega, Or.inl (by simp; exact hp_t1), ?_⟩
      intro z hz1 hzk _ hzlbl
      by_cases heq : z = u
      · exact heq
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · set d := u - z
          have hsub : pSeq k m (t + 1) + u - z = pSeq k m (t + 1) + d := by omega
          rw [hsub] at hzlbl
          rcases hzlbl with ht | hs
          · exact absurd ht (S3_ne_top (by omega) (by omega) hp_t1)
          · exact absurd (by rwa [hsub]) (h z hz1 hzk heq)
        · by_cases hzu1 : z = u + 1
          · have hsub : pSeq k m (t + 1) + u - z = pSeq k m t + 2 * m := by omega
            rw [hsub, hmid] at hzlbl
            rcases hzlbl with ht | hs
            · cases ht
            · exact absurd (by rwa [hsub, hmid]) (h z hz1 hzk heq)
          · set d := 2 * m + 1 + u - z
            have hsub : pSeq k m (t + 1) + u - z = pSeq k m t + d := by omega
            rw [hsub] at hzlbl
            rcases hzlbl with ht | hs
            · exact absurd ht (S3_ne_top (by omega) (by omega) hp_t)
            · exact absurd (by rwa [hsub]) (h z hz1 hzk heq)
  by_cases hum : u = m - 1
  · subst hum
    simp only [↓reduceIte, SSeq, decide_eq_false_iff_not]
    intro hu
    have := (hiff.1 hu) m (by omega) (by omega) (by omega)
    have hsub : pSeq k m (t + 1) + (m - 1) - m = pSeq k m t + 2 * m := by omega
    rw [hsub] at this
    exact this hmid
  · simp only [hum, ↓reduceIte]
    by_cases huk_eq : u = k
    · rw [huk_eq] at hiff
      simp only [huk_eq, eq_self, ↓reduceIte, SSeq, decide_eq_true_iff]
      rw [hiff]
      intro y hy1 hyk hne hs
      have hlt : y < k := by omega
      set d := k - y
      have hsub : pSeq k m (t + 1) + k - y = pSeq k m (t + 1) + d := by omega
      rw [hsub] at hs
      have := S3_single_eq (by omega) (by omega) hp_t1 hs
      omega
    · simp only [huk_eq, ↓reduceIte]
      by_cases heven : u % 2 = 0
      · simp only [heven, ↓reduceIte]
        set j := u / 2
        have hj1 : 1 ≤ j := by omega
        have huj : u = 2 * j := by omega
        have hiff_e : L k (pSeq k m (t + 1) + u) = Label.single u ↔
            L k (pSeq k m (t + 1) + j) ≠ Label.single j := by
          rw [hiff]
          constructor
          · intro h hs
            have hsub : pSeq k m (t + 1) + u - j = pSeq k m (t + 1) + j := by omega
            exact h j hj1 (by omega) (by omega) (by rw [hsub]; exact hs)
          · intro hnot y hy1 hyk hne hs
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · set d := u - y
              have hsub : pSeq k m (t + 1) + u - y = pSeq k m (t + 1) + d := by omega
              rw [hsub] at hs
              have hy_eq := S3_single_eq (by omega) (by omega) hp_t1 hs
              have hyj : y = j := by omega
              have hdj : d = j := by omega
              rw [hdj, hyj] at hs
              exact hnot hs
            · by_cases hyu1 : y = u + 1
              · have hsub : pSeq k m (t + 1) + u - y = pSeq k m t + 2 * m := by omega
                rw [hsub, hmid] at hs
                injection hs with hmy
                omega
              · set d := 2 * m + 1 + u - y
                have hsub : pSeq k m (t + 1) + u - y = pSeq k m t + d := by omega
                rw [hsub] at hs
                have hy_eq := S3_single_eq (by omega) (by omega) hp_t hs
                omega
        simp only [SSeq]
        by_cases hj : L k (pSeq k m (t + 1) + j) = Label.single j
        · have : L k (pSeq k m (t + 1) + u) ≠ Label.single u := fun hu => (hiff_e.1 hu) hj
          simp [hj, this]
        · have : L k (pSeq k m (t + 1) + u) = Label.single u := hiff_e.2 hj
          simp [hj, this]
      · simp only [heven, ↓reduceIte]
        set q := m + (u + 1) / 2
        have hqk : q ≤ k := by omega
        have hiff_o : L k (pSeq k m (t + 1) + u) = Label.single u ↔
            L k (pSeq k m t + q) ≠ Label.single q := by
          rw [hiff]
          constructor
          · intro h hs
            have hsub : pSeq k m (t + 1) + u - q = pSeq k m t + q := by omega
            exact h q (by omega) hqk (by omega) (by rw [hsub]; exact hs)
          · intro hnot y hy1 hyk hne hs
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · set d := u - y
              have hsub : pSeq k m (t + 1) + u - y = pSeq k m (t + 1) + d := by omega
              rw [hsub] at hs
              have := S3_single_eq (by omega) (by omega) hp_t1 hs
              omega
            · by_cases hyu1 : y = u + 1
              · have hsub : pSeq k m (t + 1) + u - y = pSeq k m t + 2 * m := by omega
                rw [hsub, hmid] at hs
                injection hs with hmy
                omega
              · set d := 2 * m + 1 + u - y
                have hsub : pSeq k m (t + 1) + u - y = pSeq k m t + d := by omega
                rw [hsub] at hs
                have hy_eq := S3_single_eq (by omega) (by omega) hp_t hs
                have hyq : y = q := by omega
                have hdq : d = q := by omega
                rw [hdq, hyq] at hs
                exact hnot hs
        simp only [SSeq]
        by_cases hq : L k (pSeq k m t + q) = Label.single q
        · have : L k (pSeq k m (t + 1) + u) ≠ Label.single u := fun hu => (hiff_o.1 hu) hq
          simp [hq, this]
        · have : L k (pSeq k m (t + 1) + u) = Label.single u := hiff_o.2 hq
          simp [hq, this]

/-! ### S10–S17: Error sets `P_t`, `H_t`, condition `E_t`, and periodicity of `S` -/

private def sVal (t : ℕ) : ℕ := 4 ^ (t - 1)

private lemma sVal_eq_two_pow (t : ℕ) (ht : 1 ≤ t) : sVal t = 2 ^ (2 * t - 2) := by
  simp only [sVal]
  have h4 : (4 : ℕ) = 2 ^ 2 := by decide
  rw [h4, ← pow_mul]
  congr 1
  omega

private def PPred (t u : ℕ) : Prop :=
  sVal t ∣ u ∧ v2 (oddPart (u / sVal t) + 1) % 2 = 1

private def HPred (k m t u : ℕ) : Prop :=
  SSeq k m t u ≠ SSeq k m 0 u

private def ECond (k m t : ℕ) : Prop :=
  ∀ u : ℕ, 1 ≤ u → u ≤ k →
    if t = 1 then
      HPred k m 1 u ↔ (PPred 1 u ↔ (u ≠ m - 1 ∧ u ≠ k - 1 ∧ u ≠ k))
    else if t = 2 then
      HPred k m 2 u ↔ PPred 2 u
    else
      HPred k m t u ↔ (PPred t u ∧ u ≠ 2 * m - sVal t)

private lemma PPred_two_mul {t j : ℕ} (ht : 1 ≤ t) (hj : 0 < j) (hdvd : sVal t ∣ j) :
    PPred t (2 * j) ↔ PPred t j := by
  have hs_pos : 0 < sVal t := Nat.pos_pow_of_pos _ (by decide)
  have hdvd2 : sVal t ∣ 2 * j := dvd_mul_of_dvd_right hdvd 2
  have hdiv : 2 * j / sVal t = 2 * (j / sVal t) := by
    rcases hdvd with ⟨q, hq⟩
    rw [hq, show 2 * (sVal t * q) = sVal t * (2 * q) by ring]
    rw [Nat.mul_div_right _ hs_pos, Nat.mul_div_right _ hs_pos]
  have hq_pos : 0 < j / sVal t := Nat.div_pos (Nat.le_of_dvd hj hdvd) hs_pos
  simp only [PPred, hdvd, hdvd2, true_and, hdiv, oddPart_two_mul hq_pos]

private lemma two_pow_odd_eq_two_mul (ℓ : ℕ) : 2 ^ (2 * ℓ + 1) = 2 * 2 ^ (2 * ℓ) := by
  rw [pow_succ]
  ring

private lemma S11_S0_m_true {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    SSeq (2 ^ (2 * ℓ + 1) - 1) (2 ^ (2 * ℓ)) 0 (2 ^ (2 * ℓ)) = true := by
  set m := 2 ^ (2 * ℓ)
  set k := 2 * m - 1
  have hm : 2 ≤ m := by
    have : 2 ^ 2 ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hk_eq : 2 ^ (2 * ℓ + 1) - 1 = k := by
    simp only [k, m, two_pow_odd_eq_two_mul]
  rw [hk_eq, S0_eq_v2_even hm rfl (by omega) (by omega)]
  simp [m, v2_pow_two]

private lemma S12_E1 {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    let m := 2 ^ (2 * ℓ)
    let k := 2 * m - 1
    ECond k m 1 := by
  intro m k u hu1 huk
  have hm4 : 16 ≤ m := by
    have : 2 ^ 4 ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hm : 2 ≤ m := by omega
  have hm_even : m % 2 = 0 := by
    have : 2 ∣ 2 ^ (2 * ℓ) := dvd_pow_self 2 (by omega)
    omega
  have h0m : SSeq k m 0 m = true := by
    rw [S0_eq_v2_even hm rfl (by omega) (by omega)]
    simp [m, v2_pow_two]
  have hs1 : sVal 1 = 1 := rfl
  simp only [↓reduceIte]
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    have hS0_u : SSeq k m 0 u = decide (v2 u % 2 = 0) := S0_eq_v2_even hm rfl hu1 huk
    have hS1_u := S9_FD (t := 0) hm rfl h0m hu1 huk
    by_cases hum : u = m - 1
    · subst hum
      have hodd : (m - 1) % 2 = 1 := by omega
      have hP : ¬ PPred 1 (m - 1) := by
        simp [PPred, hs1, oddPart_odd hodd, show m - 1 + 1 = m by omega, m, v2_pow_two]
      have hH : HPred k m 1 (m - 1) := by
        simp [HPred, hS1_u, hS0_u, v2_odd hodd]
      simp [hH, hP]
    · by_cases huk_eq : u = k
      · subst huk_eq
        have hodd : k % 2 = 1 := by omega
        have hkp1 : k + 1 = 2 ^ (2 * ℓ + 1) := by
          have := two_pow_odd_eq_two_mul ℓ
          omega
        have hP : PPred 1 k := by
          simp [PPred, hs1, oddPart_odd hodd, hkp1, v2_pow_two]
          omega
        have hH : ¬ HPred k m 1 k := by
          simp [HPred, hS1_u, hum, hS0_u, v2_odd hodd]
        simp [hH, hP]
      · by_cases hodd : u % 2 = 1
        · have hS0_t : SSeq k m 0 u = true := by simp [hS0_u, v2_odd hodd]
          set q := (u + 1) / 2
          have hq_pos : 0 < q := by omega
          have hq_lt_m : q < m := by omega
          have hmq_le : m + q ≤ k := by omega
          have hS0_mq : SSeq k m 0 (m + q) = decide (v2 (m + q) % 2 = 0) :=
            S0_eq_v2_even hm rfl (by omega) hmq_le
          have hvmq : v2 (m + q) = v2 q :=
            v2_add_lt (by omega) hq_pos (by
              have : v2 q < 2 * ℓ := v2_lt_of_lt_two_pow hq_pos hq_lt_m
              simp [m, v2_pow_two]; exact this)
          have hvu1 : v2 (u + 1) = v2 q + 1 := by
            have : u + 1 = 2 * q := by omega
            rw [this, v2_two_mul hq_pos]
          have hH_iff : HPred k m 1 u ↔ v2 (u + 1) % 2 = 1 := by
            simp only [HPred, hS1_u, hum, huk_eq, show ¬ u % 2 = 0 by omega, ↓reduceIte,
              hS0_t, hS0_mq, hvmq, hvu1]
            cases hbool : decide (v2 q % 2 = 0) <;> simp at hbool ⊢ <;> omega
          have hP_iff : PPred 1 u ↔ v2 (u + 1) % 2 = 1 := by
            simp [PPred, hs1, oddPart_odd hodd]
          have hne_k1 : u ≠ k - 1 := by omega
          simp [hH_iff, hP_iff, hum, hne_k1, huk_eq]
        · set j := u / 2
          have hj1 : 1 ≤ j := by omega
          have hju : j < u := by omega
          have huj : u = 2 * j := by omega
          have hS0_j : SSeq k m 0 j = decide (v2 j % 2 = 0) := S0_eq_v2_even hm rfl hj1 (by omega)
          have hS0_eq : SSeq k m 0 u = !SSeq k m 0 j := by
            rw [hS0_u, hS0_j, huj, v2_two_mul (by omega)]
            cases hbool : decide (v2 j % 2 = 0) <;> simp at hbool ⊢ <;> omega
          have hS1_eq : SSeq k m 1 u = !SSeq k m 1 j := by
            simp [hS1_u, hum, huk_eq, show u % 2 = 0 by omega, j]
          have hH_eq : HPred k m 1 u ↔ HPred k m 1 j := by
            simp only [HPred, hS1_eq, hS0_eq]
            cases SSeq k m 1 j <;> cases SSeq k m 0 j <;> simp
          have hP_eq : PPred 1 u ↔ PPred 1 j := by
            rw [huj]
            exact PPred_two_mul (by decide) (by omega) (by simp [hs1])
          have hih := ih j hju hj1 (by omega)
          by_cases hjm : j = m - 1
          · have huk1 : u = k - 1 := by omega
            have hodd_j : j % 2 = 1 := by omega
            have hP_j : ¬ PPred 1 j := by
              simp [PPred, hs1, oddPart_odd hodd_j, show j + 1 = m by omega, m, v2_pow_two]
            have hH_j : HPred k m 1 j := by
              have : SSeq k m 1 j = false := by
                have hFDj := S9_FD (t := 0) hm rfl h0m hj1 (by omega)
                change SSeq (2 * m - 1) m (0 + 1) j = false
                rw [hFDj]
                simp [hjm]
              simp [HPred, this, hS0_j, v2_odd hodd_j]
            rw [hH_eq, hP_eq]
            simp [hH_j, hP_j, huk1]
          · have hne_k1 : u ≠ k - 1 := by omega
            have hne_j_k1 : j ≠ k - 1 := by omega
            have hne_j_k : j ≠ k := by omega
            simp [hH_eq, hP_eq, hih, hum, hne_k1, huk_eq, hjm, hne_j_k1, hne_j_k]

private lemma S13_m_false {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (ht1 : 1 ≤ t) (htℓ : t ≤ ℓ)
    (hE : ECond (2 ^ (2 * ℓ + 1) - 1) (2 ^ (2 * ℓ)) t) :
    SSeq (2 ^ (2 * ℓ + 1) - 1) (2 ^ (2 * ℓ)) t (2 ^ (2 * ℓ)) = false := by
  set m := 2 ^ (2 * ℓ)
  set k := 2 * m - 1
  have hk_eq : 2 ^ (2 * ℓ + 1) - 1 = k := by
    simp only [k, m, two_pow_odd_eq_two_mul]
  rw [hk_eq] at hE ⊢
  have hm4 : 16 ≤ m := by
    have : 2 ^ 4 ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hm : 2 ≤ m := by omega
  have hS0_m : SSeq k m 0 m = true := by
    rw [S0_eq_v2_even hm rfl (by omega) (by omega)]
    simp [m, v2_pow_two]
  have hdvd : sVal t ∣ m := by
    rw [sVal_eq_two_pow t ht1]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hPm : PPred t m := by
    refine ⟨hdvd, ?_⟩
    have hdiv : m / sVal t = 2 ^ (2 * ℓ - (2 * t - 2)) := by
      rw [sVal_eq_two_pow t ht1]
      have hmul : 2 ^ (2 * t - 2) * 2 ^ (2 * ℓ - (2 * t - 2)) = m := by
        simp only [m, ← pow_add]; congr 1; omega
      rw [← hmul]
      exact Nat.mul_div_right _ (Nat.pos_pow_of_pos _ (by decide))
    rw [hdiv]
    have ho : oddPart (2 ^ (2 * ℓ - (2 * t - 2))) = 1 :=
      (v2_and_oddPart_of_decomp (e := 2 * ℓ - (2 * t - 2)) (b := 1) (by decide) (by simp)).2
    rw [ho, show (1 : ℕ) + 1 = 2 ^ 1 by decide, v2_pow_two]
  have hHm : HPred k m t m := by
    have hEu := hE m (by omega) (by omega)
    split_ifs at hEu with h1 h2
    · subst h1; exact hEu.2 (by simp [hPm, show m ≠ m - 1 by omega, show m ≠ k - 1 by omega, show m ≠ k by omega])
    · subst h2; exact hEu.2 hPm
    · have hne : m ≠ 2 * m - sVal t := by
        have hlt : sVal t < m := by
          rw [sVal_eq_two_pow t ht1]
          exact Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      exact hEu.2 ⟨hPm, hne⟩
  simp only [HPred, hS0_m] at hHm
  cases h : SSeq k m t m
  · rfl
  · exact absurd h hHm

private lemma S14_low_v2_eq_S0 {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (ht1 : 1 ≤ t) (htℓ : t ≤ ℓ)
    (hE : ECond (2 ^ (2 * ℓ + 1) - 1) (2 ^ (2 * ℓ)) t)
    (hfalse : SSeq (2 ^ (2 * ℓ + 1) - 1) (2 ^ (2 * ℓ)) t (2 ^ (2 * ℓ)) = false)
    {u : ℕ} (hu1 : 1 ≤ u) (huk : u ≤ 2 ^ (2 * ℓ + 1) - 1) (hv : v2 u < 2 * t) :
    SSeq (2 ^ (2 * ℓ + 1) - 1) (2 ^ (2 * ℓ)) (t + 1) u =
      SSeq (2 ^ (2 * ℓ + 1) - 1) (2 ^ (2 * ℓ)) 0 u := by
  set m := 2 ^ (2 * ℓ)
  set k := 2 * m - 1
  have hk_eq : 2 ^ (2 * ℓ + 1) - 1 = k := by
    simp only [k, m, two_pow_odd_eq_two_mul]
  rw [hk_eq] at hE hfalse huk ⊢
  have hm : 2 ≤ m := by
    have : 2 ^ 2 ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    have hS0_u := S0_eq_v2_even hm rfl hu1 huk
    have hFE := S8_FE hm rfl hfalse hu1 huk
    by_cases hodd : u % 2 = 1
    · simp [hFE, hodd, hS0_u, v2_odd hodd]
    · set j := u / 2
      have hj1 : 1 ≤ j := by omega
      have hju : j < u := by omega
      have huj : u = 2 * j := by omega
      have hv_eq : v2 u = v2 j + 1 := by rw [huj]; exact v2_two_mul (by omega)
      have hvj_lt : v2 j < 2 * t - 1 := by omega
      have hih : SSeq k m (t + 1) j = SSeq k m 0 j := ih j hju hj1 (by omega) (by omega)
      have hS0_j := S0_eq_v2_even hm rfl hj1 (by omega)
      simp only [hFE, hodd, ↓reduceIte, hih]
      by_cases hj_even : v2 j % 2 = 0
      · simp [hS0_u, hS0_j, hv_eq, hj_even, show (v2 j + 1) % 2 = 1 by omega]
      · have hj_odd : v2 j % 2 = 1 := by omega
        have hvmj : v2 (m + j) = v2 j :=
          v2_add_lt (by omega) (by omega) (by
            have : v2 j < 2 * ℓ := v2_lt_of_lt_two_pow (by omega) (by omega)
            simp [m, v2_pow_two]; exact this)
        have hS0_mj : SSeq k m 0 (m + j) = false := by
          rw [S0_eq_v2_even hm rfl (by omega) (by omega), hvmj]
          simp [hj_odd]
        have hnot_P : ¬ PPred t (m + j) := by
          intro ⟨hdvd, _⟩
          rw [sVal_eq_two_pow t ht1, dvd_two_pow_iff_le_v2 (by omega), hvmj] at hdvd
          omega
        have hnot_H : ¬ HPred k m t (m + j) := by
          have hEu := hE (m + j) (by omega) (by omega)
          split_ifs at hEu with h1 h2
          · omega
          · subst h2; rw [hEu]; exact hnot_P
          · rw [hEu]; exact fun h => hnot_P h.1
        have hSt_mj : SSeq k m t (m + j) = false := by
          by_contra hne
          push_neg at hne
          exact hnot_H (by simp [HPred, hS0_mj, hne])
        simp [hS0_u, hS0_j, hSt_mj, hv_eq, hj_odd, show (v2 j + 1) % 2 = 0 by omega]

set_option maxHeartbeats 800000 in
private lemma S15_step {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (ht1 : 1 ≤ t) (htlt : t < ℓ)
    (hE : ECond (2 ^ (2 * ℓ + 1) - 1) (2 ^ (2 * ℓ)) t) :
    ECond (2 ^ (2 * ℓ + 1) - 1) (2 ^ (2 * ℓ)) (t + 1) := by
  set m := 2 ^ (2 * ℓ)
  set k := 2 * m - 1
  have hk_eq : 2 ^ (2 * ℓ + 1) - 1 = k := by
    simp only [k, m, two_pow_odd_eq_two_mul]
  have h2m_pow : 2 * m = 2 ^ (2 * ℓ + 1) := (two_pow_odd_eq_two_mul ℓ).symm
  have hv2m : v2 (2 * m) = 2 * ℓ + 1 := by rw [h2m_pow, v2_pow_two]
  have hfalse : SSeq k m t m = false := by
    rw [← hk_eq]; exact S13_m_false hℓ ht1 (le_of_lt htlt) hE
  rw [hk_eq] at hE ⊢
  have hm : 2 ≤ m := by
    have : 2 ^ 2 ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hm4 : 16 ≤ m := by
    have : 2 ^ 4 ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hst : sVal t = 2 ^ (2 * t - 2) := sVal_eq_two_pow t ht1
  have hst1 : sVal (t + 1) = 2 ^ (2 * t) := by
    have := sVal_eq_two_pow (t + 1) (by omega)
    simpa [show 2 * (t + 1) - 2 = 2 * t by omega] using this
  have hne1 : t + 1 ≠ 1 := by omega
  intro u hu1 huk
  simp only [hne1, ↓reduceIte]
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    have hS0_u := S0_eq_v2_even hm rfl hu1 huk
    by_cases hlow : v2 u < 2 * t
    · have hS_eq : SSeq k m (t + 1) u = SSeq k m 0 u := by
        have := S14_low_v2_eq_S0 hℓ ht1 (le_of_lt htlt)
          (by rwa [hk_eq]) (by rwa [hk_eq]) hu1 (by rwa [hk_eq]) hlow
        rwa [hk_eq] at this
      have hnot_H : ¬ HPred k m (t + 1) u := by simp [HPred, hS_eq]
      have hnot_P : ¬ PPred (t + 1) u := by
        intro ⟨hdvd, _⟩
        rw [hst1, dvd_two_pow_iff_le_v2 (by omega)] at hdvd
        omega
      split_ifs with ht2
      · rw [ht2] at hnot_H hnot_P; simp [hnot_H, hnot_P]
      · simp [hnot_H, hnot_P]
    · push_neg at hlow
      have hdvd_u : sVal (t + 1) ∣ u := by
        rw [hst1, dvd_two_pow_iff_le_v2 (by omega)]; exact hlow
      have hu_even : u % 2 = 0 := by
        have h2 : 2 ∣ sVal (t + 1) := by
          rw [hst1]; exact dvd_pow_self 2 (by omega)
        have := dvd_trans h2 hdvd_u
        omega
      set j := u / 2
      have hj1 : 1 ≤ j := by omega
      have hju : j < u := by omega
      have huj : u = 2 * j := by omega
      have hjm : j < m := by omega
      have hv_u : v2 u = v2 j + 1 := by rw [huj]; exact v2_two_mul (by omega)
      have hFE := S8_FE hm rfl hfalse hu1 huk
      simp only [hu_even, ↓reduceIte] at hFE
      set e := v2 u - 2 * t
      set b := oddPart u
      have hvu_eq : v2 u = 2 * t + e := by omega
      have hdecomp_u : u = 2 ^ (2 * t + e) * b := by
        have := (eq_two_pow_mul_oddPart (by omega : 0 < u)).1
        rwa [hvu_eq] at this
      have hb_odd : b % 2 = 1 := (eq_two_pow_mul_oddPart (by omega : 0 < u)).2
      have hdiv_u : u / sVal (t + 1) = 2 ^ e * b := by
        rw [hst1, hdecomp_u, pow_add, mul_assoc]
        exact Nat.mul_div_right _ (Nat.pos_pow_of_pos _ (by decide))
      have ho_u : oddPart (u / sVal (t + 1)) = b := by
        rw [hdiv_u]
        exact (v2_and_oddPart_of_decomp hb_odd rfl).2
      have hP_u : PPred (t + 1) u ↔ v2 (b + 1) % 2 = 1 := by
        simp [PPred, hdvd_u, ho_u]
      have hpow_gt : 2 * t + e ≤ 2 * ℓ := by
        have hu_lt : u < 2 ^ (2 * ℓ + 1) := by omega
        have := v2_lt_of_lt_two_pow (by omega : 0 < u) hu_lt
        omega
      set M := 2 ^ (2 * ℓ + 1 - (2 * t + e))
      have hM_pos : 0 < M := Nat.pos_pow_of_pos _ (by decide)
      have hpow_mul_M : 2 ^ (2 * t + e) * M = 2 ^ (2 * ℓ + 1) := by
        simp only [M, ← pow_add]; congr 1; omega
      have hb_lt_M : b < M := by
        by_contra hge
        push_neg at hge
        have : 2 ^ (2 * ℓ + 1) ≤ u := by
          calc 2 ^ (2 * ℓ + 1) = 2 ^ (2 * t + e) * M := hpow_mul_M.symm
            _ ≤ 2 ^ (2 * t + e) * b := Nat.mul_le_mul_left _ hge
            _ = u := hdecomp_u.symm
        omega
      have hv_M : v2 M = 2 * ℓ + 1 - (2 * t + e) := v2_pow_two _
      have hvmj : v2 (m + j) = v2 j :=
        v2_add_lt (by omega) (by omega) (by
          have : v2 j < 2 * ℓ := v2_lt_of_lt_two_pow (by omega) hjm
          simp [m, v2_pow_two]; exact this)
      have hdvd_mj : sVal t ∣ m + j := by
        rw [hst, dvd_two_pow_iff_le_v2 (by omega), hvmj]
        omega
      have hj_decomp : j = 2 ^ (2 * t + e - 1) * b := by
        have h1 : 2 * j = 2 * (2 ^ (2 * t + e - 1) * b) := by
          rw [← huj, hdecomp_u]
          have : 2 ^ (2 * t + e) = 2 * 2 ^ (2 * t + e - 1) := by
            conv_lhs => rw [show 2 * t + e = (2 * t + e - 1) + 1 by omega, pow_succ]
            ring
          rw [this]; ring
        omega
      have hdiv_mj : (m + j) / sVal t = 2 ^ (e + 1) * (M + b) := by
        rw [hst]
        have hm_eq : m = 2 ^ (2 * t - 2) * (2 ^ (e + 1) * M) := by
          simp only [m, M, ← mul_assoc, ← pow_add]; congr 1; omega
        have hj_eq' : j = 2 ^ (2 * t - 2) * (2 ^ (e + 1) * b) := by
          rw [hj_decomp, ← mul_assoc, ← pow_add]; congr 2; omega
        rw [hm_eq, hj_eq', ← mul_add, ← mul_add]
        exact Nat.mul_div_right _ (Nat.pos_pow_of_pos _ (by decide))
      have hMb_odd : (M + b) % 2 = 1 := by
        have h2M : 2 ∣ M := by
          simp only [M]; exact dvd_pow_self 2 (by omega)
        omega
      have ho_mj : oddPart ((m + j) / sVal t) = M + b := by
        rw [hdiv_mj]
        exact (v2_and_oddPart_of_decomp hMb_odd rfl).2
      have hP_mj : PPred t (m + j) ↔ v2 (M + (b + 1)) % 2 = 1 := by
        simp [PPred, hdvd_mj, ho_mj, add_assoc]
      have hadd_v2_eq : b + 1 < M → v2 (M + (b + 1)) = v2 (b + 1) := fun hlt =>
        v2_add_lt hM_pos (by omega) (by rw [hv_M]; exact v2_lt_of_lt_two_pow (by omega) hlt)
      by_cases he0 : e = 0
      · have hvj_eq : v2 j = 2 * t - 1 := by omega
        have hS_j : SSeq k m (t + 1) j = false := by
          have := S14_low_v2_eq_S0 hℓ ht1 (le_of_lt htlt)
            (by rwa [hk_eq]) (by rwa [hk_eq]) hj1 (by rw [hk_eq]; omega) (by omega)
          rw [hk_eq] at this
          rw [this, S0_eq_v2_even hm rfl hj1 (by omega), hvj_eq]
          simp [show (2 * t - 1) % 2 = 1 by omega]
        have hS0_u_t : SSeq k m 0 u = true := by
          rw [hS0_u, hvu_eq, he0]; simp
        have hS0_mj_f : SSeq k m 0 (m + j) = false := by
          rw [S0_eq_v2_even hm rfl (by omega) (by omega), hvmj, hvj_eq]
          simp [show (2 * t - 1) % 2 = 1 by omega]
        have hH_u_iff : HPred k m (t + 1) u ↔ HPred k m t (m + j) := by
          simp only [HPred, hFE, hS_j, hS0_u_t, hS0_mj_f]
          cases SSeq k m t (m + j) <;> simp
        by_cases htop_b : b + 1 = M
        · have hu_eq_spec : u = 2 * m - sVal (t + 1) := by
            have : u + sVal (t + 1) = 2 * m := by
              calc u + sVal (t + 1) = 2 ^ (2 * t) * b + 2 ^ (2 * t) := by rw [hdecomp_u, he0, hst1]; simp
                _ = 2 ^ (2 * t) * (b + 1) := by ring
                _ = 2 ^ (2 * t) * M := by rw [htop_b]
                _ = 2 ^ (2 * ℓ + 1) := by simpa [he0] using hpow_mul_M
                _ = 2 * m := h2m_pow.symm
            omega
          have hP_u_t : PPred (t + 1) u := by
            rw [hP_u, htop_b, hv_M, he0]; omega
          have hnot_P_mj : ¬ PPred t (m + j) := by
            rw [hP_mj, htop_b, show M + M = 2 * M by ring, v2_two_mul hM_pos, hv_M, he0]; omega
          have hEt_mj := hE (m + j) (by omega) (by omega)
          by_cases ht_one : t = 1
          · subst ht_one
            have hmj_k1 : m + j = k - 1 := by
              simp [hst1] at hu_eq_spec; omega
            have hH_mj : HPred k m 1 (m + j) := by
              simp only [↓reduceIte] at hEt_mj
              rw [hEt_mj]
              exact ⟨fun h => absurd h hnot_P_mj, fun h => absurd hmj_k1 h.2.1⟩
            rw [if_pos rfl]
            exact ⟨fun _ => hP_u_t, fun _ => hH_u_iff.2 hH_mj⟩
          · have hne_t1 : t + 1 ≠ 2 := by omega
            have hH_mj_f : ¬ HPred k m t (m + j) := by
              simp only [ht_one, ↓reduceIte] at hEt_mj
              split_ifs at hEt_mj with h2
              · subst h2; rw [hEt_mj]; exact hnot_P_mj
              · rw [hEt_mj]; exact fun h => hnot_P_mj h.1
            simp only [hne_t1, ↓reduceIte]
            exact ⟨fun h => absurd (hH_u_iff.1 h) hH_mj_f, fun h => absurd hu_eq_spec h.2⟩
        · have hb1_lt : b + 1 < M := by omega
          have hu_ne_spec : u ≠ 2 * m - sVal (t + 1) := by
            intro heq
            have hsum : u + sVal (t + 1) = 2 * m := by
              have hlt : sVal (t + 1) < m := by
                rw [hst1]; exact Nat.pow_lt_pow_right (by decide) (by omega)
              omega
            have h1 : 2 ^ (2 * t) * (b + 1) = 2 ^ (2 * t) * M := by
              calc 2 ^ (2 * t) * (b + 1) = 2 ^ (2 * t) * b + 2 ^ (2 * t) := by ring
                _ = u + sVal (t + 1) := by rw [hdecomp_u, he0, hst1]; simp
                _ = 2 * m := hsum
                _ = 2 ^ (2 * ℓ + 1) := h2m_pow
                _ = 2 ^ (2 * t) * M := by simpa [he0] using hpow_mul_M.symm
            exact htop_b (Nat.eq_of_mul_eq_mul_left (Nat.pos_pow_of_pos _ (by decide)) h1)
          have hP_eq : PPred t (m + j) ↔ PPred (t + 1) u := by
            rw [hP_mj, hP_u, hadd_v2_eq hb1_lt]
          have hEt_mj := hE (m + j) (by omega) (by omega)
          have hHE_eq : HPred k m t (m + j) ↔ PPred t (m + j) := by
            split_ifs at hEt_mj with h1 h2
            · subst h1
              have hne_m1 : m + j ≠ m - 1 := by omega
              have hne_k : m + j ≠ k := by
                intro heq
                have : v2 (m + j) = 0 := by rw [heq]; exact v2_odd (by omega)
                rw [hvmj] at this
                omega
              have hne_k1 : m + j ≠ k - 1 := by
                intro heq
                have : u = 2 * m - sVal 2 := by
                  simp [hst1]; omega
                exact hu_ne_spec this
              simp [hEt_mj, hne_m1, hne_k, hne_k1]
            · subst h2; exact hEt_mj
            · have hne_spec : m + j ≠ 2 * m - sVal t := by
                intro heq
                have hlt : sVal t < m := by
                  rw [hst]; exact Nat.pow_lt_pow_right (by decide) (by omega)
                have hvmj_eq : v2 (m + j) = v2 (2 * m - sVal t) := by rw [heq]
                have hvs : v2 (2 * m - sVal t) = 2 * t - 2 := by
                  have h1 := v2_sub_eq_of_lt (a := 2 * m) (b := sVal t) (by omega)
                    (Nat.pos_pow_of_pos _ (by decide)) (by omega)
                    (by rw [hst, v2_pow_two, hv2m]; omega)
                  rw [h1, hst, v2_pow_two]
                rw [hvmj, hvj_eq, hvs] at hvmj_eq
                omega
              simp [hEt_mj, hne_spec]
          have hmain : HPred k m (t + 1) u ↔ PPred (t + 1) u :=
            hH_u_iff.trans (hHE_eq.trans hP_eq)
          split_ifs with ht2
          · rw [ht2] at hmain; exact hmain
          · exact hmain.trans ⟨fun h => ⟨h, hu_ne_spec⟩, fun h => h.1⟩
      · by_cases he_odd : e % 2 = 1
        · have hS0_u_f : SSeq k m 0 u = false := by
            rw [hS0_u, hvu_eq]; simp; omega
          have hS0_j_t : SSeq k m 0 j = true := by
            rw [S0_eq_v2_even hm rfl hj1 (by omega)]; simp; omega
          have hP_j_eq : PPred (t + 1) j ↔ PPred (t + 1) u := by
            rw [huj]
            exact (PPred_two_mul (by omega) (by omega) (by
              rw [hst1, dvd_two_pow_iff_le_v2 (by omega)]; omega)).symm
          have hih_j := ih j hju hj1 (by omega)
          have hj_ne_spec : j ≠ 2 * m - sVal (t + 1) := by
            have hlt : sVal (t + 1) < m := by
              rw [hst1]; exact Nat.pow_lt_pow_right (by decide) (by omega)
            omega
          have hH_j_eq : HPred k m (t + 1) j ↔ PPred (t + 1) u := by
            split_ifs at hih_j with ht2
            · rw [← ht2] at hih_j; exact hih_j.trans hP_j_eq
            · exact (hih_j.trans ⟨fun h => h.1, fun h => ⟨h, hj_ne_spec⟩⟩).trans hP_j_eq
          have hu_ne_spec : u ≠ 2 * m - sVal (t + 1) := by
            intro heq
            have hvs : v2 (2 * m - sVal (t + 1)) = 2 * t := by
              have hlt : sVal (t + 1) < m := by
                rw [hst1]; exact Nat.pow_lt_pow_right (by decide) (by omega)
              have h1 := v2_sub_eq_of_lt (a := 2 * m) (b := sVal (t + 1)) (by omega)
                (Nat.pos_pow_of_pos _ (by decide)) (by omega)
                (by rw [hst1, v2_pow_two, hv2m]; omega)
              rw [h1, hst1, v2_pow_two]
            have : v2 u = 2 * t := by rw [heq, hvs]
            omega
          have hS0_mj_t : SSeq k m 0 (m + j) = true := by
            rw [S0_eq_v2_even hm rfl (by omega) (by omega), hvmj]; simp; omega
          have hH_u_iff : HPred k m (t + 1) u ↔ HPred k m (t + 1) j ∧ HPred k m t (m + j) := by
            simp only [HPred, hFE, hS0_u_f, hS0_j_t, hS0_mj_t]
            cases SSeq k m (t + 1) j <;> cases SSeq k m t (m + j) <;> simp
          have himp : PPred (t + 1) u → HPred k m t (m + j) := by
            intro hPu
            have hb1_lt : b + 1 < M := by
              by_contra hge
              have htop_b : b + 1 = M := by omega
              rw [hP_u, htop_b, hv_M] at hPu
              omega
            have hP_mj_t : PPred t (m + j) := by
              rw [hP_mj, hadd_v2_eq hb1_lt]
              exact hP_u.1 hPu
            have hEt_mj := hE (m + j) (by omega) (by omega)
            split_ifs at hEt_mj with h1 h2
            · subst h1
              have hne_m1 : m + j ≠ m - 1 := by omega
              have hne_k : m + j ≠ k := by
                intro heq
                have : v2 (m + j) = 0 := by rw [heq]; exact v2_odd (by omega)
                rw [hvmj] at this
                omega
              have hne_k1 : m + j ≠ k - 1 := by
                intro heq
                have : v2 (m + j) = 1 := by
                  rw [heq, show k - 1 = 2 * (m - 1) by omega, v2_two_mul (by omega),
                    v2_odd (by omega)]
                rw [hvmj] at this
                omega
              exact hEt_mj.2 (by simp [hP_mj_t, hne_m1, hne_k, hne_k1])
            · subst h2; exact hEt_mj.2 hP_mj_t
            · have hne_spec : m + j ≠ 2 * m - sVal t := by
                intro heq
                have hlt : sVal t < m := by
                  rw [hst]; exact Nat.pow_lt_pow_right (by decide) (by omega)
                have hvs : v2 (2 * m - sVal t) = 2 * t - 2 := by
                  have h1 := v2_sub_eq_of_lt (a := 2 * m) (b := sVal t) (by omega)
                    (Nat.pos_pow_of_pos _ (by decide)) (by omega)
                    (by rw [hst, v2_pow_two, hv2m]; omega)
                  rw [h1, hst, v2_pow_two]
                have : v2 (m + j) = 2 * t - 2 := by rw [heq, hvs]
                rw [hvmj] at this
                omega
              exact hEt_mj.2 ⟨hP_mj_t, hne_spec⟩
          have hmain : HPred k m (t + 1) u ↔ PPred (t + 1) u := by
            rw [hH_u_iff, hH_j_eq]
            exact ⟨fun h => h.1, fun h => ⟨h, himp h⟩⟩
          split_ifs with ht2
          · rw [ht2] at hmain; exact hmain
          · exact hmain.trans ⟨fun h => ⟨h, hu_ne_spec⟩, fun h => h.1⟩
        · have hS0_u_t : SSeq k m 0 u = true := by
            rw [hS0_u, hvu_eq]; simp; omega
          have hS0_j_f : SSeq k m 0 j = false := by
            rw [S0_eq_v2_even hm rfl hj1 (by omega)]; simp; omega
          have hP_j_eq : PPred (t + 1) j ↔ PPred (t + 1) u := by
            rw [huj]
            exact (PPred_two_mul (by omega) (by omega) (by
              rw [hst1, dvd_two_pow_iff_le_v2 (by omega)]; omega)).symm
          have hih_j := ih j hju hj1 (by omega)
          have hj_ne_spec : j ≠ 2 * m - sVal (t + 1) := by
            have hlt : sVal (t + 1) < m := by
              rw [hst1]; exact Nat.pow_lt_pow_right (by decide) (by omega)
            omega
          have hH_j_eq : HPred k m (t + 1) j ↔ PPred (t + 1) u := by
            split_ifs at hih_j with ht2
            · rw [← ht2] at hih_j; exact hih_j.trans hP_j_eq
            · exact (hih_j.trans ⟨fun h => h.1, fun h => ⟨h, hj_ne_spec⟩⟩).trans hP_j_eq
          have hu_ne_spec : u ≠ 2 * m - sVal (t + 1) := by
            intro heq
            have hvs : v2 (2 * m - sVal (t + 1)) = 2 * t := by
              have hlt : sVal (t + 1) < m := by
                rw [hst1]; exact Nat.pow_lt_pow_right (by decide) (by omega)
              have h1 := v2_sub_eq_of_lt (a := 2 * m) (b := sVal (t + 1)) (by omega)
                (Nat.pos_pow_of_pos _ (by decide)) (by omega)
                (by rw [hst1, v2_pow_two, hv2m]; omega)
              rw [h1, hst1, v2_pow_two]
            have : v2 u = 2 * t := by rw [heq, hvs]
            omega
          have hS0_mj_f : SSeq k m 0 (m + j) = false := by
            rw [S0_eq_v2_even hm rfl (by omega) (by omega), hvmj]; simp; omega
          have hH_u_iff : HPred k m (t + 1) u ↔ HPred k m (t + 1) j ∨ HPred k m t (m + j) := by
            simp only [HPred, hFE, hS0_u_t, hS0_j_f, hS0_mj_f]
            cases SSeq k m (t + 1) j <;> cases SSeq k m t (m + j) <;> simp
          have himp : ¬ PPred (t + 1) u → ¬ HPred k m t (m + j) := by
            intro hnot_Pu
            have hb1_lt : b + 1 < M := by
              by_contra hge
              have htop_b : b + 1 = M := by omega
              exact hnot_Pu (by rw [hP_u, htop_b, hv_M]; omega)
            have hnot_P_mj : ¬ PPred t (m + j) := by
              rw [hP_mj, hadd_v2_eq hb1_lt]
              exact fun h => hnot_Pu (hP_u.2 h)
            have hEt_mj := hE (m + j) (by omega) (by omega)
            split_ifs at hEt_mj with h1 h2
            · subst h1
              have hne_m1 : m + j ≠ m - 1 := by omega
              have hne_k : m + j ≠ k := by
                intro heq
                have : v2 (m + j) = 0 := by rw [heq]; exact v2_odd (by omega)
                rw [hvmj] at this
                omega
              have hne_k1 : m + j ≠ k - 1 := by
                intro heq
                have : v2 (m + j) = 1 := by
                  rw [heq, show k - 1 = 2 * (m - 1) by omega, v2_two_mul (by omega),
                    v2_odd (by omega)]
                rw [hvmj] at this
                omega
              rw [hEt_mj]; simp [hnot_P_mj, hne_m1, hne_k, hne_k1]
            · subst h2; rw [hEt_mj]; exact hnot_P_mj
            · rw [hEt_mj]; exact fun h => hnot_P_mj h.1
          have hmain : HPred k m (t + 1) u ↔ PPred (t + 1) u := by
            rw [hH_u_iff, hH_j_eq]
            constructor
            · rintro (h | h)
              · exact h
              · by_contra hnot; exact himp hnot h
            · intro h; exact Or.inl h
          split_ifs with ht2
          · rw [ht2] at hmain; exact hmain
          · exact hmain.trans ⟨fun h => ⟨h, hu_ne_spec⟩, fun h => h.1⟩

private lemma S16_all_E {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∀ t : ℕ, 1 ≤ t → t ≤ ℓ →
      ECond (2 ^ (2 * ℓ + 1) - 1) (2 ^ (2 * ℓ)) t ∧
      SSeq (2 ^ (2 * ℓ + 1) - 1) (2 ^ (2 * ℓ)) t (2 ^ (2 * ℓ)) = false := by
  intro t ht1 htℓ
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      have hE1 : ECond (2 ^ (2 * ℓ + 1) - 1) (2 ^ (2 * ℓ)) 1 := by
        have h := S12_E1 hℓ
        simpa [two_pow_odd_eq_two_mul ℓ] using h
      exact ⟨hE1, S13_m_false hℓ (by decide) (by omega) hE1⟩
    · have ht1' : 1 ≤ t := by omega
      have hEt := (ih ht1' (by omega)).1
      have hEt1 := S15_step hℓ ht1' (by omega) hEt
      exact ⟨hEt1, S13_m_false hℓ (by omega) htℓ hEt1⟩

private lemma S17_period_S {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    let m := 2 ^ (2 * ℓ)
    let k := 2 * m - 1
    ∀ u : ℕ, 1 ≤ u → u ≤ k → SSeq k m (ℓ + 1) u = SSeq k m 0 u := by
  intro m k u hu1 huk
  have hk_eq : 2 ^ (2 * ℓ + 1) - 1 = k := by
    simp only [k, m, two_pow_odd_eq_two_mul]
  have hm : 2 ≤ m := by
    have : 2 ^ 2 ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hEℓ : ECond k m ℓ := by
    rw [← hk_eq]; exact (S16_all_E hℓ ℓ (by omega) le_rfl).1
  have hfalseℓ : SSeq k m ℓ m = false := by
    rw [← hk_eq]; exact (S16_all_E hℓ ℓ (by omega) le_rfl).2
  by_cases hlt : v2 u < 2 * ℓ
  · have := S14_low_v2_eq_S0 hℓ (by omega) le_rfl
      (by rwa [hk_eq]) (by rwa [hk_eq]) hu1 (by rwa [hk_eq]) hlt
    rwa [hk_eq] at this
  · push_neg at hlt
    have hdvd : m ∣ u := by
      simp only [m]
      exact (dvd_two_pow_iff_le_v2 (by omega)).2 hlt
    have hum : u = m := by
      rcases hdvd with ⟨q, hq⟩
      have : q = 1 := by
        have hpos : 1 ≤ m * q := by omega
        have hlt2 : m * q < 2 * m := by omega
        have hq0 : q ≠ 0 := by
          intro h0; rw [h0, Nat.mul_zero] at hpos; omega
        have hq_le : q ≤ 1 := by
          by_contra h
          have h2 : 2 ≤ q := by omega
          have : m * 2 ≤ m * q := Nat.mul_le_mul_left m h2
          omega
        omega
      subst this; simpa using hq
    subst hum
    have hS0_m : SSeq k m 0 m = true := by
      rw [S0_eq_v2_even hm rfl (by omega) (by omega)]; simp [m, v2_pow_two]
    set j := m / 2
    have hjm : m = 2 * j := by
      simp only [j, m]
      have : 2 ∣ 2 ^ (2 * ℓ) := dvd_pow_self 2 (by omega)
      omega
    have hj_eq : j = 2 ^ (2 * ℓ - 1) := by
      have : 2 * 2 ^ (2 * ℓ - 1) = m := by
        simp only [m, ← pow_succ']
        congr 1; omega
      omega
    have hvj : v2 j = 2 * ℓ - 1 := by rw [hj_eq, v2_pow_two]
    have hS_j : SSeq k m (ℓ + 1) j = false := by
      have hj1 : 1 ≤ j := by
        rw [hj_eq]
        exact Nat.one_le_pow _ _ (by omega)
      have hjk : j ≤ 2 ^ (2 * ℓ + 1) - 1 := by
        have hpow : 2 ^ (2 * ℓ + 1) = 2 * m := by
          simp only [m, pow_succ']
        omega
      have := S14_low_v2_eq_S0 hℓ (by omega) le_rfl
        (by rwa [hk_eq]) (by rwa [hk_eq]) (u := j) hj1 hjk (by rw [hvj]; omega)
      rw [hk_eq] at this
      rw [this, S0_eq_v2_even hm rfl (by omega) (by omega), hvj]
      simp [show (2 * ℓ - 1) % 2 = 1 by omega]
    have hsℓ : sVal ℓ = 2 ^ (2 * ℓ - 2) := sVal_eq_two_pow ℓ (by omega)
    have hmj_eq : m + j = 6 * sVal ℓ := by
      rw [hsℓ]
      have hm4 : m = 4 * 2 ^ (2 * ℓ - 2) := by
        simp only [m]
        calc 2 ^ (2 * ℓ) = 2 ^ (2 + (2 * ℓ - 2)) := by congr 1; omega
          _ = 4 * 2 ^ (2 * ℓ - 2) := by rw [pow_add]; ring
      have hj2 : j = 2 * 2 ^ (2 * ℓ - 2) := by
        rw [hj_eq]
        calc 2 ^ (2 * ℓ - 1) = 2 ^ (1 + (2 * ℓ - 2)) := by congr 1; omega
          _ = 2 * 2 ^ (2 * ℓ - 2) := by rw [pow_add]; ring
      omega
    have hnot_P : ¬ PPred ℓ (m + j) := by
      rw [hmj_eq]
      have hdiv : 6 * sVal ℓ / sVal ℓ = 6 := by
        rw [mul_comm]; exact Nat.mul_div_right 6 (Nat.pos_pow_of_pos _ (by decide))
      have ho6 : oddPart 6 = 3 :=
        (v2_and_oddPart_of_decomp (n := 6) (e := 1) (b := 3) (by decide) (by decide)).2
      intro hP
      have hv : v2 (oddPart (6 * sVal ℓ / sVal ℓ) + 1) % 2 = 1 := hP.2
      rw [hdiv, ho6, show (3 : ℕ) + 1 = 2 ^ 2 by decide, v2_pow_two] at hv
      exact absurd hv (by decide)
    have hnot_H : ¬ HPred k m ℓ (m + j) := by
      have hEu := hEℓ (m + j) (by omega) (by omega)
      split_ifs at hEu with h1 h2
      · omega
      · subst h2; rw [hEu]; exact hnot_P
      · rw [hEu]; exact fun h => hnot_P h.1
    have hS0_mj : SSeq k m 0 (m + j) = false := by
      rw [S0_eq_v2_even hm rfl (by omega) (by omega)]
      have hvm : v2 m = 2 * ℓ := v2_pow_two (2 * ℓ)
      have hvmj : v2 (m + j) = v2 j :=
        v2_add_lt (by omega) (by omega) (by rw [hvm, hvj]; omega)
      rw [hvmj, hvj]; simp [show (2 * ℓ - 1) % 2 = 1 by omega]
    have hSℓ_mj : SSeq k m ℓ (m + j) = false := by
      by_contra hne; push_neg at hne
      exact hnot_H (by simp [HPred, hS0_mj, hne])
    have hFE := S8_FE (u := m) hm rfl hfalseℓ (by omega) (by omega)
    have hm_even : m % 2 = 0 := by omega
    have hS_j' : SSeq (2 * m - 1) m (ℓ + 1) j = false := hS_j
    have hSℓ_mj' : SSeq (2 * m - 1) m ℓ (m + j) = false := hSℓ_mj
    change SSeq (2 * m - 1) m (ℓ + 1) m = SSeq (2 * m - 1) m 0 m
    rw [hFE, show SSeq (2 * m - 1) m 0 m = true from hS0_m]
    simp [hm_even, show m / 2 = j from rfl, hS_j', hSℓ_mj']

/-! ### Main theorem `L0007` (S18–S22) -/

theorem L0007 : L0007.Stmt := by
  intro ℓ hℓ
  dsimp only
  set m := 2 ^ (2 * ℓ)
  set k := 2 ^ (2 * ℓ + 1) - 1
  have hk_eq : k = 2 * m - 1 := by simp only [k, m, two_pow_odd_eq_two_mul]
  have hm : 2 ≤ m := by
    have : 2 ^ 2 ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hk_ge : 3 ≤ k := by omega
  have hK1 : k ∈ K1 := by
    refine ⟨by omega, ?_⟩
    have hkp1 : k + 1 = 2 ^ (2 * ℓ + 1) := by
      have hpos : 1 ≤ 2 ^ (2 * ℓ + 1) := Nat.pos_pow_of_pos _ (by decide)
      omega
    rw [hkp1]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [padicValNat.prime_pow]
    omega
  set T := (ℓ + 1) * (k + 1) + 1
  have hT_pos : 0 < T := Nat.succ_pos _
  have hg0 : gSeq k m 0 = k + 2 := (gSeq_of_true (S11_S0_m_true hℓ)).1
  have hg_mid : ∀ t : ℕ, 1 ≤ t → t ≤ ℓ → gSeq k m t = k + 1 := fun t ht1 htℓ =>
    (gSeq_of_false (S16_all_E hℓ t ht1 htℓ).2).1
  have hp_ell1 : pSeq k m (ℓ + 1) = T := by
    have hp_mid : ∀ t : ℕ, 1 ≤ t → t ≤ ℓ + 1 → pSeq k m t = t * (k + 1) + 1 := by
      intro t ht1 htℓ
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht0 : t = 0
        · subst ht0
          have h0 := (gSeq_of_true (S11_S0_m_true hℓ)).2
          have hp0 : pSeq k m 0 = 0 := rfl
          rw [h0, hp0]
          ring
        · have ih' := ih (by omega) (by omega)
          have hgt := (gSeq_of_false (S16_all_E hℓ t (by omega) (by omega)).2).2
          rw [hgt, ih']
          ring
    simpa [T] using hp_mid (ℓ + 1) (by omega) le_rfl
  have hshift : ∀ t : ℕ,
      (∀ u : ℕ, 1 ≤ u → u ≤ k → SSeq k m (t + (ℓ + 1)) u = SSeq k m t u) ∧
      gSeq k m (t + (ℓ + 1)) = gSeq k m t ∧
      pSeq k m (t + (ℓ + 1)) = pSeq k m t + T := by
    intro t
    induction t with
    | zero =>
      have hS0 : ∀ u : ℕ, 1 ≤ u → u ≤ k → SSeq k m (ℓ + 1) u = SSeq k m 0 u := by
        intro u hu1 huk
        have := S17_period_S hℓ u hu1 (by omega)
        simpa [← hk_eq] using this
      have hm_eq : SSeq k m (ℓ + 1) m = SSeq k m 0 m := hS0 m (by omega) (by omega)
      have hg_eq : gSeq k m (ℓ + 1) = gSeq k m 0 := by
        have h0m : SSeq k m 0 m = true := S11_S0_m_true hℓ
        rw [h0m] at hm_eq
        rw [(gSeq_of_true hm_eq).1, (gSeq_of_true h0m).1]
      have hp0 : pSeq k m 0 = 0 := rfl
      exact ⟨by simpa using hS0, by simpa using hg_eq, by rw [zero_add, hp0, zero_add, hp_ell1]⟩
    | succ t ih =>
      rcases ih with ⟨hSt, hgt, hpt⟩
      have hm_eq : SSeq k m (t + (ℓ + 1)) m = SSeq k m t m := hSt m (by omega) (by omega)
      have hpt1 : pSeq k m (t + 1 + (ℓ + 1)) = pSeq k m (t + 1) + T := by
        have hlt1 : pSeq k m (t + (ℓ + 1)) < pSeq k m (t + (ℓ + 1) + 1) :=
          pSeq_strictMono k m (by omega)
        have hlt2 : pSeq k m t < pSeq k m (t + 1) :=
          pSeq_strictMono k m (by omega)
        simp only [gSeq] at hgt
        have hadd : t + 1 + (ℓ + 1) = t + (ℓ + 1) + 1 := by omega
        rw [hadd]
        omega
      have hSt1 : ∀ u : ℕ, 1 ≤ u → u ≤ k →
          SSeq k m (t + 1 + (ℓ + 1)) u = SSeq k m (t + 1) u := by
        intro u hu1 huk
        have hadd : t + 1 + (ℓ + 1) = t + (ℓ + 1) + 1 := by omega
        rw [hadd]
        induction u using Nat.strong_induction_on with
        | _ u ihu =>
          cases hmt : SSeq k m t m
          · have hmt' : SSeq k m (t + (ℓ + 1)) m = false := by rw [hm_eq, hmt]
            rw [S8_FE hm hk_eq hmt' hu1 huk, S8_FE hm hk_eq hmt hu1 huk]
            split_ifs with hodd
            · rfl
            · rw [ihu (u / 2) (by omega) (by omega) (by omega),
                hSt (m + u / 2) (by omega) (by omega)]
          · have hmt' : SSeq k m (t + (ℓ + 1)) m = true := by rw [hm_eq, hmt]
            rw [S9_FD hm hk_eq hmt' hu1 huk, S9_FD hm hk_eq hmt hu1 huk]
            split_ifs with h1 h2 h3
            · rfl
            · rfl
            · rw [ihu (u / 2) (by omega) (by omega) (by omega)]
            · rw [hSt (m + (u + 1) / 2) (by omega) (by omega)]
      have hgt1 : gSeq k m (t + 1 + (ℓ + 1)) = gSeq k m (t + 1) := by
        have hm1 : SSeq k m (t + 1 + (ℓ + 1)) m = SSeq k m (t + 1) m := hSt1 m (by omega) (by omega)
        cases hmt1 : SSeq k m (t + 1) m
        · have hmt1' : SSeq k m (t + 1 + (ℓ + 1)) m = false := by rw [hm1, hmt1]
          rw [(gSeq_of_false hmt1').1, (gSeq_of_false hmt1).1]
        · have hmt1' : SSeq k m (t + 1 + (ℓ + 1)) m = true := by rw [hm1, hmt1]
          rw [(gSeq_of_true hmt1').1, (gSeq_of_true hmt1).1]
      exact ⟨hSt1, hgt1, hpt1⟩
  have hp_add_qT : ∀ q r : ℕ, pSeq k m (q * (ℓ + 1) + r) = q * T + pSeq k m r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have : (q + 1) * (ℓ + 1) + r = (q * (ℓ + 1) + r) + (ℓ + 1) := by ring
      rw [this, (hshift (q * (ℓ + 1) + r)).2.2, ih]
      ring
  have hg_add_q : ∀ q r : ℕ, gSeq k m (q * (ℓ + 1) + r) = gSeq k m r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have : (q + 1) * (ℓ + 1) + r = (q * (ℓ + 1) + r) + (ℓ + 1) := by ring
      rw [this, (hshift (q * (ℓ + 1) + r)).2.1, ih]
  have hper_T : IsPeriodFrom (W k) 0 T := by
    intro n _
    rw [Bool.eq_iff_iff, W_eq_true_iff_exists_pSeq k m (n + T) hm hk_eq,
      W_eq_true_iff_exists_pSeq k m n hm hk_eq]
    constructor
    · rintro ⟨s, hs⟩
      by_cases hs_ge : ℓ + 1 ≤ s
      · refine ⟨s - (ℓ + 1), ?_⟩
        have h := (hshift (s - (ℓ + 1))).2.2
        have hsub : s - (ℓ + 1) + (ℓ + 1) = s := by omega
        rw [hsub] at h
        omega
      · have hlt : pSeq k m s < pSeq k m (ℓ + 1) := pSeq_strictMono k m (by omega)
        rw [hp_ell1] at hlt
        omega
    · rintro ⟨t, rfl⟩
      exact ⟨t + (ℓ + 1), (hshift t).2.2.symm⟩
  have hT0_le : T0 k ≤ T := Nat.sInf_le ⟨hT_pos, 0, hper_T⟩
  have hT0_mem : 0 < T0 k ∧ ∃ p, IsPeriodFrom (W k) p (T0 k) := by
    have hne : ({T' : ℕ | 0 < T' ∧ ∃ p, IsPeriodFrom (W k) p T'}).Nonempty :=
      ⟨T, hT_pos, 0, hper_T⟩
    exact Nat.sInf_mem hne
  have hT0_pos : 0 < T0 k := hT0_mem.1
  have hP0_mem : IsPeriodFrom (W k) (P0 k) (T0 k) := Nat.sInf_mem hT0_mem.2
  have hT0_eq : T0 k = T := by
    by_contra hne
    have ht_lt : T0 k < T := lt_of_le_of_ne hT0_le hne
    let q := P0 k
    let i := q * (ℓ + 1)
    have hpi : pSeq k m i = q * T := by
      have := hp_add_qT q 0; simp [pSeq] at this; exact this
    have hpi_ge : P0 k ≤ pSeq k m i := by
      rw [hpi]; exact Nat.le_mul_of_pos_right q hT_pos
    have hgi : gSeq k m i = k + 2 := by
      have := hg_add_q q 0; simp [hg0] at this; exact this
    have hpi1 : pSeq k m (i + 1) = pSeq k m i + k + 2 := by
      have hlt : pSeq k m i < pSeq k m (i + 1) := pSeq_strictMono k m (by omega)
      simp only [gSeq] at hgi
      omega
    have hw1 : W k (pSeq k m i + T0 k) = true := by
      rw [hP0_mem (pSeq k m i) hpi_ge]
      exact (W_eq_true_iff_exists_pSeq k m (pSeq k m i) hm hk_eq).2 ⟨i, rfl⟩
    rcases (W_eq_true_iff_exists_pSeq k m (pSeq k m i + T0 k) hm hk_eq).1 hw1 with ⟨s1, hs1⟩
    have hpi_add_T : pSeq k m (i + (ℓ + 1)) = pSeq k m i + T := (hshift i).2.2
    have hgt1 : i < s1 := (pSeq_strictMono k m).lt_iff_lt.1 (by omega)
    have hlt1 : s1 < i + (ℓ + 1) := (pSeq_strictMono k m).lt_iff_lt.1 (by omega)
    set r := s1 - i
    have hs1_eq : s1 = i + r := by omega
    have hpir : pSeq k m (i + r) = pSeq k m i + T0 k := by
      rw [← hs1_eq]; exact hs1.symm
    have hr1 : 1 ≤ r := by omega
    have hrℓ : r ≤ ℓ := by omega
    have hgr : gSeq k m (i + r) = k + 1 := by
      have := hg_add_q q r
      rw [hg_mid r hr1 hrℓ] at this
      exact this
    have hpir1 : pSeq k m (i + r + 1) = pSeq k m (i + r) + k + 1 := by
      have hlt : pSeq k m (i + r) < pSeq k m (i + r + 1) := pSeq_strictMono k m (by omega)
      simp only [gSeq] at hgr
      omega
    have hpi1_ge : P0 k ≤ pSeq k m (i + 1) := by omega
    have hw2 : W k (pSeq k m (i + 1) + T0 k) = true := by
      rw [hP0_mem (pSeq k m (i + 1)) hpi1_ge]
      exact (W_eq_true_iff_exists_pSeq k m (pSeq k m (i + 1)) hm hk_eq).2 ⟨i + 1, rfl⟩
    rcases (W_eq_true_iff_exists_pSeq k m (pSeq k m (i + 1) + T0 k) hm hk_eq).1 hw2 with ⟨s2, hs2⟩
    have hlt2 : i + r < s2 := (pSeq_strictMono k m).lt_iff_lt.1 (by omega)
    have hle_a : pSeq k m (i + r + 1) ≤ pSeq k m (i + 1) + T0 k := by
      have := (pSeq_strictMono k m).monotone (by omega : i + r + 1 ≤ s2)
      omega
    set u := pSeq k m (i + r + 1) - T0 k
    have hu_gt : pSeq k m i < u := by omega
    have hu_add : u + T0 k = pSeq k m (i + r + 1) := by omega
    have hu_ge : P0 k ≤ u := by omega
    have hw3 : W k u = true := by
      rw [← hP0_mem u hu_ge, hu_add]
      exact (W_eq_true_iff_exists_pSeq k m (pSeq k m (i + r + 1)) hm hk_eq).2 ⟨i + r + 1, rfl⟩
    rcases (W_eq_true_iff_exists_pSeq k m u hm hk_eq).1 hw3 with ⟨s3, hs3⟩
    have hlt3 : i < s3 := (pSeq_strictMono k m).lt_iff_lt.1 (by omega)
    have hle_b : pSeq k m (i + 1) + T0 k ≤ pSeq k m (i + r + 1) := by
      have := (pSeq_strictMono k m).monotone (by omega : i + 1 ≤ s3)
      omega
    omega
  have hP0_eq : P0 k = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le (by
      change 0 ∈ {p | IsPeriodFrom (W k) p (T0 k)}
      rw [hT0_eq]; exact hper_T))
  refine ⟨hK1, hP0_eq, hT0_eq, ?_⟩
  rw [hP0_eq, hT0_eq, zero_add]
  have hset : (Finset.Ico 0 T).filter (fun n => W k n = true) =
      (Finset.range (ℓ + 1)).image (pSeq k m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, zero_le, true_and, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hnT, hw⟩
      rcases (W_eq_true_iff_exists_pSeq k m n hm hk_eq).1 hw with ⟨t, rfl⟩
      refine ⟨t, ?_, rfl⟩
      exact (pSeq_strictMono k m).lt_iff_lt.1 (by omega)
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, (W_eq_true_iff_exists_pSeq k m (pSeq k m t) hm hk_eq).2 ⟨t, rfl⟩⟩
      have := pSeq_strictMono k m ht
      omega
  rw [hset, Finset.card_image_of_injective _ (pSeq_strictMono k m).injective, Finset.card_range]

end NimD
