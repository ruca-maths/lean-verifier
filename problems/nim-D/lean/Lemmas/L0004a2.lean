import NimD.Defs
import NimD.Statements.L0004a2

set_option autoImplicit false

namespace NimD

open scoped Classical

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

private lemma L_eq_top_of_forall_not_mem (k n : ℕ)
    (h : ∀ y : ℕ, y ∉ collectA 1 ((LHist k n).take k)) :
    L k (n + 1) = Label.top := by
  rw [L_succ]
  unfold stepLabel
  rw [eq_nil_of_forall_not_mem _ h]

private lemma W_eq_true_iff (k n : ℕ) : W k n = true ↔ L k n = Label.top := by
  unfold W
  simp

private lemma W_eq_false_iff (k n : ℕ) : W k n = false ↔ L k n ≠ Label.top := by
  unfold W
  simp

private lemma after_top_mem (k n j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (htop : L k n = Label.top) :
    j ∈ collectA 1 ((LHist k (n + j - 1)).take k) := by
  rw [mem_collectA_LHist_take]
  refine ⟨hj1, hjk, by omega, ?_⟩
  have hsub : n + j - 1 + 1 - j = n := by omega
  rw [hsub, htop]
  left; rfl

private lemma after_top_label (k n j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (htop : L k n = Label.top) :
    L k (n + j) = Label.single j ∨ L k (n + j) = Label.bot := by
  have hsucc : n + j = (n + j - 1) + 1 := by omega
  rw [hsucc, L_succ]
  unfold stepLabel
  have hmem := after_top_mem k n j hj1 hjk htop
  cases hcol : collectA 1 ((LHist k (n + j - 1)).take k) with
  | nil =>
    rw [hcol] at hmem; simp at hmem
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hcol] at hmem
      simp only [List.mem_singleton] at hmem
      left; rw [hmem]
    | cons b rest' =>
      right; rfl

private lemma after_top_W_false (k n j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (htop : L k n = Label.top) :
    W k (n + j) = false := by
  rw [W_eq_false_iff]
  rcases after_top_label k n j hj1 hjk htop with h | h <;> simp [h]

private lemma after_top_single_iff (k n j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (htop : L k n = Label.top) :
    L k (n + j) = Label.single j ↔
      ∀ y : ℕ, y ∈ collectA 1 ((LHist k (n + j - 1)).take k) → y = j := by
  have hsucc : n + j = (n + j - 1) + 1 := by omega
  rw [hsucc, L_eq_single_iff_collectA]
  constructor
  · intro h y hy
    exact (h y).mp hy
  · intro h y
    refine ⟨h y, ?_⟩
    intro hyj
    rw [hyj]
    exact after_top_mem k n j hj1 hjk htop

private lemma exists_gt_W_true (k : ℕ) (hk3 : 3 ≤ k) :
    ∀ M0 : ℕ, ∃ x : ℕ, M0 < x ∧ W k x = true := by
  by_contra hnot
  push_neg at hnot
  have hP : ∃ m : ℕ, ∀ x : ℕ, m < x → W k x = false := by
    rcases hnot with ⟨M0, hM0⟩
    refine ⟨M0, fun x hx => ?_⟩
    cases hW : W k x with
    | false => rfl
    | true => exact absurd hW (hM0 x hx)
  let M : ℕ := Nat.find hP
  have hM_after : ∀ x : ℕ, M < x → W k x = false := Nat.find_spec hP
  have hM_top : L k M = Label.top := by
    rw [← W_eq_true_iff]
    cases hM0 : M with
    | zero =>
      rw [W_eq_true_iff]; rfl
    | succ m' =>
      have hmin : ¬ (∀ x : ℕ, m' < x → W k x = false) :=
        Nat.find_min hP (by omega)
      push_neg at hmin
      rcases hmin with ⟨x, hxm, hWx⟩
      have hxeq : x = M := by
        by_contra hne
        have hlt : M < x := by omega
        exact hWx (hM_after x hlt)
      rw [hxeq, hM0] at hWx
      cases hW : W k (m' + 1) with
      | true => rfl
      | false => exact absurd hW hWx
  have hS2 : ∀ n : ℕ, M + 1 ≤ n → ∀ x : ℕ, 1 ≤ x → x ≤ k →
      L k n = Label.single x → x ∣ (n - M) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn x hx1 hxk hLx
      by_cases hle : n ≤ M + k
      · have hj1 : 1 ≤ n - M := by omega
        have hjk : n - M ≤ k := by omega
        have hadd : M + (n - M) = n := by omega
        have hlbl := after_top_label k M (n - M) hj1 hjk hM_top
        rw [hadd, hLx] at hlbl
        rcases hlbl with hs | hb
        · have hxeq : x = n - M := Label.single.inj hs
          rw [hxeq]
        · cases hb
      · have hn1 : n = (n - 1) + 1 := by omega
        rw [hn1, L_eq_single_iff_collectA] at hLx
        have hmem : x ∈ collectA 1 ((LHist k (n - 1)).take k) := (hLx x).mpr rfl
        rw [mem_collectA_LHist_take] at hmem
        rcases hmem with ⟨_, _, _, hprev⟩
        have hsub : n - 1 + 1 - x = n - x := by omega
        rw [hsub] at hprev
        rcases hprev with htop' | hsingle'
        · have hf := hM_after (n - x) (by omega)
          rw [W_eq_false_iff] at hf
          exact absurd htop' hf
        · have hdvd : x ∣ (n - x - M) := ih (n - x) (by omega) (by omega) x hx1 hxk hsingle'
          have hdecomp : n - M = (n - x - M) + x := by omega
          rw [hdecomp]
          exact dvd_add hdvd (dvd_refl x)
  have hS3 : ∀ n : ℕ, M + 2 ≤ n → L k n ≠ Label.single 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hL1
      by_cases h2 : n = M + 2
      · subst h2
        have hlbl := after_top_label k M 2 (by omega) (by omega) hM_top
        rw [hL1] at hlbl
        rcases hlbl with hs | hb
        · have : (1 : ℕ) = 2 := Label.single.inj hs
          omega
        · cases hb
      · have hn1 : n = (n - 1) + 1 := by omega
        rw [hn1, L_eq_single_iff_collectA] at hL1
        have hmem : 1 ∈ collectA 1 ((LHist k (n - 1)).take k) := (hL1 1).mpr rfl
        rw [mem_collectA_LHist_take] at hmem
        rcases hmem with ⟨_, _, _, hprev⟩
        have hsub : n - 1 + 1 - 1 = n - 1 := by omega
        rw [hsub] at hprev
        rcases hprev with htop' | hsingle'
        · have hf := hM_after (n - 1) (by omega)
          rw [W_eq_false_iff] at hf
          exact absurd htop' hf
        · exact ih (n - 1) (by omega) (by omega) hsingle'
  let L0 : ℕ := k.factorial
  have hL0_ge : k ≤ L0 := Nat.self_le_factorial k
  have htop_star : L k (M + L0 + 1) = Label.top := by
    apply L_eq_top_of_forall_not_mem
    intro x hx
    rw [mem_collectA_LHist_take] at hx
    rcases hx with ⟨hx1, hxk, _, hprev⟩
    have hgtM : M < M + L0 + 1 - x := by omega
    rcases hprev with htop' | hsingle'
    · have hf := hM_after (M + L0 + 1 - x) hgtM
      rw [W_eq_false_iff] at hf
      exact absurd htop' hf
    · by_cases hx_eq1 : x = 1
      · subst hx_eq1
        exact hS3 (M + L0 + 1 - 1) (by omega) hsingle'
      · have hdvd1 : x ∣ (M + L0 + 1 - x - M) :=
          hS2 (M + L0 + 1 - x) (by omega) x hx1 hxk hsingle'
        have heq1 : M + L0 + 1 - x - M = (L0 - x) + 1 := by omega
        rw [heq1] at hdvd1
        have hdvd_L0 : x ∣ L0 := Nat.dvd_factorial (by omega) hxk
        have hdvd_sub : x ∣ (L0 - x) := Nat.dvd_sub' hdvd_L0 (dvd_refl x)
        have hdvd_one : x ∣ 1 := by
          have h := Nat.dvd_sub' hdvd1 hdvd_sub
          simpa using h
        have hle1 : x ≤ 1 := Nat.le_of_dvd (by omega) hdvd_one
        omega
  have hf_star := hM_after (M + L0 + 1) (by omega)
  rw [W_eq_false_iff] at hf_star
  exact hf_star htop_star

private noncomputable def enumOnePos (k : ℕ) (hk3 : 3 ≤ k) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.find (exists_gt_W_true k hk3 (enumOnePos k hk3 i))

private lemma enumOnePos_W (k : ℕ) (hk3 : 3 ≤ k) (i : ℕ) :
    W k (enumOnePos k hk3 i) = true := by
  cases i with
  | zero =>
    rw [enumOnePos, W_eq_true_iff]; rfl
  | succ i =>
    exact (Nat.find_spec (exists_gt_W_true k hk3 (enumOnePos k hk3 i))).2

private lemma enumOnePos_lt_succ (k : ℕ) (hk3 : 3 ≤ k) (i : ℕ) :
    enumOnePos k hk3 i < enumOnePos k hk3 (i + 1) :=
  (Nat.find_spec (exists_gt_W_true k hk3 (enumOnePos k hk3 i))).1

private lemma enumOnePos_strictMono (k : ℕ) (hk3 : 3 ≤ k) :
    StrictMono (enumOnePos k hk3) :=
  strictMono_nat_of_lt_succ (enumOnePos_lt_succ k hk3)

private lemma enumOnePos_no_between (k : ℕ) (hk3 : 3 ≤ k) (i t : ℕ)
    (h1 : enumOnePos k hk3 i < t) (h2 : t < enumOnePos k hk3 (i + 1)) :
    W k t = false := by
  have hnot := Nat.find_min (exists_gt_W_true k hk3 (enumOnePos k hk3 i)) h2
  cases hW : W k t with
  | false => rfl
  | true => exact absurd ⟨h1, hW⟩ hnot

private lemma enumOnePos_mem_iff (k : ℕ) (hk3 : 3 ≤ k) (x : ℕ) :
    W k x = true ↔ ∃ i : ℕ, enumOnePos k hk3 i = x := by
  constructor
  · intro hWx
    have hex : ∃ j : ℕ, x < enumOnePos k hk3 j := by
      refine ⟨x + 1, ?_⟩
      have hle : x + 1 ≤ enumOnePos k hk3 (x + 1) := (enumOnePos_strictMono k hk3).id_le (x + 1)
      omega
    let j : ℕ := Nat.find hex
    have hj_gt : x < enumOnePos k hk3 j := Nat.find_spec hex
    cases hj0 : j with
    | zero =>
      rw [hj0, enumOnePos] at hj_gt
      omega
    | succ i =>
      have hi_le : enumOnePos k hk3 i ≤ x := by
        have hmin := Nat.find_min hex (by omega : i < j)
        omega
      by_cases heq : enumOnePos k hk3 i = x
      · exact ⟨i, heq⟩
      · have hlt : enumOnePos k hk3 i < x := by omega
        have hlt2 : x < enumOnePos k hk3 (i + 1) := by rw [← hj0]; exact hj_gt
        have hf := enumOnePos_no_between k hk3 i x hlt hlt2
        rw [hWx] at hf
        cases hf
  · rintro ⟨i, rfl⟩
    exact enumOnePos_W k hk3 i

private lemma isPeriodFrom_mul {α : Type*} {f : ℕ → α} {p t : ℕ}
    (hper : IsPeriodFrom f p t) (q : ℕ) :
    ∀ x : ℕ, p ≤ x → f (x + q * t) = f x := by
  induction q with
  | zero =>
    intro x _
    simp
  | succ q ih =>
    intro x hx
    have hadd : x + (q + 1) * t = (x + q * t) + t := by ring
    rw [hadd, hper (x + q * t) (by omega), ih x hx]

theorem L0004a2 : L0004a2.Stmt := by
  intro k hk3 hk_odd pk hgap
  let m : ℕ := (k + 1) / 2
  have hm_eq : 2 * m = k + 1 := by omega
  have hm_ge2 : 2 ≤ m := by omega
  have hm_lt : m - 1 < k := by omega
  let n : ℕ → ℕ := enumOnePos k hk3
  have hn_mono : StrictMono n := enumOnePos_strictMono k hk3
  have hn_mem : ∀ x : ℕ, W k x = true ↔ ∃ i : ℕ, n i = x := enumOnePos_mem_iff k hk3
  have hn_top : ∀ i : ℕ, L k (n i) = Label.top := fun i =>
    (W_eq_true_iff k (n i)).mp (enumOnePos_W k hk3 i)
  have hn_between : ∀ i t : ℕ, n i < t → t < n (i + 1) → W k t = false :=
    enumOnePos_no_between k hk3
  let S : ℕ → (Fin k → Bool) :=
    fun i idx => decide (L k (n i + (idx.val + 1)) = Label.single (idx.val + 1))
  have hS8 : ∀ i y : ℕ,
      y ∈ collectA 1 ((LHist k (n i + k)).take k) ↔
        y = m ∧ S i ⟨m - 1, hm_lt⟩ = true := by
    intro i y
    rw [mem_collectA_LHist_take]
    constructor
    · rintro ⟨hy1, hyk, _, hlbl⟩
      let j : ℕ := k + 1 - y
      have hj1 : 1 ≤ j := by omega
      have hjk : j ≤ k := by omega
      have hsub : n i + k + 1 - y = n i + j := by omega
      rw [hsub] at hlbl
      have hLj := after_top_label k (n i) j hj1 hjk (hn_top i)
      rcases hlbl with htop | hsingle
      · rcases hLj with h | h <;> rw [h] at htop <;> cases htop
      · rcases hLj with hs | hb
        · rw [hs] at hsingle
          have hjeq : j = y := Label.single.inj hsingle
          have hym : y = m := by omega
          have hjm : j = m := by omega
          rw [hjm] at hs
          refine ⟨hym, ?_⟩
          dsimp only [S]
          have hm1 : m - 1 + 1 = m := by omega
          rw [hm1, hs]
          simp
        · rw [hb] at hsingle; cases hsingle
    · rintro ⟨rfl, hSm⟩
      refine ⟨by omega, by omega, by omega, ?_⟩
      dsimp only [S] at hSm
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1] at hSm
      have hLm : L k (n i + m) = Label.single m := of_decide_eq_true hSm
      have hsub : n i + k + 1 - m = n i + m := by omega
      rw [hsub, hLm]
      right; rfl
  have hS9_D : ∀ i : ℕ, pk ≤ n i → S i ⟨m - 1, hm_lt⟩ = true →
      L k (n i + k + 1) = Label.single m ∧ n (i + 1) - n i = k + 2 := by
    intro i hpk hSm
    have hL1 : L k (n i + k + 1) = Label.single m := by
      rw [L_eq_single_iff_collectA]
      intro y
      rw [hS8 i y]
      exact ⟨fun h => h.1, fun h => ⟨h, hSm⟩⟩
    have hW1 : W k (n i + k + 1) = false := by
      rw [W_eq_false_iff, hL1]; simp
    have hstep := hgap (n i) (n (i + 1)) hpk (hn_mono (by omega : i < i + 1))
      (enumOnePos_W k hk3 i) (enumOnePos_W k hk3 (i + 1)) (hn_between i)
    rcases hstep with h1 | h2
    · have heq : n (i + 1) = n i + k + 1 := by
        have := hn_mono (by omega : i < i + 1); omega
      have hWt : W k (n (i + 1)) = true := enumOnePos_W k hk3 (i + 1)
      rw [heq, hW1] at hWt
      cases hWt
    · exact ⟨hL1, h2⟩
  have hS9_E : ∀ i : ℕ, S i ⟨m - 1, hm_lt⟩ = false →
      L k (n i + k + 1) = Label.top ∧ n (i + 1) - n i = k + 1 := by
    intro i hSm
    have hL1 : L k (n i + k + 1) = Label.top := by
      apply L_eq_top_of_forall_not_mem
      intro y hy
      have htrue := ((hS8 i y).mp hy).2
      rw [hSm] at htrue
      cases htrue
    have hW1 : W k (n i + k + 1) = true := (W_eq_true_iff k _).mpr hL1
    have hlt_ni : n i < n (i + 1) := hn_mono (by omega : i < i + 1)
    have hge : n i + k + 1 ≤ n (i + 1) := by
      by_contra hlt
      have hj1 : 1 ≤ n (i + 1) - n i := by omega
      have hjk : n (i + 1) - n i ≤ k := by omega
      have hf := after_top_W_false k (n i) (n (i + 1) - n i) hj1 hjk (hn_top i)
      have hadd : n i + (n (i + 1) - n i) = n (i + 1) := by omega
      have hWt : W k (n (i + 1)) = true := enumOnePos_W k hk3 (i + 1)
      rw [hadd, hWt] at hf
      cases hf
    have hle : n (i + 1) ≤ n i + k + 1 := by
      by_contra hgt
      have hf := hn_between i (n i + k + 1) (by omega) (by omega)
      rw [hW1] at hf
      cases hf
    exact ⟨hL1, by omega⟩
  have hTrans_D : ∀ i : ℕ, pk ≤ n i → S i ⟨m - 1, hm_lt⟩ = true →
      S (i + 1) = L0004a2.FD k (S i) := by
    intro i hpk hSm
    rcases hS9_D i hpk hSm with ⟨hL_mid, hdiff⟩
    have hn_succ : n (i + 1) = n i + k + 2 := by
      have := hn_mono (by omega : i < i + 1); omega
    have hval : ∀ j : ℕ, 1 ≤ j → j ≤ k →
        decide (L k (n (i + 1) + j) = Label.single j) = L0004a2.FDVal k (S i) j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hj1 hjk
        have hBD : ∀ x : ℕ, x ≠ j →
            (x ∈ collectA 1 ((LHist k (n (i + 1) + j - 1)).take k) ↔
              (x < j ∧ j = 2 * x ∧ L k (n (i + 1) + x) = Label.single x) ∨
              (x = j + 1 ∧ j = m - 1) ∨
              (j + 2 ≤ x ∧ x ≤ k ∧ j % 2 = 1 ∧ x = m + (j + 1) / 2 ∧
                L k (n i + x) = Label.single x)) := by
          intro x hxj
          rw [mem_collectA_LHist_take]
          constructor
          · rintro ⟨hx1, hxk, _, hlbl⟩
            have hpos_sub : n (i + 1) + j - 1 + 1 - x = n (i + 1) + j - x := by omega
            rw [hpos_sub] at hlbl
            by_cases hxlt : x < j
            · left
              let r : ℕ := j - x
              have hr1 : 1 ≤ r := by omega
              have hrk : r ≤ k := by omega
              have hsub : n (i + 1) + j - x = n (i + 1) + r := by omega
              rw [hsub] at hlbl
              have hLr := after_top_label k (n (i + 1)) r hr1 hrk (hn_top (i + 1))
              rcases hlbl with htop | hsingle
              · rcases hLr with h | h <;> rw [h] at htop <;> cases htop
              · rcases hLr with hs | hb
                · rw [hs] at hsingle
                  have hreq : r = x := Label.single.inj hsingle
                  rw [hreq] at hs
                  exact ⟨hxlt, by omega, hs⟩
                · rw [hb] at hsingle; cases hsingle
            · by_cases hxe : x = j + 1
              · right; left
                have hsub : n (i + 1) + j - x = n i + k + 1 := by omega
                rw [hsub, hL_mid] at hlbl
                rcases hlbl with htop | hsingle
                · cases htop
                · have hmeq : m = x := Label.single.inj hsingle
                  exact ⟨hxe, by omega⟩
              · right; right
                have hxge : j + 2 ≤ x := by omega
                let t : ℕ := k + 2 + j - x
                have ht1 : 1 ≤ t := by omega
                have htk : t ≤ k := by omega
                have hsub : n (i + 1) + j - x = n i + t := by omega
                rw [hsub] at hlbl
                have hLt := after_top_label k (n i) t ht1 htk (hn_top i)
                rcases hlbl with htop | hsingle
                · rcases hLt with h | h <;> rw [h] at htop <;> cases htop
                · rcases hLt with hs | hb
                  · rw [hs] at hsingle
                    have hteq : t = x := Label.single.inj hsingle
                    rw [hteq] at hs
                    exact ⟨hxge, hxk, by omega, by omega, hs⟩
                  · rw [hb] at hsingle; cases hsingle
          · rintro (⟨hxlt, hj2x, hLx⟩ | ⟨rfl, hjm⟩ | ⟨hxge, hxk, hjodd, hxeq, hLx⟩)
            · refine ⟨by omega, by omega, by omega, ?_⟩
              have hsub : n (i + 1) + j - 1 + 1 - x = n (i + 1) + x := by omega
              rw [hsub, hLx]; right; rfl
            · refine ⟨by omega, by omega, by omega, ?_⟩
              have hsub : n (i + 1) + j - 1 + 1 - (j + 1) = n i + k + 1 := by omega
              rw [hsub, hL_mid]; right; congr 1; omega
            · refine ⟨by omega, hxk, by omega, ?_⟩
              have hsub : n (i + 1) + j - 1 + 1 - x = n i + x := by omega
              rw [hsub, hLx]; right; rfl
        rw [L0004a2.FDVal]
        have hj0 : ¬ j = 0 := by omega
        simp only [hj0, ↓reduceDIte]
        by_cases hjk_eq : j = k
        · rw [if_pos hjk_eq, decide_eq_true_eq]
          rw [after_top_single_iff k (n (i + 1)) j hj1 hjk (hn_top (i + 1))]
          intro x hx
          by_contra hne
          have h := (hBD x hne).mp hx
          rcases h with ⟨_, hj2x, _⟩ | ⟨_, hjm⟩ | ⟨hxge, hxk, _, _, _⟩ <;> omega
        · simp only [hjk_eq, ↓reduceIte]
          by_cases hjm_eq : j = m - 1
          · subst hjm_eq
            simp only [↓reduceIte, decide_eq_false_iff_not]
            intro hsingle
            have hiff := (after_top_single_iff k (n (i + 1)) (m - 1) (by omega) (by omega)
              (hn_top (i + 1))).mp hsingle
            have hmem : m ∈ collectA 1 ((LHist k (n (i + 1) + (m - 1) - 1)).take k) :=
              (hBD m (by omega)).mpr (Or.inr (Or.inl ⟨by omega, rfl⟩))
            have heq := hiff m hmem
            omega
          · simp only [hjm_eq, ↓reduceIte]
            by_cases hjodd : j % 2 = 1
            · simp only [hjodd, ↓reduceIte]
              have hidx_lt : (k + 1) / 2 + (j + 1) / 2 - 1 < k := by omega
              simp only [hidx_lt, ↓reduceDIte]
              have hidx_val : (k + 1) / 2 + (j + 1) / 2 - 1 + 1 = m + (j + 1) / 2 := by omega
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq, Bool.not_eq_true', S, decide_eq_false_iff_not, hidx_val]
              rw [after_top_single_iff k (n (i + 1)) j hj1 hjk (hn_top (i + 1))]
              constructor
              · intro hall hLx
                have hmem : m + (j + 1) / 2 ∈ collectA 1 ((LHist k (n (i + 1) + j - 1)).take k) :=
                  (hBD (m + (j + 1) / 2) (by omega)).mpr
                    (Or.inr (Or.inr ⟨by omega, by omega, hjodd, rfl, hLx⟩))
                have heq := hall (m + (j + 1) / 2) hmem
                omega
              · intro hnot x hx
                by_contra hne
                have h := (hBD x hne).mp hx
                rcases h with ⟨_, hj2x, _⟩ | ⟨_, hjm⟩ | ⟨_, _, _, hxeq, hLx⟩
                · omega
                · exact hjm_eq hjm
                · subst hxeq; exact hnot hLx
            · simp only [hjodd, ↓reduceIte]
              have ha1 : 1 ≤ j / 2 := by omega
              have hak : j / 2 ≤ k := by omega
              have hih := ih (j / 2) (by omega) ha1 hak
              rw [← hih]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
              rw [after_top_single_iff k (n (i + 1)) j hj1 hjk (hn_top (i + 1))]
              constructor
              · intro hall hLa
                have hmem : j / 2 ∈ collectA 1 ((LHist k (n (i + 1) + j - 1)).take k) :=
                  (hBD (j / 2) (by omega)).mpr (Or.inl ⟨by omega, by omega, hLa⟩)
                have heq := hall (j / 2) hmem
                omega
              · intro hnot x hx
                by_contra hne
                have h := (hBD x hne).mp hx
                rcases h with ⟨_, hj2x, hLx⟩ | ⟨_, hjm⟩ | ⟨_, _, hodd', _, _⟩
                · have hxa : x = j / 2 := by omega
                  subst hxa; exact hnot hLx
                · exact hjm_eq hjm
                · exact hjodd hodd'
    funext idx
    exact hval (idx.val + 1) (by omega) (by omega)
  have hTrans_E : ∀ i : ℕ, S i ⟨m - 1, hm_lt⟩ = false →
      S (i + 1) = L0004a2.FE k (S i) := by
    intro i hSm
    rcases hS9_E i hSm with ⟨_, hdiff⟩
    have hn_succ : n (i + 1) = n i + k + 1 := by
      have := hn_mono (by omega : i < i + 1); omega
    have hval : ∀ j : ℕ, 1 ≤ j → j ≤ k →
        decide (L k (n (i + 1) + j) = Label.single j) = L0004a2.FEVal k (S i) j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hj1 hjk
        have hBE : ∀ x : ℕ, x ≠ j →
            (x ∈ collectA 1 ((LHist k (n (i + 1) + j - 1)).take k) ↔
              (x < j ∧ j = 2 * x ∧ L k (n (i + 1) + x) = Label.single x) ∨
              (j + 1 ≤ x ∧ x ≤ k ∧ j % 2 = 0 ∧ x = m + j / 2 ∧
                L k (n i + x) = Label.single x)) := by
          intro x hxj
          rw [mem_collectA_LHist_take]
          constructor
          · rintro ⟨hx1, hxk, _, hlbl⟩
            have hpos_sub : n (i + 1) + j - 1 + 1 - x = n (i + 1) + j - x := by omega
            rw [hpos_sub] at hlbl
            by_cases hxlt : x < j
            · left
              let r : ℕ := j - x
              have hr1 : 1 ≤ r := by omega
              have hrk : r ≤ k := by omega
              have hsub : n (i + 1) + j - x = n (i + 1) + r := by omega
              rw [hsub] at hlbl
              have hLr := after_top_label k (n (i + 1)) r hr1 hrk (hn_top (i + 1))
              rcases hlbl with htop | hsingle
              · rcases hLr with h | h <;> rw [h] at htop <;> cases htop
              · rcases hLr with hs | hb
                · rw [hs] at hsingle
                  have hreq : r = x := Label.single.inj hsingle
                  rw [hreq] at hs
                  exact ⟨hxlt, by omega, hs⟩
                · rw [hb] at hsingle; cases hsingle
            · right
              have hxge : j + 1 ≤ x := by omega
              let t : ℕ := k + 1 + j - x
              have ht1 : 1 ≤ t := by omega
              have htk : t ≤ k := by omega
              have hsub : n (i + 1) + j - x = n i + t := by omega
              rw [hsub] at hlbl
              have hLt := after_top_label k (n i) t ht1 htk (hn_top i)
              rcases hlbl with htop | hsingle
              · rcases hLt with h | h <;> rw [h] at htop <;> cases htop
              · rcases hLt with hs | hb
                · rw [hs] at hsingle
                  have hteq : t = x := Label.single.inj hsingle
                  rw [hteq] at hs
                  exact ⟨hxge, hxk, by omega, by omega, hs⟩
                · rw [hb] at hsingle; cases hsingle
          · rintro (⟨hxlt, hj2x, hLx⟩ | ⟨hxge, hxk, hjeven, hxeq, hLx⟩)
            · refine ⟨by omega, by omega, by omega, ?_⟩
              have hsub : n (i + 1) + j - 1 + 1 - x = n (i + 1) + x := by omega
              rw [hsub, hLx]; right; rfl
            · refine ⟨by omega, hxk, by omega, ?_⟩
              have hsub : n (i + 1) + j - 1 + 1 - x = n i + x := by omega
              rw [hsub, hLx]; right; rfl
        rw [L0004a2.FEVal]
        have hj0 : ¬ j = 0 := by omega
        simp only [hj0, ↓reduceDIte]
        by_cases hjodd : j % 2 = 1
        · simp only [hjodd, ↓reduceIte, decide_eq_true_eq]
          rw [after_top_single_iff k (n (i + 1)) j hj1 hjk (hn_top (i + 1))]
          intro x hx
          by_contra hne
          have h := (hBE x hne).mp hx
          rcases h with ⟨_, hj2x, _⟩ | ⟨_, _, hjeven, _, _⟩ <;> omega
        · simp only [hjodd, ↓reduceIte]
          have hidx_lt : (k + 1) / 2 + j / 2 - 1 < k := by omega
          simp only [hidx_lt, ↓reduceDIte]
          have hidx_val : (k + 1) / 2 + j / 2 - 1 + 1 = m + j / 2 := by omega
          have ha1 : 1 ≤ j / 2 := by omega
          have hak : j / 2 ≤ k := by omega
          have hih := ih (j / 2) (by omega) ha1 hak
          rw [← hih]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', S,
            decide_eq_false_iff_not, hidx_val]
          rw [after_top_single_iff k (n (i + 1)) j hj1 hjk (hn_top (i + 1))]
          constructor
          · intro hall
            constructor
            · intro hLa
              have hmem : j / 2 ∈ collectA 1 ((LHist k (n (i + 1) + j - 1)).take k) :=
                (hBE (j / 2) (by omega)).mpr (Or.inl ⟨by omega, by omega, hLa⟩)
              have heq := hall (j / 2) hmem
              omega
            · intro hLma
              have hmem : m + j / 2 ∈ collectA 1 ((LHist k (n (i + 1) + j - 1)).take k) :=
                (hBE (m + j / 2) (by omega)).mpr
                  (Or.inr ⟨by omega, by omega, by omega, rfl, hLma⟩)
              have heq := hall (m + j / 2) hmem
              omega
          · rintro ⟨hnot1, hnot2⟩ x hx
            by_contra hne
            have h := (hBE x hne).mp hx
            rcases h with ⟨_, hj2x, hLx⟩ | ⟨_, _, _, hxeq, hLx⟩
            · have hxa : x = j / 2 := by omega
              subst hxa; exact hnot1 hLx
            · subst hxeq; exact hnot2 hLx
    funext idx
    exact hval (idx.val + 1) (by omega) (by omega)
  let I0 : ℕ := pk
  let G : (Fin k → Bool) → (Fin k → Bool) :=
    fun v => if v ⟨m - 1, hm_lt⟩ then L0004a2.FD k v else L0004a2.FE k v
  have hStepG : ∀ i : ℕ, I0 ≤ i → S (i + 1) = G (S i) := by
    intro i hi
    have hpk_i : pk ≤ n i := le_trans hi (hn_mono.id_le i)
    dsimp only [G]
    cases hSm : S i ⟨m - 1, hm_lt⟩ with
    | true =>
      simp only [↓reduceIte]
      exact hTrans_D i hpk_i hSm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hTrans_E i hSm
  have hS_per : ∃ p t : ℕ, 0 < t ∧ IsPeriodFrom S p t := by
    obtain ⟨r1, r2, hne, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun r : ℕ => S (I0 + r))
    have hex : ∃ a b : ℕ, a < b ∧ S (I0 + a) = S (I0 + b) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨r1, r2, hlt, heq⟩
      · exact ⟨r2, r1, hgt, heq.symm⟩
    rcases hex with ⟨a, b, hab, hSab⟩
    refine ⟨I0 + a, b - a, by omega, ?_⟩
    have hind : ∀ d : ℕ, S (I0 + a + d + (b - a)) = S (I0 + a + d) := by
      intro d
      induction d with
      | zero =>
        have h1 : I0 + a + 0 + (b - a) = I0 + b := by omega
        have h2 : I0 + a + 0 = I0 + a := by omega
        rw [h1, h2, hSab]
      | succ d ih =>
        have h1 : I0 + a + (d + 1) + (b - a) = (I0 + a + d + (b - a)) + 1 := by omega
        have h2 : I0 + a + (d + 1) = (I0 + a + d) + 1 := by omega
        rw [h1, h2, hStepG _ (by omega), hStepG _ (by omega), ih]
    intro i hi
    have heqi : i = I0 + a + (i - (I0 + a)) := by omega
    rw [heqi]
    exact hind (i - (I0 + a))
  have hN_le : ((Finset.Ico (P0 k) (P0 k + T0 k)).filter (fun x : ℕ => W k x = true)).card ≤
      minPeriod S := by
    have hS_set_ne : { t : ℕ | 0 < t ∧ ∃ p : ℕ, IsPeriodFrom S p t }.Nonempty := by
      rcases hS_per with ⟨p, t, ht, hp⟩
      exact ⟨t, ht, p, hp⟩
    have hNS_mem := Nat.sInf_mem hS_set_ne
    let NS : ℕ := minPeriod S
    have hNS_pos : 0 < NS := hNS_mem.1
    have hPS_ne : { p : ℕ | IsPeriodFrom S p NS }.Nonempty := hNS_mem.2
    let PS : ℕ := minPreperiod S
    have hPS_per : IsPeriodFrom S PS NS := Nat.sInf_mem hPS_ne
    let i0 : ℕ := max I0 PS
    let TS : ℕ := n (i0 + NS) - n i0
    have hTS_pos : 0 < TS := by
      have := hn_mono (by omega : i0 < i0 + NS)
      omega
    have hS17 : ∀ d : ℕ, n (i0 + d + NS) = n (i0 + d) + TS := by
      intro d
      induction d with
      | zero =>
        have hle := hn_mono.monotone (by omega : i0 ≤ i0 + NS)
        dsimp only [TS]
        simp only [Nat.add_zero]
        omega
      | succ d ih =>
        have hSeq : S (i0 + d + NS) = S (i0 + d) := hPS_per (i0 + d) (by omega)
        have hpk1 : pk ≤ n (i0 + d) := le_trans (by omega : I0 ≤ i0 + d) (hn_mono.id_le _)
        have hpk2 : pk ≤ n (i0 + d + NS) :=
          le_trans (by omega : I0 ≤ i0 + d + NS) (hn_mono.id_le _)
        have hdiff_eq : n (i0 + d + NS + 1) - n (i0 + d + NS) =
            n (i0 + d + 1) - n (i0 + d) := by
          cases hSm : S (i0 + d) ⟨m - 1, hm_lt⟩ with
          | true =>
            have hSm2 : S (i0 + d + NS) ⟨m - 1, hm_lt⟩ = true := by rw [hSeq, hSm]
            rw [(hS9_D _ hpk2 hSm2).2, (hS9_D _ hpk1 hSm).2]
          | false =>
            have hSm2 : S (i0 + d + NS) ⟨m - 1, hm_lt⟩ = false := by rw [hSeq, hSm]
            rw [(hS9_E _ hSm2).2, (hS9_E _ hSm).2]
        have h1 : i0 + (d + 1) + NS = i0 + d + NS + 1 := by omega
        have h2 : i0 + (d + 1) = i0 + d + 1 := by omega
        have hlt1 := hn_mono (by omega : i0 + d < i0 + d + 1)
        have hlt2 := hn_mono (by omega : i0 + d + NS < i0 + d + NS + 1)
        rw [h1, h2]
        omega
    have hW_per : IsPeriodFrom (W k) (n i0) TS := by
      intro x hx
      apply Bool.eq_iff_iff.mpr
      rw [hn_mem (x + TS), hn_mem x]
      constructor
      · rintro ⟨j, hj⟩
        have hge_j : i0 + NS ≤ j := by
          by_contra hlt
          have h1 : n j < n (i0 + NS) := hn_mono (by omega : j < i0 + NS)
          have h2 : n (i0 + NS) = n i0 + TS := by
            have := hS17 0; simpa using this
          omega
        refine ⟨j - NS, ?_⟩
        have h1 := hS17 (j - NS - i0)
        have h2 : i0 + (j - NS - i0) + NS = j := by omega
        have h3 : i0 + (j - NS - i0) = j - NS := by omega
        rw [h2, h3] at h1
        omega
      · rintro ⟨i, hi⟩
        have hge_i : i0 ≤ i := by
          by_contra hlt
          have h1 : n i < n i0 := hn_mono (by omega : i < i0)
          omega
        refine ⟨i + NS, ?_⟩
        have h1 := hS17 (i - i0)
        have h2 : i0 + (i - i0) + NS = i + NS := by omega
        have h3 : i0 + (i - i0) = i := by omega
        rw [h2, h3] at h1
        omega
    have hW_set_ne : { t : ℕ | 0 < t ∧ ∃ p : ℕ, IsPeriodFrom (W k) p t }.Nonempty :=
      ⟨TS, hTS_pos, n i0, hW_per⟩
    have hT0_mem := Nat.sInf_mem hW_set_ne
    have hT0_pos : 0 < T0 k := hT0_mem.1
    have hP0_per : IsPeriodFrom (W k) (P0 k) (T0 k) := Nat.sInf_mem hT0_mem.2
    have hT0_le_TS : T0 k ≤ TS :=
      Nat.sInf_le ⟨hTS_pos, n i0, hW_per⟩
    let i1 : ℕ := max i0 (P0 k)
    have hi0_le_i1 : i0 ≤ i1 := le_max_left _ _
    have hP0_le_ni1 : P0 k ≤ n i1 := le_trans (le_max_right i0 (P0 k)) (hn_mono.id_le i1)
    let rem : ℕ := (n i1 - P0 k) % T0 k
    let q0 : ℕ := (n i1 - P0 k) / T0 k
    have hdiv : n i1 - P0 k = q0 * T0 k + rem := by
      have h := Nat.div_add_mod (n i1 - P0 k) (T0 k)
      rw [Nat.mul_comm] at h
      exact h.symm
    have hrem_lt : rem < T0 k := Nat.mod_lt _ hT0_pos
    let shift : ℕ → ℕ := fun y =>
      if P0 k + rem ≤ y then y + q0 * T0 k else y + (q0 + 1) * T0 k
    have hshift_bounds : ∀ y : ℕ, P0 k ≤ y → y < P0 k + T0 k →
        n i1 ≤ shift y ∧ shift y < n i1 + T0 k := by
      intro y hy1 hy2
      dsimp only [shift]
      split_ifs with h
      · constructor <;> omega
      · have hmul : (q0 + 1) * T0 k = q0 * T0 k + T0 k := by rw [Nat.add_mul, one_mul]
        rw [hmul]
        constructor <;> omega
    have hshift_W : ∀ y : ℕ, P0 k ≤ y → W k (shift y) = W k y := by
      intro y hy1
      dsimp only [shift]
      split_ifs
      · exact isPeriodFrom_mul hP0_per q0 y hy1
      · exact isPeriodFrom_mul hP0_per (q0 + 1) y hy1
    have hshift_mod : ∀ y : ℕ, P0 k ≤ y → y < P0 k + T0 k →
        (shift y - P0 k) % T0 k = y - P0 k := by
      intro y hy1 hy2
      dsimp only [shift]
      split_ifs
      · have hsub : y + q0 * T0 k - P0 k = (y - P0 k) + T0 k * q0 := by
          have : q0 * T0 k = T0 k * q0 := Nat.mul_comm _ _
          omega
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · have hsub : y + (q0 + 1) * T0 k - P0 k = (y - P0 k) + T0 k * (q0 + 1) := by
          have : (q0 + 1) * T0 k = T0 k * (q0 + 1) := Nat.mul_comm _ _
          omega
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    let dom := (Finset.Ico (P0 k) (P0 k + T0 k)).filter (fun x : ℕ => W k x = true)
    let f : ℕ → ℕ := fun y =>
      if h : ∃ j : ℕ, n j = shift y then Nat.find h - i1 else 0
    have hf_sub : dom.image f ⊆ Finset.range NS := by
      intro d hd
      rw [Finset.mem_image] at hd
      rcases hd with ⟨y, hy, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Ico] at hy
      rcases hy with ⟨⟨hy1, hy2⟩, hWy⟩
      have hWsy : W k (shift y) = true := by rw [hshift_W y hy1, hWy]
      have hex : ∃ j : ℕ, n j = shift y := (hn_mem (shift y)).mp hWsy
      dsimp only [f]
      rw [dif_pos hex]
      have hj_eq : n (Nat.find hex) = shift y := Nat.find_spec hex
      rcases hshift_bounds y hy1 hy2 with ⟨hb1, hb2⟩
      have hni1_TS : n (i1 + NS) = n i1 + TS := by
        have h1 := hS17 (i1 - i0)
        have h2 : i0 + (i1 - i0) + NS = i1 + NS := by omega
        have h3 : i0 + (i1 - i0) = i1 := by omega
        rw [h2, h3] at h1
        exact h1
      have hj_lt : Nat.find hex < i1 + NS := by
        by_contra hge
        have hle := hn_mono.monotone (by omega : i1 + NS ≤ Nat.find hex)
        omega
      rw [Finset.mem_range]
      omega
    have hf_inj : Set.InjOn f dom := by
      intro y1 hy1 y2 hy2 hfeq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hy1 hy2
      rcases hy1 with ⟨⟨hy1a, hy1b⟩, hWy1⟩
      rcases hy2 with ⟨⟨hy2a, hy2b⟩, hWy2⟩
      have hex1 : ∃ j : ℕ, n j = shift y1 :=
        (hn_mem (shift y1)).mp (by rw [hshift_W y1 hy1a, hWy1])
      have hex2 : ∃ j : ℕ, n j = shift y2 :=
        (hn_mem (shift y2)).mp (by rw [hshift_W y2 hy2a, hWy2])
      dsimp only [f] at hfeq
      rw [dif_pos hex1, dif_pos hex2] at hfeq
      have hj1_eq : n (Nat.find hex1) = shift y1 := Nat.find_spec hex1
      have hj2_eq : n (Nat.find hex2) = shift y2 := Nat.find_spec hex2
      have hj1_ge : i1 ≤ Nat.find hex1 := by
        by_contra hlt
        have h1 := hn_mono (by omega : Nat.find hex1 < i1)
        have h2 := (hshift_bounds y1 hy1a hy1b).1
        omega
      have hj2_ge : i1 ≤ Nat.find hex2 := by
        by_contra hlt
        have h1 := hn_mono (by omega : Nat.find hex2 < i1)
        have h2 := (hshift_bounds y2 hy2a hy2b).1
        omega
      have hjeq : Nat.find hex1 = Nat.find hex2 := by omega
      have hsy_eq : shift y1 = shift y2 := by rw [← hj1_eq, ← hj2_eq, hjeq]
      have hmod1 := hshift_mod y1 hy1a hy1b
      have hmod2 := hshift_mod y2 hy2a hy2b
      rw [hsy_eq] at hmod1
      omega
    calc
      dom.card = (dom.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Finset.range NS).card := Finset.card_le_card hf_sub
      _ = NS := Finset.card_range NS
  refine ⟨n, hn_mono, hn_mem, ?_, hS_per, hN_le⟩
  intro i hpk
  exact ⟨fun hSm => ⟨(hS9_D i hpk hSm).2, hTrans_D i hpk hSm⟩,
         fun hSm => ⟨(hS9_E i hSm).2, hTrans_E i hSm⟩⟩

end NimD
