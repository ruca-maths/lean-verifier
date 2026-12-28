import NimD.Defs
import NimD.Statements.L0001a2

namespace NimD

private def LabelBound (k : ℕ) : Label → Prop
  | Label.top => True
  | Label.bot => True
  | Label.single q => q ≤ k

private def toFinLabel (k : ℕ) : Label → Option (Option (Fin (k + 1)))
  | Label.top => none
  | Label.bot => some none
  | Label.single q => if h : q < k + 1 then some (some ⟨q, h⟩) else some none

private lemma toFinLabel_inj {k : ℕ} {a b : Label}
    (ha : LabelBound k a) (hb : LabelBound k b)
    (h : toFinLabel k a = toFinLabel k b) : a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | bot => simp [toFinLabel] at h
    | single q =>
      have hq : q < k + 1 := Nat.lt_succ_of_le hb
      simp [toFinLabel, hq] at h
  | bot =>
    cases b with
    | top => simp [toFinLabel] at h
    | bot => rfl
    | single q =>
      have hq : q < k + 1 := Nat.lt_succ_of_le hb
      simp [toFinLabel, hq] at h
  | single q1 =>
    have hq1 : q1 < k + 1 := Nat.lt_succ_of_le ha
    cases b with
    | top => simp [toFinLabel, hq1] at h
    | bot => simp [toFinLabel, hq1] at h
    | single q2 =>
      have hq2 : q2 < k + 1 := Nat.lt_succ_of_le hb
      simp [toFinLabel, hq1, hq2] at h
      simpa using h

private lemma collectA_mem_bound (x : ℕ) (l : List Label) (q : ℕ)
    (hq : q ∈ collectA x l) : q < x + l.length := by
  induction l generalizing x with
  | nil => simp [collectA] at hq
  | cons lbl rest ih =>
    simp only [collectA] at hq
    cases lbl with
    | top =>
      simp only [List.mem_cons] at hq
      rcases hq with rfl | htail
      · simp only [List.length_cons]; omega
      · have hih := ih (x + 1) htail
        simp only [List.length_cons]; omega
    | single r =>
      dsimp only at hq
      split_ifs at hq with hr
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | htail
        · simp only [List.length_cons]; omega
        · have hih := ih (x + 1) htail
          simp only [List.length_cons]; omega
      · have hih := ih (x + 1) hq
        simp only [List.length_cons]; omega
    | bot =>
      have hih := ih (x + 1) hq
      simp only [List.length_cons]; omega

private lemma stepLabel_bound (k : ℕ) (hist : List Label) :
    LabelBound k (stepLabel k hist) := by
  unfold stepLabel
  cases h : collectA 1 (hist.take k) with
  | nil => simp [LabelBound]
  | cons q tail =>
    cases tail with
    | nil =>
      simp only [LabelBound]
      have hmem : q ∈ collectA 1 (hist.take k) := by rw [h]; simp
      have hlt : q < 1 + (hist.take k).length := collectA_mem_bound 1 (hist.take k) q hmem
      have hlen : (hist.take k).length ≤ k := by
        rw [List.length_take]
        exact Nat.min_le_left k hist.length
      omega
    | cons _ _ => simp [LabelBound]

private lemma LHist_bound (k n : ℕ) : ∀ lbl ∈ LHist k n, LabelBound k lbl := by
  induction n with
  | zero =>
    intro lbl hlbl
    simp [LHist] at hlbl
    subst hlbl
    trivial
  | succ n ih =>
    intro lbl hlbl
    simp [LHist] at hlbl
    rcases hlbl with rfl | hmem
    · exact stepLabel_bound k (LHist k n)
    · exact ih lbl hmem

private def encodeWindow (k : ℕ) (l : List Label) :
    Fin k → Option (Option (Option (Fin (k + 1)))) :=
  fun i => l[i.val]?.map (toFinLabel k)

private lemma getElem?_take_eq {α : Type*} (l : List α) (k i : ℕ) :
    (l.take k)[i]? = if i < k then l[i]? else none := by
  induction l generalizing k i with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.take_succ_cons, List.getElem?_cons_succ, ih, Nat.succ_lt_succ_iff]

private lemma take_eq_of_encodeWindow_eq (k : ℕ) (l1 l2 : List Label)
    (h1 : ∀ lbl ∈ l1, LabelBound k lbl)
    (h2 : ∀ lbl ∈ l2, LabelBound k lbl)
    (heq : encodeWindow k l1 = encodeWindow k l2) :
    l1.take k = l2.take k := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_take_eq, getElem?_take_eq]
  by_cases hi : i < k
  · simp only [if_pos hi]
    have hfn := congrFun heq ⟨i, hi⟩
    simp only [encodeWindow] at hfn
    cases hg1 : l1[i]? with
    | none =>
      rw [hg1] at hfn
      cases hg2 : l2[i]? with
      | none => rfl
      | some b => rw [hg2] at hfn; simp at hfn
    | some a =>
      rw [hg1] at hfn
      cases hg2 : l2[i]? with
      | none => rw [hg2] at hfn; simp at hfn
      | some b =>
        rw [hg2] at hfn
        simp only [Option.map, Option.some.injEq] at hfn
        have mem_of_getElem? : ∀ {l : List Label} {idx : ℕ} {x : Label},
            l[idx]? = some x → x ∈ l := by
          intro l
          induction l with
          | nil => intro idx x h; cases h
          | cons y ys ih =>
            intro idx x h
            cases idx with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at h
              exact h ▸ List.Mem.head ys
            | succ idx =>
              simp only [List.getElem?_cons_succ] at h
              exact List.Mem.tail y (ih h)
        have ha : LabelBound k a := h1 a (mem_of_getElem? hg1)
        have hb : LabelBound k b := h2 b (mem_of_getElem? hg2)
        rw [toFinLabel_inj ha hb hfn]
  · simp only [if_neg hi]

private lemma take_cons_take (k : ℕ) (x : Label) (l : List Label) :
    (x :: l).take k = (x :: l.take k).take k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [List.take_succ_cons, List.take_take, Nat.min_eq_left (Nat.le_succ k)]

private lemma LHist_take_add (k i j : ℕ)
    (hij : (LHist k i).take k = (LHist k j).take k) (r : ℕ) :
    (LHist k (i + r)).take k = (LHist k (j + r)).take k := by
  induction r with
  | zero => exact hij
  | succ r ih =>
    change (stepLabel k (LHist k (i + r)) :: LHist k (i + r)).take k =
           (stepLabel k (LHist k (j + r)) :: LHist k (j + r)).take k
    have hstep : stepLabel k (LHist k (i + r)) = stepLabel k (LHist k (j + r)) := by
      unfold stepLabel
      rw [ih]
    rw [hstep, take_cons_take k _ (LHist k (i + r)), ih, ← take_cons_take]

private lemma L_eq_of_take_eq {k n m : ℕ} (hk : 1 ≤ k)
    (h : (LHist k n).take k = (LHist k m).take k) :
    L k n = L k m := by
  have hhead : ((LHist k n).take k).head? = ((LHist k m).take k).head? :=
    congrArg List.head? h
  have htake_head : ∀ l : List Label, (l.take k).head? = l.head? := by
    intro l
    cases l with
    | nil => simp
    | cons a t =>
      cases k with
      | zero => omega
      | succ k' => simp [List.take_succ_cons]
  rw [htake_head, htake_head] at hhead
  unfold L
  cases hn : LHist k n <;> cases hm : LHist k m <;> simp [hn, hm] at hhead ⊢
  exact hhead

-- S1-S4: 最終周期性の存在
private lemma exists_period_W {k : ℕ} (hk : 1 ≤ k) :
    ∃ t : ℕ, 0 < t ∧ ∃ p : ℕ, IsPeriodFrom (W k) p t := by
  let f : ℕ → Fin k → Option (Option (Option (Fin (k + 1)))) :=
    fun n => encodeWindow k (LHist k n)
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hlt : a < b ∨ b < a := Nat.lt_or_gt_of_ne hab
  rcases hlt with hlt | hlt
  · refine ⟨b - a, by omega, a, fun n hn => ?_⟩
    have htake : (LHist k a).take k = (LHist k b).take k :=
      take_eq_of_encodeWindow_eq k (LHist k a) (LHist k b)
        (LHist_bound k a) (LHist_bound k b) hfab
    have hstep := LHist_take_add k a b htake (n - a)
    have h1 : a + (n - a) = n := by omega
    have h2 : b + (n - a) = n + (b - a) := by omega
    rw [h1, h2] at hstep
    have hL : L k n = L k (n + (b - a)) := L_eq_of_take_eq hk hstep
    unfold W
    rw [← hL]
  · refine ⟨a - b, by omega, b, fun n hn => ?_⟩
    have htake : (LHist k b).take k = (LHist k a).take k :=
      take_eq_of_encodeWindow_eq k (LHist k b) (LHist k a)
        (LHist_bound k b) (LHist_bound k a) hfab.symm
    have hstep := LHist_take_add k b a htake (n - b)
    have h1 : b + (n - b) = n := by omega
    have h2 : a + (n - b) = n + (a - b) := by omega
    rw [h1, h2] at hstep
    have hL : L k n = L k (n + (a - b)) := L_eq_of_take_eq hk hstep
    unfold W
    rw [← hL]

-- S5-S6: T0 k と P0 k の性質
private lemma T0_spec {k : ℕ} (hk : 1 ≤ k) :
    0 < T0 k ∧ ∃ p : ℕ, IsPeriodFrom (W k) p (T0 k) :=
  Nat.sInf_mem (exists_period_W hk)

private lemma T0_le {k t : ℕ} (ht : 0 < t) (hp : ∃ p : ℕ, IsPeriodFrom (W k) p t) :
    T0 k ≤ t :=
  Nat.sInf_le ⟨ht, hp⟩

private lemma P0_spec {k : ℕ} (hk : 1 ≤ k) :
    IsPeriodFrom (W k) (P0 k) (T0 k) :=
  Nat.sInf_mem (T0_spec hk).2

private lemma W_add_mul_T0 {k n : ℕ} (hk : 1 ≤ k) (hn : P0 k ≤ n) (q : ℕ) :
    W k (n + q * T0 k) = W k n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : n + (q + 1) * T0 k = (n + q * T0 k) + T0 k := by ring
    rw [h1, P0_spec hk (n + q * T0 k) (by omega), ih]

-- S10-S11: 周期窓のシフト不変性（1 ステップおよび任意シフト）
private lemma card_filter_Ico_succ {k p : ℕ} (hk : 1 ≤ k) (hp : P0 k ≤ p) :
    ((Finset.Ico (p + 1) (p + 1 + T0 k)).filter (fun n : ℕ => W k n = true)).card =
    ((Finset.Ico p (p + T0 k)).filter (fun n : ℕ => W k n = true)).card := by
  have hT0_pos : 0 < T0 k := (T0_spec hk).1
  have hper : W k (p + T0 k) = W k p := P0_spec hk p hp
  let M := (Finset.Ico (p + 1) (p + T0 k)).filter (fun n : ℕ => W k n = true)
  have h1 : (Finset.Ico (p + 1) (p + 1 + T0 k)).filter (fun n : ℕ => W k n = true) =
      if W k (p + T0 k) = true then insert (p + T0 k) M else M := by
    ext x
    simp only [M, Finset.mem_filter, Finset.mem_Ico]
    split_ifs with h
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · intro ⟨⟨hx1, hx2⟩, hxW⟩
        by_cases hxe : x = p + T0 k
        · exact Or.inl hxe
        · exact Or.inr ⟨⟨hx1, by omega⟩, hxW⟩
      · rintro (rfl | ⟨⟨hx1, hx2⟩, hxW⟩)
        · exact ⟨⟨by omega, by omega⟩, h⟩
        · exact ⟨⟨hx1, by omega⟩, hxW⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · intro ⟨⟨hx1, hx2⟩, hxW⟩
        have hxe : x ≠ p + T0 k := fun heq => h (heq ▸ hxW)
        exact ⟨⟨hx1, by omega⟩, hxW⟩
      · intro ⟨⟨hx1, hx2⟩, hxW⟩
        exact ⟨⟨hx1, by omega⟩, hxW⟩
  have h2 : (Finset.Ico p (p + T0 k)).filter (fun n : ℕ => W k n = true) =
      if W k p = true then insert p M else M := by
    ext x
    simp only [M, Finset.mem_filter, Finset.mem_Ico]
    split_ifs with h
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · intro ⟨⟨hx1, hx2⟩, hxW⟩
        by_cases hxe : x = p
        · exact Or.inl hxe
        · exact Or.inr ⟨⟨by omega, hx2⟩, hxW⟩
      · rintro (rfl | ⟨⟨hx1, hx2⟩, hxW⟩)
        · exact ⟨⟨le_rfl, by omega⟩, h⟩
        · exact ⟨⟨by omega, hx2⟩, hxW⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · intro ⟨⟨hx1, hx2⟩, hxW⟩
        have hxe : x ≠ p := fun heq => h (heq ▸ hxW)
        exact ⟨⟨by omega, hx2⟩, hxW⟩
      · intro ⟨⟨hx1, hx2⟩, hxW⟩
        exact ⟨⟨by omega, hx2⟩, hxW⟩
  rw [h1, h2, hper]
  split_ifs
  · have hnm1 : p + T0 k ∉ M := by simp [M]
    have hnm2 : p ∉ M := by simp [M]
    rw [Finset.card_insert_of_not_mem hnm1, Finset.card_insert_of_not_mem hnm2]
  · rfl

private lemma card_filter_Ico_eq {k p : ℕ} (hk : 1 ≤ k) (hp : P0 k ≤ p) :
    ((Finset.Ico p (p + T0 k)).filter (fun n : ℕ => W k n = true)).card =
    ((Finset.Ico (P0 k) (P0 k + T0 k)).filter (fun n : ℕ => W k n = true)).card := by
  have hd : ∀ d : ℕ,
      ((Finset.Ico (P0 k + d) (P0 k + d + T0 k)).filter (fun n : ℕ => W k n = true)).card =
      ((Finset.Ico (P0 k) (P0 k + T0 k)).filter (fun n : ℕ => W k n = true)).card := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h : P0 k + (d + 1) = (P0 k + d) + 1 := by omega
      rw [h, card_filter_Ico_succ hk (by omega), ih]
  have h := hd (p - P0 k)
  rwa [show P0 k + (p - P0 k) = p by omega] at h

-- S12-S15: 次の 1-位置を取る帰納法による距離上界
private lemma gap_induction {k pk : ℕ}
    (hgap : ∀ n1 n2 : ℕ,
      pk ≤ n1 → n1 < n2 → W k n1 = true → W k n2 = true →
      (∀ s : ℕ, n1 < s → s < n2 → W k s = false) →
      n2 - n1 ≤ k + 2)
    (target : ℕ) (htarget : W k target = true) :
    ∀ (r a : ℕ),
      pk ≤ a → a ≤ target → W k a = true →
      ((Finset.Ico a target).filter (fun n : ℕ => W k n = true)).card ≤ r →
      target - a ≤ (k + 2) * r := by
  intro r
  induction r with
  | zero =>
    intro a _ hle ha hcard
    have hempty : (Finset.Ico a target).filter (fun n : ℕ => W k n = true) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hnotmem : a ∉ (Finset.Ico a target).filter (fun n : ℕ => W k n = true) := by
      rw [hempty]; simp
    have hlt : ¬ a < target := fun hlt =>
      hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩, ha⟩)
    have heq : target = a := by omega
    simp [heq]
  | succ r ih =>
    intro a hpk hle ha hcard
    by_cases heq : a = target
    · simp [heq]
    · have hlt : a < target := Nat.lt_of_le_of_ne hle heq
      let F := (Finset.Ioc a target).filter (fun n : ℕ => W k n = true)
      have hF_ne : F.Nonempty :=
        ⟨target, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩, htarget⟩⟩
      let b := F.min' hF_ne
      have hb_mem : b ∈ F := Finset.min'_mem F hF_ne
      simp only [F, Finset.mem_filter, Finset.mem_Ioc] at hb_mem
      have hab : a < b := hb_mem.1.1
      have hbt : b ≤ target := hb_mem.1.2
      have hbW : W k b = true := hb_mem.2
      have hbetween : ∀ s : ℕ, a < s → s < b → W k s = false := by
        intro s hs1 hs2
        by_contra hns
        have hst : W k s = true := by
          cases h : W k s
          · exact absurd h hns
          · rfl
        have hs_mem : s ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hs1, by omega⟩, hst⟩
        have hle_b : b ≤ s := Finset.min'_le F s hs_mem
        omega
      have hstep : b - a ≤ k + 2 := hgap a b hpk hab ha hbW hbetween
      have hsubset :
          (Finset.Ico b target).filter (fun n : ℕ => W k n = true) ⊆
          (Finset.Ico a target).filter (fun n : ℕ => W k n = true) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
        exact ⟨⟨by omega, hx.1.2⟩, hx.2⟩
      have hsub :
          (Finset.Ico b target).filter (fun n : ℕ => W k n = true) ⊂
          (Finset.Ico a target).filter (fun n : ℕ => W k n = true) := by
        rw [Finset.ssubset_iff_of_subset hsubset]
        refine ⟨a, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩, ha⟩
        · intro hmem
          simp only [Finset.mem_filter, Finset.mem_Ico] at hmem
          omega
      have hcard_lt :
          ((Finset.Ico b target).filter (fun n : ℕ => W k n = true)).card <
          ((Finset.Ico a target).filter (fun n : ℕ => W k n = true)).card :=
        Finset.card_lt_card hsub
      have hcard_b :
          ((Finset.Ico b target).filter (fun n : ℕ => W k n = true)).card ≤ r := by
        omega
      have hih : target - b ≤ (k + 2) * r := ih b (by omega) hbt hbW hcard_b
      calc target - a = (b - a) + (target - b) := by omega
        _ ≤ (k + 2) + (k + 2) * r := Nat.add_le_add hstep hih
        _ = (k + 2) * (r + 1) := by ring

theorem L0001a2 : L0001a2.Stmt := by
  intro k hk hpk_ex
  obtain ⟨pk, hgap⟩ := hpk_ex
  have hT0_pos : 0 < T0 k := (T0_spec hk).1
  set N := ((Finset.Ico (P0 k) (P0 k + T0 k)).filter (fun n : ℕ => W k n = true)).card with hN_def
  by_cases hN0 : N = 0
  · -- S7-S9: N = 0 の場合
    have hempty : (Finset.Ico (P0 k) (P0 k + T0 k)).filter (fun n : ℕ => W k n = true) = ∅ :=
      Finset.card_eq_zero.mp hN0
    have hall_false : ∀ n : ℕ, P0 k ≤ n → W k n = false := by
      intro n hn
      set q := (n - P0 k) / T0 k with hq_def
      set r := (n - P0 k) % T0 k with hr_def
      have hr_lt : r < T0 k := Nat.mod_lt (n - P0 k) hT0_pos
      have hdecomp : n = (P0 k + r) + q * T0 k := by
        have hdm : T0 k * q + r = n - P0 k := Nat.div_add_mod (n - P0 k) (T0 k)
        have hcomm : q * T0 k = T0 k * q := Nat.mul_comm q (T0 k)
        omega
      have hW_eq : W k n = W k (P0 k + r) := by
        rw [hdecomp]
        exact W_add_mul_T0 hk (by omega) q
      rw [hW_eq]
      by_contra hns
      have htr : W k (P0 k + r) = true := by
        cases h : W k (P0 k + r)
        · exact absurd h hns
        · rfl
      have hmem : P0 k + r ∈ (Finset.Ico (P0 k) (P0 k + T0 k)).filter (fun n : ℕ => W k n = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, htr⟩
      rw [hempty] at hmem
      simp at hmem
    have hper1 : IsPeriodFrom (W k) (P0 k) 1 := by
      intro n hn
      rw [hall_false (n + 1) (by omega), hall_false n hn]
    have hT0_le1 : T0 k ≤ 1 := T0_le (by omega) ⟨P0 k, hper1⟩
    rw [hN0]
    have hmax : max 1 0 = 1 := rfl
    rw [hmax, Nat.mul_one]
    omega
  · -- S10-S15: N ≥ 1 の場合
    have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
    set P' := P0 k + pk * T0 k with hP'_def
    have hP'_ge_P0 : P0 k ≤ P' := by omega
    have hP'_ge_pk : pk ≤ P' := by
      have hmul : pk ≤ pk * T0 k := Nat.le_mul_of_pos_right pk hT0_pos
      omega
    have hcard_P' :
        ((Finset.Ico P' (P' + T0 k)).filter (fun n : ℕ => W k n = true)).card = N := by
      rw [hN_def]
      exact card_filter_Ico_eq hk hP'_ge_P0
    have hS'_ne : ((Finset.Ico P' (P' + T0 k)).filter (fun n : ℕ => W k n = true)).Nonempty :=
      Finset.card_pos.mp (by rw [hcard_P']; exact hN_pos)
    set a1 := ((Finset.Ico P' (P' + T0 k)).filter (fun n : ℕ => W k n = true)).min' hS'_ne
    have ha1_mem := Finset.min'_mem _ hS'_ne
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha1_mem
    have ha1_ge_P0 : P0 k ≤ a1 := by omega
    have ha1_ge_pk : pk ≤ a1 := by omega
    have ha1_W : W k a1 = true := ha1_mem.2
    have htarget_W : W k (a1 + T0 k) = true := by
      rw [P0_spec hk a1 ha1_ge_P0]
      exact ha1_W
    have hcard_a1 :
        ((Finset.Ico a1 (a1 + T0 k)).filter (fun n : ℕ => W k n = true)).card ≤ N := by
      rw [hN_def]
      exact le_of_eq (card_filter_Ico_eq hk ha1_ge_P0)
    have hbound : (a1 + T0 k) - a1 ≤ (k + 2) * N :=
      gap_induction hgap (a1 + T0 k) htarget_W N a1 ha1_ge_pk (by omega) ha1_W hcard_a1
    have hmax : max 1 N = N := Nat.max_eq_right hN_pos
    rw [hmax]
    omega

end NimD
