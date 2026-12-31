import NimD.Defs
import NimD.Statements.L0004a2
import NimD.Statements.L0006
import NimD.Lemmas.L0006
import NimD.Statements.L0008

set_option autoImplicit false

namespace NimD

/-! ### 終局周期・最小周期の補助補題 -/

private lemma isPeriodFrom_add_mul {α : Type*} {f : ℕ → α} {p t : ℕ}
    (h : IsPeriodFrom f p t) (m : ℕ) :
    ∀ n : ℕ, p ≤ n → f (n + m * t) = f n := by
  induction m with
  | zero =>
    intro n _
    simp
  | succ m ih =>
    intro n hn
    rw [Nat.succ_mul, ← Nat.add_assoc, h (n + m * t) (by omega), ih n hn]

private lemma minPeriod_pos {α : Type*} {f : ℕ → α}
    (hper : ∃ p t : ℕ, 0 < t ∧ IsPeriodFrom f p t) : 0 < minPeriod f := by
  have hne : { t : ℕ | 0 < t ∧ ∃ p : ℕ, IsPeriodFrom f p t }.Nonempty := by
    rcases hper with ⟨p, t, ht, hp⟩
    exact ⟨t, ht, p, hp⟩
  exact (Nat.sInf_mem hne).1

private lemma isPeriodFrom_minPreperiod_minPeriod {α : Type*} {f : ℕ → α}
    (hper : ∃ p t : ℕ, 0 < t ∧ IsPeriodFrom f p t) :
    IsPeriodFrom f (minPreperiod f) (minPeriod f) := by
  have hne : { t : ℕ | 0 < t ∧ ∃ p : ℕ, IsPeriodFrom f p t }.Nonempty := by
    rcases hper with ⟨p, t, ht, hp⟩
    exact ⟨t, ht, p, hp⟩
  have hmem : { p : ℕ | IsPeriodFrom f p (minPeriod f) }.Nonempty := (Nat.sInf_mem hne).2
  exact Nat.sInf_mem hmem

private lemma minPeriod_dvd {α : Type*} {f : ℕ → α}
    (hper : ∃ p t : ℕ, 0 < t ∧ IsPeriodFrom f p t)
    {p c : ℕ} (hc : 0 < c) (hfc : IsPeriodFrom f p c) :
    minPeriod f ∣ c := by
  have hT_pos : 0 < minPeriod f := minPeriod_pos hper
  have hT_per : IsPeriodFrom f (minPreperiod f) (minPeriod f) :=
    isPeriodFrom_minPreperiod_minPeriod hper
  have hr_zero : c % minPeriod f = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < c % minPeriod f := Nat.pos_of_ne_zero hr_ne
    have hr_lt : c % minPeriod f < minPeriod f := Nat.mod_lt c hT_pos
    have hdiv : minPeriod f * (c / minPeriod f) + c % minPeriod f = c :=
      Nat.div_add_mod c (minPeriod f)
    have hr_per : IsPeriodFrom f (max p (minPreperiod f)) (c % minPeriod f) := by
      intro n hn
      have h1 : f (n + c % minPeriod f + (c / minPeriod f) * minPeriod f) = f (n + c % minPeriod f) :=
        isPeriodFrom_add_mul hT_per (c / minPeriod f) (n + c % minPeriod f) (by omega)
      have hidx : n + c % minPeriod f + (c / minPeriod f) * minPeriod f = n + c := by
        have hcomm : (c / minPeriod f) * minPeriod f = minPeriod f * (c / minPeriod f) :=
          Nat.mul_comm _ _
        omega
      rw [hidx] at h1
      have h2 : f (n + c) = f n := hfc n (by omega)
      rw [← h1, h2]
    have hle : minPeriod f ≤ c % minPeriod f :=
      Nat.sInf_le ⟨hr_pos, max p (minPreperiod f), hr_per⟩
    omega
  exact Nat.dvd_of_mod_eq_zero hr_zero

/-! ### `Finset.Ico` のシフト・分割の補助補題 -/

private lemma Ico_eq_insert_left {a b : ℕ} (h : a < b) :
    Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega

private lemma Ico_eq_insert_right {a b : ℕ} (h : a ≤ b) :
    Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega

private lemma Ico_union_Ico {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_union]
  omega

private lemma card_filter_insert_of_not_mem (P : ℕ → Prop) [DecidablePred P]
    {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) :
    ((insert a s).filter P).card = (if P a then 1 else 0) + (s.filter P).card := by
  by_cases hPa : P a
  · rw [Finset.filter_insert, if_pos hPa,
        Finset.card_insert_of_not_mem (by simp [ha]), if_pos hPa]
    omega
  · rw [Finset.filter_insert, if_neg hPa, if_neg hPa]
    simp

private lemma card_filter_Ico_shift (P : ℕ → Prop) [DecidablePred P]
    {p T : ℕ} (hper : ∀ x : ℕ, p ≤ x → (P (x + T) ↔ P x))
    (M : ℕ) (hM : p ≤ M) :
    ((Finset.Ico M (M + T)).filter P).card = ((Finset.Ico p (p + T)).filter P).card := by
  have hd : M = p + (M - p) := by omega
  generalize M - p = d at hd
  subst hd
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases hT : T = 0
    · subst hT; simp
    · have hT_pos : 0 < T := Nat.pos_of_ne_zero hT
      have hleft :
          ((Finset.Ico (p + d) (p + d + T + 1)).filter P).card =
          (if P (p + d) then 1 else 0) + ((Finset.Ico (p + d + 1) (p + d + T + 1)).filter P).card := by
        rw [Ico_eq_insert_left (by omega : p + d < p + d + T + 1)]
        exact card_filter_insert_of_not_mem P (by simp [Finset.mem_Ico])
      have hright :
          ((Finset.Ico (p + d) (p + d + T + 1)).filter P).card =
          (if P (p + d + T) then 1 else 0) + ((Finset.Ico (p + d) (p + d + T)).filter P).card := by
        rw [Ico_eq_insert_right (by omega : p + d ≤ p + d + T)]
        exact card_filter_insert_of_not_mem P (by simp [Finset.mem_Ico])
      have hiff : P (p + d + T) ↔ P (p + d) := hper (p + d) (by omega)
      have hif : (if P (p + d + T) then 1 else 0) = (if P (p + d) then 1 else 0) := by
        by_cases hP : P (p + d)
        · rw [if_pos (hiff.mpr hP), if_pos hP]
        · rw [if_neg (fun h => hP (hiff.mp h)), if_neg hP]
      have hstep :
          ((Finset.Ico (p + d + 1) (p + d + 1 + T)).filter P).card =
          ((Finset.Ico (p + d) (p + d + T)).filter P).card := by
        have hadd : p + d + 1 + T = p + d + T + 1 := by omega
        rw [hadd]
        omega
      have hsucc : p + (d + 1) = p + d + 1 := by omega
      rw [hsucc, hstep, ih (by omega)]

private lemma card_filter_Ico_split (P : ℕ → Prop) [DecidablePred P]
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((Finset.Ico a c).filter P).card =
    ((Finset.Ico a b).filter P).card + ((Finset.Ico b c).filter P).card := by
  rw [Ico_union_Ico hab hbc, Finset.filter_union]
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
  omega

private lemma card_filter_Ico_add_mul (P : ℕ → Prop) [DecidablePred P]
    {p T : ℕ} (hper : ∀ x : ℕ, p ≤ x → (P (x + T) ↔ P x))
    (a : ℕ) (ha : p ≤ a) (d : ℕ) :
    ((Finset.Ico a (a + d * T)).filter P).card =
    d * ((Finset.Ico p (p + T)).filter P).card := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hmul : a + (d + 1) * T = a + d * T + T := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [hmul, card_filter_Ico_split P (by omega : a ≤ a + d * T) (by omega : a + d * T ≤ a + d * T + T)]
    rw [ih, card_filter_Ico_shift P hper (a + d * T) (by omega), Nat.succ_mul]

/-! ### `W k` と `n` の補助補題 -/

private lemma W_zero (k : ℕ) : W k 0 = true := by
  simp [W, L, LHist]

private lemma card_W_Ico_n (k : ℕ) (n : ℕ → ℕ) (hn_mono : StrictMono n)
    (hW_iff : ∀ x : ℕ, W k x = true ↔ ∃ i : ℕ, n i = x) (a b : ℕ) :
    ((Finset.Ico (n a) (n b)).filter (fun x : ℕ => W k x = true)).card = b - a := by
  have hbij : (Finset.Ico a b).card =
      ((Finset.Ico (n a) (n b)).filter (fun x : ℕ => W k x = true)).card := by
    refine Finset.card_bij (fun i _ => n i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hn_mono.monotone hi.1, hn_mono hi.2⟩, (hW_iff (n i)).mpr ⟨i, rfl⟩⟩
    · intro i₁ _ i₂ _ h
      exact hn_mono.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx
      obtain ⟨i, rfl⟩ := (hW_iff x).mp hx.2
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_Ico]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push_neg at hlt
        have := hn_mono hlt
        omega
      · by_contra hge
        push_neg at hge
        have := hn_mono.monotone hge
        omega
  rw [← hbij, Nat.card_Ico]

/-! ### ブロック開始位置列 `iSeq` -/

private def iSeq (rk : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => iSeq rk t + rk t + 1

private lemma iSeq_strictMono (rk : ℕ → ℕ) : StrictMono (iSeq rk) :=
  strictMono_nat_of_lt_succ (fun t => by simp only [iSeq]; omega)

private lemma iSeq_add_eq_sum (rk : ℕ → ℕ) (a d : ℕ) :
    iSeq rk (a + d) = iSeq rk a + (Finset.Ico a (a + d)).sum (fun t => rk t + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsucc : a + (d + 1) = (a + d) + 1 := by omega
    rw [hsucc, iSeq, ih, Ico_eq_insert_right (by omega : a ≤ a + d),
        Finset.sum_insert (by simp [Finset.mem_Ico])]
    omega

private lemma exists_block (rk : ℕ → ℕ) (i : ℕ) :
    ∃ t : ℕ, iSeq rk t ≤ i ∧ i < iSeq rk (t + 1) := by
  induction i with
  | zero =>
    exact ⟨0, by simp [iSeq]⟩
  | succ i ih =>
    rcases ih with ⟨t, h1, h2⟩
    by_cases hlt : i + 1 < iSeq rk (t + 1)
    · exact ⟨t, by omega, hlt⟩
    · have heq : i + 1 = iSeq rk (t + 1) := by omega
      refine ⟨t + 1, by omega, ?_⟩
      rw [heq]
      simp only [iSeq]
      omega

/-! ### 主定理 `L0008` の分割補題 -/

-- Step 1–2: I_k 上の自己写像 Φ からラン列 (Z, rk) と終局周期性を構成する
private lemma exists_run_seq_periodic
    (k : ℕ) (hk : 9 ≤ k)
    (hFE_inI : ∀ s : Fin k → Bool, L0006.InI k (L0004a2.FE k s))
    (hS0_inI : L0006.InI k (L0006.S0 k))
    (hFirstZero : ∀ s : Fin k → Bool, L0006.InI k s → ∃ r : ℕ, L0008.IsFirstZero k hk s r) :
    ∃ (Z : ℕ → (Fin k → Bool)) (rk : ℕ → ℕ),
      L0008.IsRunSeq k hk Z rk ∧
      (∃ p t : ℕ, 0 < t ∧ IsPeriodFrom rk p t) := by
  let R : Subtype (L0006.InI k) → ℕ :=
    fun s => Classical.choose (hFirstZero s.val s.property)
  have hR : ∀ s : Subtype (L0006.InI k), L0008.IsFirstZero k hk s.val (R s) :=
    fun s => Classical.choose_spec (hFirstZero s.val s.property)
  let Φ : Subtype (L0006.InI k) → Subtype (L0006.InI k) :=
    fun s => ⟨L0004a2.FE k ((L0004a2.FD k)^[R s] s.val), hFE_inI _⟩
  let Zs : ℕ → Subtype (L0006.InI k) :=
    fun t => Φ^[t] ⟨L0006.S0 k, hS0_inI⟩
  let Z : ℕ → (Fin k → Bool) := fun t => (Zs t).val
  let rk : ℕ → ℕ := fun t => R (Zs t)
  have hRun : L0008.IsRunSeq k hk Z rk := by
    refine ⟨rfl, fun t => hR (Zs t), fun t => ?_⟩
    change (Φ^[t + 1] ⟨L0006.S0 k, hS0_inI⟩).val =
      L0004a2.FE k ((L0004a2.FD k)^[R (Zs t)] (Zs t).val)
    rw [Function.iterate_succ_apply' Φ t ⟨L0006.S0 k, hS0_inI⟩]
  have hrep : ∃ a b : ℕ, a < b ∧ Zs a = Zs b := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite Z
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, Subtype.ext heq⟩
    · exact ⟨b, a, hgt, Subtype.ext heq.symm⟩
  obtain ⟨a₀, b₀, hab₀, hZeq₀⟩ := hrep
  have he₀_pos : 0 < b₀ - a₀ := by omega
  have hZs_per_add : ∀ m : ℕ, Zs (a₀ + m + (b₀ - a₀)) = Zs (a₀ + m) := by
    intro m
    induction m with
    | zero =>
      have : a₀ + 0 + (b₀ - a₀) = b₀ := by omega
      rw [this, Nat.add_zero]
      exact hZeq₀.symm
    | succ m ih =>
      have h1 : a₀ + (m + 1) + (b₀ - a₀) = (a₀ + m + (b₀ - a₀)) + 1 := by omega
      have h2 : a₀ + (m + 1) = (a₀ + m) + 1 := by omega
      rw [h1, h2]
      change Φ^[a₀ + m + (b₀ - a₀) + 1] ⟨L0006.S0 k, hS0_inI⟩ =
        Φ^[a₀ + m + 1] ⟨L0006.S0 k, hS0_inI⟩
      rw [Function.iterate_succ_apply' Φ (a₀ + m + (b₀ - a₀)) ⟨L0006.S0 k, hS0_inI⟩,
          Function.iterate_succ_apply' Φ (a₀ + m) ⟨L0006.S0 k, hS0_inI⟩]
      exact congrArg Φ ih
  have hrk_per_ae : IsPeriodFrom rk a₀ (b₀ - a₀) := by
    intro t ht
    have hsplit : t = a₀ + (t - a₀) := by omega
    rw [hsplit]
    exact congrArg R (hZs_per_add (t - a₀))
  exact ⟨Z, rk, hRun, a₀, b₀ - a₀, he₀_pos, hrk_per_ae⟩

-- Step 3: iSeq rk と (Z, rk) を対応付け、ギャップ長の二択と特徴付けを得る
private lemma gap_cases_and_iff
    (k : ℕ) (hk : 9 ≤ k)
    (Z : ℕ → (Fin k → Bool)) (rk : ℕ → ℕ)
    (hRun : L0008.IsRunSeq k hk Z rk)
    (n : ℕ → ℕ) (S : ℕ → (Fin k → Bool))
    (hS0 : S 0 = L0006.S0 k)
    (hS_step : ∀ i : ℕ,
      (S i ⟨(k + 1) / 2 - 1, by omega⟩ = true →
        n (i + 1) - n i = k + 2 ∧ S (i + 1) = L0004a2.FD k (S i)) ∧
      (S i ⟨(k + 1) / 2 - 1, by omega⟩ = false →
        n (i + 1) - n i = k + 1 ∧ S (i + 1) = L0004a2.FE k (S i))) :
    (∀ i : ℕ, n (i + 1) - n i = k + 1 ∨ n (i + 1) - n i = k + 2) ∧
    (∀ i : ℕ, n (i + 1) - n i = k + 1 ↔ ∃ t : ℕ, i = iSeq rk t + rk t) := by
  have hgap_cases : ∀ i : ℕ, n (i + 1) - n i = k + 1 ∨ n (i + 1) - n i = k + 2 := by
    intro i
    cases hb : S i ⟨(k + 1) / 2 - 1, by omega⟩
    · exact Or.inl ((hS_step i).2 hb).1
    · exact Or.inr ((hS_step i).1 hb).1
  have hFD_phase : ∀ (i₀ : ℕ) (s : Fin k → Bool) (r : ℕ),
      S i₀ = s →
      (∀ u : ℕ, u < r → ((L0004a2.FD k)^[u] s) ⟨(k + 1) / 2 - 1, by omega⟩ = true) →
      ∀ u : ℕ, u ≤ r →
        S (i₀ + u) = (L0004a2.FD k)^[u] s ∧
        (u < r → n (i₀ + u + 1) - n (i₀ + u) = k + 2) := by
    intro i₀ s r hSi₀ hall u
    induction u with
    | zero =>
      intro _
      refine ⟨by simpa using hSi₀, fun h0 => ?_⟩
      have htrue : S i₀ ⟨(k + 1) / 2 - 1, by omega⟩ = true := by
        rw [hSi₀]; simpa using hall 0 h0
      simpa using ((hS_step i₀).1 htrue).1
    | succ u ih =>
      intro hur
      have hlt : u < r := by omega
      have hprev := (ih (by omega)).1
      have htrue : S (i₀ + u) ⟨(k + 1) / 2 - 1, by omega⟩ = true := by
        rw [hprev]; exact hall u hlt
      have hSu1 : S (i₀ + (u + 1)) = (L0004a2.FD k)^[u + 1] s := by
        have hidx : i₀ + (u + 1) = i₀ + u + 1 := by omega
        rw [hidx, ((hS_step (i₀ + u)).1 htrue).2, hprev]
        exact (Function.iterate_succ_apply' (L0004a2.FD k) u s).symm
      refine ⟨hSu1, fun hlt1 => ?_⟩
      have htrue1 : S (i₀ + (u + 1)) ⟨(k + 1) / 2 - 1, by omega⟩ = true := by
        rw [hSu1]; exact hall (u + 1) hlt1
      exact ((hS_step (i₀ + (u + 1))).1 htrue1).1
  have hS_iSeq : ∀ t : ℕ, S (iSeq rk t) = Z t := by
    intro t
    induction t with
    | zero =>
      change S 0 = Z 0
      rw [hS0, hRun.1]
    | succ t ih =>
      have hphase := hFD_phase (iSeq rk t) (Z t) (rk t) ih (hRun.2.1 t).2.1
      have hSend := (hphase (rk t) (le_refl _)).1
      have hfalse : S (iSeq rk t + rk t) ⟨(k + 1) / 2 - 1, by omega⟩ = false := by
        rw [hSend]; exact (hRun.2.1 t).2.2
      have hstep := ((hS_step (iSeq rk t + rk t)).2 hfalse).2
      change S (iSeq rk t + rk t + 1) = Z (t + 1)
      rw [hstep, hSend, ← hRun.2.2 t]
  have hgap_block : ∀ (t u : ℕ), u ≤ rk t →
      (u < rk t → n (iSeq rk t + u + 1) - n (iSeq rk t + u) = k + 2) ∧
      (u = rk t → n (iSeq rk t + u + 1) - n (iSeq rk t + u) = k + 1) := by
    intro t u hu
    have hphase := hFD_phase (iSeq rk t) (Z t) (rk t) (hS_iSeq t) (hRun.2.1 t).2.1
    refine ⟨fun hlt => (hphase u hu).2 hlt, fun heq => ?_⟩
    subst heq
    have hSend := (hphase (rk t) (le_refl _)).1
    have hfalse : S (iSeq rk t + rk t) ⟨(k + 1) / 2 - 1, by omega⟩ = false := by
      rw [hSend]; exact (hRun.2.1 t).2.2
    exact ((hS_step (iSeq rk t + rk t)).2 hfalse).1
  have hgap_iff : ∀ i : ℕ, n (i + 1) - n i = k + 1 ↔ ∃ t : ℕ, i = iSeq rk t + rk t := by
    intro i
    constructor
    · intro hg
      obtain ⟨t, ht1, ht2⟩ := exists_block rk i
      have hi_eq : i = iSeq rk t + (i - iSeq rk t) := by omega
      have hu_le : i - iSeq rk t ≤ rk t := by simp only [iSeq] at ht2; omega
      by_cases hlt : i - iSeq rk t < rk t
      · have hg2 := (hgap_block t (i - iSeq rk t) hu_le).1 hlt
        rw [← hi_eq] at hg2
        omega
      · have hu_eq : i - iSeq rk t = rk t := by omega
        exact ⟨t, by omega⟩
    · rintro ⟨t, rfl⟩
      exact (hgap_block t (rk t) (le_refl _)).2 rfl
  exact ⟨hgap_cases, hgap_iff⟩

-- Step 4: 下界 L0006.N k ≤ q ≤ ((k+1)/2) * er と W k の終局周期性
private lemma lower_bound_and_period_W
    (k : ℕ) (hk : 9 ≤ k)
    (rk : ℕ → ℕ) (Pr er : ℕ)
    (her_pos : 0 < er)
    (hrk_per : IsPeriodFrom rk Pr er)
    (hrk_bound : ∀ t : ℕ, rk t ≤ (k - 1) / 2)
    (n : ℕ → ℕ) (hn_mono : StrictMono n)
    (hW_iff : ∀ x : ℕ, W k x = true ↔ ∃ i : ℕ, n i = x)
    (hgap_cases : ∀ i : ℕ, n (i + 1) - n i = k + 1 ∨ n (i + 1) - n i = k + 2)
    (hgap_iff : ∀ i : ℕ, n (i + 1) - n i = k + 1 ↔ ∃ t : ℕ, i = iSeq rk t + rk t) :
    let q := (Finset.Ico Pr (Pr + er)).sum (fun t => rk t + 1)
    0 < q ∧
    q ≤ ((k + 1) / 2) * er ∧
    (∃ d : ℕ, 1 ≤ d ∧ q = d * L0006.N k) ∧
    IsPeriodFrom (W k) (P0 k) (T0 k) ∧
    L0006.N k ≤ q := by
  let P := iSeq rk Pr
  let Q := iSeq rk (Pr + er)
  let q := (Finset.Ico Pr (Pr + er)).sum (fun t => rk t + 1)
  let L := n Q - n P
  have hQ_eq : Q = P + q := iSeq_add_eq_sum rk Pr er
  have hq_ge_er : er ≤ q := by
    calc er = (Finset.Ico Pr (Pr + er)).sum (fun _ => 1) := by
          simp [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      _ ≤ (Finset.Ico Pr (Pr + er)).sum (fun t => rk t + 1) :=
          Finset.sum_le_sum (fun _ _ => by omega)
  have hq_pos : 0 < q := lt_of_lt_of_le her_pos hq_ge_er
  have hq_le : q ≤ ((k + 1) / 2) * er := by
    calc (Finset.Ico Pr (Pr + er)).sum (fun t => rk t + 1)
        ≤ (Finset.Ico Pr (Pr + er)).sum (fun _ => (k + 1) / 2) :=
          Finset.sum_le_sum (fun t _ => by have := hrk_bound t; omega)
      _ = ((k + 1) / 2) * er := by
          simp [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.mul_comm]
  have hL_pos : 0 < L := by
    have hPQ : P < Q := by omega
    have := hn_mono hPQ
    omega
  have hiSeq_shift : ∀ u : ℕ, iSeq rk (Pr + er + u) = iSeq rk (Pr + u) + q := by
    intro u
    induction u with
    | zero => simpa using hQ_eq
    | succ u ih =>
      have h1 : Pr + er + (u + 1) = (Pr + er + u) + 1 := by omega
      have h2 : Pr + (u + 1) = (Pr + u) + 1 := by omega
      have hcomm : Pr + er + u = Pr + u + er := by omega
      have hr : rk (Pr + er + u) = rk (Pr + u) := by
        rw [hcomm]; exact hrk_per (Pr + u) (by omega)
      rw [h1, h2, iSeq, iSeq, ih, hr]
      omega
  have hgap_per_q : ∀ i : ℕ, P ≤ i → n (i + q + 1) - n (i + q) = n (i + 1) - n i := by
    intro i hi
    have hiff : n (i + q + 1) - n (i + q) = k + 1 ↔ n (i + 1) - n i = k + 1 := by
      rw [hgap_iff, hgap_iff]
      constructor
      · rintro ⟨s, hs⟩
        have hs_ge : Pr + er ≤ s := by
          by_contra hlt
          push_neg at hlt
          have hle : iSeq rk (s + 1) ≤ iSeq rk (Pr + er) :=
            (iSeq_strictMono rk).monotone (by omega)
          simp only [iSeq] at hle
          omega
        let u := s - (Pr + er)
        have hs_eq : s = Pr + er + u := by omega
        have hcomm : Pr + er + u = Pr + u + er := by omega
        have hru : rk (Pr + er + u) = rk (Pr + u) := by
          rw [hcomm]; exact hrk_per (Pr + u) (by omega)
        refine ⟨Pr + u, ?_⟩
        rw [hs_eq, hiSeq_shift u, hru] at hs
        omega
      · rintro ⟨s, hs⟩
        have hs_ge : Pr ≤ s := by
          by_contra hlt
          push_neg at hlt
          have hle : iSeq rk (s + 1) ≤ iSeq rk Pr :=
            (iSeq_strictMono rk).monotone (by omega)
          simp only [iSeq] at hle
          omega
        let u := s - Pr
        have hs_eq : s = Pr + u := by omega
        have hcomm : Pr + er + u = Pr + u + er := by omega
        have hru : rk (Pr + er + u) = rk (Pr + u) := by
          rw [hcomm]; exact hrk_per (Pr + u) (by omega)
        refine ⟨Pr + er + u, ?_⟩
        rw [hs_eq] at hs
        rw [hiSeq_shift u, hru]
        omega
    rcases hgap_cases (i + q) with h1 | h1 <;> rcases hgap_cases i with h2 | h2
    · omega
    · have := hiff.mp h1; omega
    · have := hiff.mpr h2; omega
    · omega
  have hn_per_q : ∀ i : ℕ, P ≤ i → n (i + q) = n i + L := by
    intro i hi
    have hd : i = P + (i - P) := by omega
    generalize i - P = m at hd
    subst hd
    clear hi
    induction m with
    | zero =>
      simp only [Nat.add_zero]
      have hle : n P ≤ n Q := hn_mono.monotone (by omega)
      rw [← hQ_eq]
      omega
    | succ m ih =>
      have hgap := hgap_per_q (P + m) (by omega)
      have hle1 : n (P + m) ≤ n (P + m + 1) := hn_mono.monotone (by omega)
      have hle2 : n (P + m + q) ≤ n (P + m + q + 1) := hn_mono.monotone (by omega)
      have heq1 : P + (m + 1) = P + m + 1 := by omega
      have heq2 : P + (m + 1) + q = P + m + q + 1 := by omega
      rw [heq2, heq1]
      omega
  have hW_per_L : IsPeriodFrom (W k) (n P) L := by
    intro x hx
    by_cases hWx : W k x = true
    · obtain ⟨i, hi⟩ := (hW_iff x).mp hWx
      have hi_ge : P ≤ i := by
        by_contra hlt
        push_neg at hlt
        have := hn_mono hlt
        omega
      have hW1 : W k (x + L) = true :=
        (hW_iff (x + L)).mpr ⟨i + q, by rw [hn_per_q i hi_ge, hi]⟩
      rw [hW1, hWx]
    · have hWx_f : W k x = false := Bool.eq_false_iff.mpr hWx
      cases hW1 : W k (x + L) with
      | false => rw [hWx_f]
      | true =>
        obtain ⟨j, hj⟩ := (hW_iff (x + L)).mp hW1
        have hj_ge : Q ≤ j := by
          by_contra hlt
          push_neg at hlt
          have := hn_mono hlt
          have hle : n P ≤ n Q := hn_mono.monotone (by omega)
          omega
        have hj_eq : j = (j - q) + q := by omega
        have hjm_ge : P ≤ j - q := by omega
        have hnj : n (j - q) = x := by
          have := hn_per_q (j - q) hjm_ge
          rw [← hj_eq, hj] at this
          omega
        have hWx_t : W k x = true := (hW_iff x).mpr ⟨j - q, hnj⟩
        rw [hWx_t] at hWx_f
        cases hWx_f
  have hW_per_ex : ∃ p t : ℕ, 0 < t ∧ IsPeriodFrom (W k) p t := ⟨n P, L, hL_pos, hW_per_L⟩
  have hT0_per : IsPeriodFrom (W k) (P0 k) (T0 k) := isPeriodFrom_minPreperiod_minPeriod hW_per_ex
  have hT0_dvd_L : T0 k ∣ L := minPeriod_dvd hW_per_ex hL_pos hW_per_L
  let d := L / T0 k
  have hL_eq : L = d * T0 k := (Nat.div_mul_cancel hT0_dvd_L).symm
  have hd_pos : 1 ≤ d := by
    cases hd : d with
    | zero =>
      rw [hd, Nat.zero_mul] at hL_eq
      omega
    | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
  have hW_bool_per : ∀ x : ℕ, P0 k ≤ x → ((W k (x + T0 k) = true) ↔ (W k x = true)) := by
    intro x hx
    rw [hT0_per x hx]
  let P' := P + P0 k * q
  have hP'_ge_P : P ≤ P' := by omega
  have hnP'_ge_P0 : P0 k ≤ n P' := by
    have hid : P' ≤ n P' := hn_mono.id_le P'
    have hmul : P0 k ≤ P0 k * q := Nat.le_mul_of_pos_right (P0 k) hq_pos
    omega
  have hq_eq_dN : q = d * L0006.N k := by
    have h1 : ((Finset.Ico (n P') (n (P' + q))).filter (fun x : ℕ => W k x = true)).card = q := by
      rw [card_W_Ico_n k n hn_mono hW_iff P' (P' + q)]
      omega
    have h2 : ((Finset.Ico (n P') (n (P' + q))).filter (fun x : ℕ => W k x = true)).card =
        d * L0006.N k := by
      rw [hn_per_q P' hP'_ge_P, hL_eq]
      exact card_filter_Ico_add_mul (fun x : ℕ => W k x = true) hW_bool_per (n P') hnP'_ge_P0 d
    rw [← h1, h2]
  have hN_le_q : L0006.N k ≤ q := by
    rw [hq_eq_dN]
    exact Nat.le_mul_of_pos_left (L0006.N k) hd_pos
  exact ⟨hq_pos, hq_le, ⟨d, hd_pos, hq_eq_dN⟩, hT0_per, hN_le_q⟩

-- Step 5: 上界 er ≤ L0006.N k
private lemma upper_bound_er_le_N
    (k : ℕ)
    (rk : ℕ → ℕ) (Pr er : ℕ)
    (her_pos : 0 < er)
    (her_eq : er = minPeriod rk)
    (hrk_per : IsPeriodFrom rk Pr er)
    (hrk_per_ex : ∃ p t : ℕ, 0 < t ∧ IsPeriodFrom rk p t)
    (n : ℕ → ℕ) (hn_mono : StrictMono n)
    (hW_iff : ∀ x : ℕ, W k x = true ↔ ∃ i : ℕ, n i = x)
    (hgap_iff : ∀ i : ℕ, n (i + 1) - n i = k + 1 ↔ ∃ t : ℕ, i = iSeq rk t + rk t)
    (d : ℕ) (hd_pos : 1 ≤ d)
    (hq_eq_dN : (Finset.Ico Pr (Pr + er)).sum (fun t => rk t + 1) = d * L0006.N k)
    (hq_pos : 0 < (Finset.Ico Pr (Pr + er)).sum (fun t => rk t + 1))
    (hT0_per : IsPeriodFrom (W k) (P0 k) (T0 k)) :
    er ≤ L0006.N k := by
  let P := iSeq rk Pr
  let q := (Finset.Ico Pr (Pr + er)).sum (fun t => rk t + 1)
  have hW_bool_per : ∀ x : ℕ, P0 k ≤ x → ((W k (x + T0 k) = true) ↔ (W k x = true)) := by
    intro x hx
    rw [hT0_per x hx]
  let i_star := max (P0 k) P
  have hP0_le_istar : P0 k ≤ i_star := le_max_left _ _
  have hP_le_istar : P ≤ i_star := le_max_right _ _
  have hn_per_N : ∀ i : ℕ, i_star ≤ i → n (i + L0006.N k) = n i + T0 k := by
    intro i hi
    have hni_ge_P0 : P0 k ≤ n i := by
      have hid : i ≤ n i := hn_mono.id_le i
      omega
    have hWi : W k (n i) = true := (hW_iff (n i)).mpr ⟨i, rfl⟩
    have hWiT : W k (n i + T0 k) = true := by rw [hT0_per (n i) hni_ge_P0, hWi]
    obtain ⟨j, hj⟩ := (hW_iff (n i + T0 k)).mp hWiT
    have hi_le_j : i ≤ j := by
      by_contra hlt
      push_neg at hlt
      have := hn_mono hlt
      omega
    have hcard1 : ((Finset.Ico (n i) (n j)).filter (fun x : ℕ => W k x = true)).card = j - i :=
      card_W_Ico_n k n hn_mono hW_iff i j
    have hcard2 : ((Finset.Ico (n i) (n i + T0 k)).filter (fun x : ℕ => W k x = true)).card =
        L0006.N k :=
      card_filter_Ico_shift (fun x : ℕ => W k x = true) hW_bool_per (n i) hni_ge_P0
    rw [hj] at hcard1
    have hji : j - i = L0006.N k := by rw [← hcard1, hcard2]
    have hj_eq : j = i + L0006.N k := by omega
    rw [← hj_eq, hj]
  have hgap_per_N : ∀ i : ℕ, i_star ≤ i →
      n (i + L0006.N k + 1) - n (i + L0006.N k) = n (i + 1) - n i := by
    intro i hi
    have h1 := hn_per_N i hi
    have h2 := hn_per_N (i + 1) (by omega)
    have heq : i + 1 + L0006.N k = i + L0006.N k + 1 := by omega
    rw [heq] at h2
    omega
  let G : ℕ → Prop := fun i => n (i + 1) - n i = k + 1
  set c := ((Finset.Ico i_star (i_star + L0006.N k)).filter G).card
  have hc_le_N : c ≤ L0006.N k :=
    le_trans (Finset.card_filter_le _ _) (by simp [Nat.card_Ico])
  have hG_per : ∀ i : ℕ, i_star ≤ i → (G (i + L0006.N k) ↔ G i) := by
    intro i hi
    simp only [G, hgap_per_N i hi]
  have hG_shift : ∀ I : ℕ, i_star ≤ I → ((Finset.Ico I (I + L0006.N k)).filter G).card = c :=
    fun I hI => card_filter_Ico_shift G hG_per I hI
  have hG_mul : ∀ I : ℕ, i_star ≤ I →
      ((Finset.Ico I (I + d * L0006.N k)).filter G).card = d * c :=
    fun I hI => card_filter_Ico_add_mul G hG_per I hI d
  let t_star := max i_star Pr
  have hi_le_tstar : i_star ≤ t_star := le_max_left _ _
  have hPr_le_tstar : Pr ≤ t_star := le_max_right _ _
  have hc_pos : 0 < c := by
    have hI_ge : i_star ≤ iSeq rk t_star := by
      have hid : t_star ≤ iSeq rk t_star := (iSeq_strictMono rk).id_le t_star
      omega
    have hdc : d * c = ((Finset.Ico (iSeq rk t_star) (iSeq rk t_star + q)).filter G).card := by
      dsimp only [q]
      rw [hq_eq_dN, hG_mul (iSeq rk t_star) hI_ge]
    let rm := (t_star - Pr) % er
    have hrm_lt : rm < er := Nat.mod_lt (t_star - Pr) her_pos
    have hdiv : er * ((t_star - Pr) / er) + rm = t_star - Pr := Nat.div_add_mod (t_star - Pr) er
    have hrk_eq : rk t_star = rk (Pr + rm) := by
      have hts : t_star = Pr + rm + ((t_star - Pr) / er) * er := by
        have hcomm : ((t_star - Pr) / er) * er = er * ((t_star - Pr) / er) := Nat.mul_comm _ _
        omega
      rw [hts]
      exact isPeriodFrom_add_mul hrk_per ((t_star - Pr) / er) (Pr + rm) (by omega)
    have hrk_le_q : rk t_star + 1 ≤ q := by
      rw [hrk_eq]
      have hmem : Pr + rm ∈ Finset.Ico Pr (Pr + er) := by
        simp only [Finset.mem_Ico]; omega
      change rk (Pr + rm) + 1 ≤ (Finset.Ico Pr (Pr + er)).sum (fun t => rk t + 1)
      exact Finset.single_le_sum (f := fun t => rk t + 1) (fun _ _ => Nat.zero_le _) hmem
    have hmemG : iSeq rk t_star + rk t_star ∈
        (Finset.Ico (iSeq rk t_star) (iSeq rk t_star + q)).filter G := by
      simp only [Finset.mem_filter, Finset.mem_Ico, G]
      exact ⟨⟨by omega, by omega⟩, (hgap_iff _).mpr ⟨t_star, rfl⟩⟩
    have hcard_pos : 0 < ((Finset.Ico (iSeq rk t_star) (iSeq rk t_star + q)).filter G).card :=
      Finset.card_pos.mpr ⟨_, hmemG⟩
    rw [← hdc] at hcard_pos
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, Nat.mul_zero] at hcard_pos
    omega
  have hG_iSeq_step : ∀ t : ℕ, ((Finset.Ico (iSeq rk t) (iSeq rk (t + 1))).filter G).card = 1 := by
    intro t
    have hset : (Finset.Ico (iSeq rk t) (iSeq rk (t + 1))).filter G = {iSeq rk t + rk t} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton, G, hgap_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, s, rfl⟩
        have hst : s = t := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : iSeq rk (s + 1) ≤ iSeq rk t :=
              (iSeq_strictMono rk).monotone (by omega)
            simp only [iSeq] at hle
            omega
          · have hle : iSeq rk (t + 1) ≤ iSeq rk s :=
              (iSeq_strictMono rk).monotone (by omega)
            omega
        subst hst
        rfl
      · rintro rfl
        exact ⟨⟨by omega, by simp only [iSeq]; omega⟩, t, rfl⟩
    rw [hset, Finset.card_singleton]
  have hG_iSeq_add : ∀ t m : ℕ, ((Finset.Ico (iSeq rk t) (iSeq rk (t + m))).filter G).card = m := by
    intro t m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit := card_filter_Ico_split G
        ((iSeq_strictMono rk).monotone (by omega : t ≤ t + m))
        ((iSeq_strictMono rk).monotone (by omega : t + m ≤ t + (m + 1)))
      rw [hsplit, ih]
      have hsucc : t + (m + 1) = (t + m) + 1 := by omega
      rw [hsucc, hG_iSeq_step]
  have hiSeq_per_c : ∀ t : ℕ, t_star + 1 ≤ t → iSeq rk (t + c) = iSeq rk t + L0006.N k := by
    intro t ht
    have hIt_ge : i_star ≤ iSeq rk t := by
      have hid : t ≤ iSeq rk t := (iSeq_strictMono rk).id_le t
      omega
    have h1 : ((Finset.Ico (iSeq rk t) (iSeq rk (t + c))).filter G).card = c :=
      hG_iSeq_add t c
    have h2 : ((Finset.Ico (iSeq rk t) (iSeq rk t + L0006.N k)).filter G).card = c :=
      hG_shift (iSeq rk t) hIt_ge
    let last1 := iSeq rk (t + c) - 1
    let last2 := iSeq rk t + L0006.N k - 1
    have hN_pos : 0 < L0006.N k := by
      by_contra h0
      have hN0 : L0006.N k = 0 := by omega
      rw [hN0, Nat.mul_zero] at hq_eq_dN
      omega
    have hlast1_ge : iSeq rk t ≤ last1 := by
      have hlt : iSeq rk t < iSeq rk (t + c) := iSeq_strictMono rk (by omega)
      omega
    have hlast1_G : G last1 := by
      obtain ⟨m, hm⟩ : ∃ m : ℕ, t + c = m + 1 := ⟨t + c - 1, by omega⟩
      refine (hgap_iff last1).mpr ⟨m, ?_⟩
      show iSeq rk (t + c) - 1 = iSeq rk m + rk m
      rw [hm]
      simp only [iSeq]
      omega
    have hlast2_ge : iSeq rk t ≤ last2 := by omega
    have hlast2_G : G last2 := by
      have htm1_ge : i_star ≤ iSeq rk t - 1 := by
        have ht1 : t_star ≤ t - 1 := by omega
        have hle1 : i_star ≤ iSeq rk (t - 1) := by
          have hid : t - 1 ≤ iSeq rk (t - 1) := (iSeq_strictMono rk).id_le (t - 1)
          omega
        have hlt1 : iSeq rk (t - 1) < iSeq rk t := iSeq_strictMono rk (by omega)
        omega
      have hprev_G : G (iSeq rk t - 1) := by
        obtain ⟨m, hm⟩ : ∃ m : ℕ, t = m + 1 := ⟨t - 1, by omega⟩
        refine (hgap_iff (iSeq rk t - 1)).mpr ⟨m, ?_⟩
        rw [hm]
        simp only [iSeq]
        omega
      have hshift_G : G (iSeq rk t - 1 + L0006.N k) := (hG_per (iSeq rk t - 1) htm1_ge).mpr hprev_G
      have hidx : iSeq rk t - 1 + L0006.N k = last2 := by
        have hpos : 0 < iSeq rk t := by
          have hid : t ≤ iSeq rk t := (iSeq_strictMono rk).id_le t
          omega
        omega
      rw [← hidx]
      exact hshift_G
    rcases lt_trichotomy (iSeq rk (t + c)) (iSeq rk t + L0006.N k) with hlt | heq | hgt
    · have hsub : (Finset.Ico (iSeq rk t) (iSeq rk (t + c))).filter G ⊆
          (Finset.Ico (iSeq rk t) (iSeq rk t + L0006.N k)).filter G := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
        exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
      have hx2 : last2 ∈ (Finset.Ico (iSeq rk t) (iSeq rk t + L0006.N k)).filter G := by
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hlast2_ge, by omega⟩, hlast2_G⟩
      have hx1 : last2 ∉ (Finset.Ico (iSeq rk t) (iSeq rk (t + c))).filter G := by
        simp only [Finset.mem_filter, Finset.mem_Ico]
        intro hx
        omega
      have hss := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hx1 (h ▸ hx2)⟩
      have hcard_lt := Finset.card_lt_card hss
      rw [h1, h2] at hcard_lt
      omega
    · exact heq
    · have hsub : (Finset.Ico (iSeq rk t) (iSeq rk t + L0006.N k)).filter G ⊆
          (Finset.Ico (iSeq rk t) (iSeq rk (t + c))).filter G := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
        exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
      have hx2 : last1 ∈ (Finset.Ico (iSeq rk t) (iSeq rk (t + c))).filter G := by
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hlast1_ge, by omega⟩, hlast1_G⟩
      have hx1 : last1 ∉ (Finset.Ico (iSeq rk t) (iSeq rk t + L0006.N k)).filter G := by
        simp only [Finset.mem_filter, Finset.mem_Ico]
        intro hx
        omega
      have hss := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hx1 (h ▸ hx2)⟩
      have hcard_lt := Finset.card_lt_card hss
      rw [h1, h2] at hcard_lt
      omega
  have hrk_per_c : IsPeriodFrom rk (t_star + 1) c := by
    intro t ht
    have ha := hiSeq_per_c t ht
    have hb := hiSeq_per_c (t + 1) (by omega)
    have hidx : t + 1 + c = t + c + 1 := by omega
    rw [hidx] at hb
    simp only [iSeq] at hb
    omega
  have her_dvd_c : er ∣ c := by
    rw [her_eq]
    exact minPeriod_dvd hrk_per_ex hc_pos hrk_per_c
  have her_le_c : er ≤ c := Nat.le_of_dvd hc_pos her_dvd_c
  exact le_trans her_le_c hc_le_N

/-! ### 主定理 `L0008` -/

theorem L0008 : L0008.Stmt := by
  intro k hk hk8
  rcases L0006 with ⟨hL6_1, _, hL6_3⟩
  rcases hL6_1 k hk hk8 with ⟨hFE_inI, hS0_inI, hFirstZero⟩
  obtain ⟨Z, rk, hRun, hrk_per_ex⟩ :=
    exists_run_seq_periodic k hk hFE_inI hS0_inI hFirstZero
  have her_pos : 0 < minPeriod rk := minPeriod_pos hrk_per_ex
  have hrk_per : IsPeriodFrom rk (minPreperiod rk) (minPeriod rk) :=
    isPeriodFrom_minPreperiod_minPeriod hrk_per_ex
  obtain ⟨n, hn_mono, hW_iff, hS_step, _, _, _, _⟩ := hL6_3 k hk hk8
  let S : ℕ → (Fin k → Bool) :=
    fun i idx => decide (L k (n i + (idx.val + 1)) = Label.single (idx.val + 1))
  have hn0 : n 0 = 0 := by
    obtain ⟨i, hi⟩ := (hW_iff 0).mp (W_zero k)
    have hle : n 0 ≤ n i := hn_mono.monotone (Nat.zero_le i)
    omega
  have hS0 : S 0 = L0006.S0 k := by
    funext idx
    simp [S, L0006.S0, hn0]
  obtain ⟨hgap_cases, hgap_iff⟩ :=
    gap_cases_and_iff k hk Z rk hRun n S hS0 hS_step
  obtain ⟨hq_pos, hq_le, ⟨d, hd_pos, hq_eq_dN⟩, hT0_per, hN_le_q⟩ :=
    lower_bound_and_period_W k hk rk (minPreperiod rk) (minPeriod rk) her_pos hrk_per
      (fun t => (hRun.2.1 t).1) n hn_mono hW_iff hgap_cases hgap_iff
  have her_le_N : minPeriod rk ≤ L0006.N k :=
    upper_bound_er_le_N k rk (minPreperiod rk) (minPeriod rk) her_pos rfl hrk_per hrk_per_ex
      n hn_mono hW_iff hgap_iff d hd_pos hq_eq_dN hq_pos hT0_per
  exact ⟨Z, rk, hRun, hrk_per_ex, her_pos, her_le_N, hN_le_q, hq_le⟩

end NimD
