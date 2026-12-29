import NimA.Statements.L0007

set_option autoImplicit false

namespace NimA

open L0007

private theorem labelAt_succ_eq_moveSet (k m : ℕ) :
    labelAt k (m + 1) = labelOfFinset (moveSet k (m + 1)) := by
  rw [labelAt]
  congr 1
  unfold moveSet
  apply Finset.filter_congr
  intro x hx
  simp only [Finset.mem_image, Finset.mem_range] at hx
  rcases hx with ⟨a, ha, rfl⟩
  have h : 0 < a + 1 ∧ a + 1 ≤ m + 1 := by omega
  simp [h]

private theorem mem_moveSet_iff (k n x : ℕ) :
    x ∈ moveSet k n ↔ 1 ≤ x ∧ x ≤ min n k ∧ isWinningMove (labelAt k (n - x)) x = true := by
  unfold moveSet
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hw⟩
    exact ⟨by omega, by omega, hw⟩
  · rintro ⟨h1, h2, hw⟩
    exact ⟨⟨x - 1, by omega, by omega⟩, hw⟩

private theorem labelOfFinset_eq_top_iff (s : Finset ℕ) :
    labelOfFinset s = .top ↔ s = ∅ := by
  unfold labelOfFinset
  cases hc : s.card with
  | zero =>
    simp [Finset.card_eq_zero.mp hc]
  | succ m =>
    cases m with
    | zero =>
      constructor
      · intro h; cases h
      · intro hs; subst hs; simp at hc
    | succ m' =>
      constructor
      · intro h; cases h
      · intro hs; subst hs; simp at hc

private theorem labelOfFinset_eq_single_iff (s : Finset ℕ) (q : ℕ) :
    labelOfFinset s = .single q ↔ s = {q} := by
  unfold labelOfFinset
  cases hc : s.card with
  | zero =>
    constructor
    · intro h; cases h
    · intro hs; subst hs; simp at hc
  | succ m =>
    cases m with
    | zero =>
      rcases Finset.card_eq_one.mp hc with ⟨a, rfl⟩
      simp
    | succ m' =>
      constructor
      · intro h; cases h
      · intro hs; subst hs; simp at hc

private theorem mem_implies_labelOfFinset_eq_single_or_bot {s : Finset ℕ} {d : ℕ} (hd : d ∈ s) :
    labelOfFinset s = .single d ∨ labelOfFinset s = .bot := by
  unfold labelOfFinset
  cases hc : s.card with
  | zero =>
    rw [Finset.card_eq_zero.mp hc] at hd
    simp at hd
  | succ m =>
    cases m with
    | zero =>
      rcases Finset.card_eq_one.mp hc with ⟨a, rfl⟩
      simp only [Finset.mem_singleton] at hd
      subst hd
      left
      simp
    | succ m' =>
      right
      rfl

private theorem isWinningMove_eq_true_iff (l : Label) (x : ℕ) :
    isWinningMove l x = true ↔ l = .top ∨ l = .single x := by
  cases l with
  | top => simp [isWinningMove]
  | bot => simp [isWinningMove]
  | single q => simp [isWinningMove]

private theorem labelAt_add_ne_top_of_top {k n₀ d : ℕ} (h0 : labelAt k n₀ = .top)
    (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    labelAt k (n₀ + d) = .single d ∨ labelAt k (n₀ + d) = .bot := by
  have heq : n₀ + d = (n₀ + d - 1) + 1 := by omega
  rw [heq, labelAt_succ_eq_moveSet]
  apply mem_implies_labelOfFinset_eq_single_or_bot
  rw [mem_moveSet_iff]
  refine ⟨hd1, by omega, ?_⟩
  have hsub : n₀ + d - 1 + 1 - d = n₀ := by omega
  rw [hsub, h0]
  rfl

private theorem labelAt_single_bounds {k n q : ℕ} (h : labelAt k n = .single q) :
    1 ≤ q ∧ q ≤ k := by
  cases n with
  | zero =>
    rw [labelAt] at h
    cases h
  | succ m =>
    rw [labelAt_succ_eq_moveSet, labelOfFinset_eq_single_iff] at h
    have hmem : q ∈ moveSet k (m + 1) := by
      rw [h]
      exact Finset.mem_singleton_self q
    rw [mem_moveSet_iff] at hmem
    omega

private theorem part1 (k n₀ : ℕ) (hk : 2 ≤ k) (h0 : labelAt k n₀ = .top) :
    labelAt k (n₀ + k + 1) = .top ∨ labelAt k (n₀ + k + 2) = .top := by
  by_cases heven : k % 2 = 0
  · left
    have heq : n₀ + k + 1 = (n₀ + k) + 1 := by omega
    rw [heq, labelAt_succ_eq_moveSet, labelOfFinset_eq_top_iff]
    ext x
    constructor
    · intro hx
      rw [mem_moveSet_iff] at hx
      rcases hx with ⟨hx1, hxk, hw⟩
      rw [isWinningMove_eq_true_iff] at hw
      have hxk' : x ≤ k := by omega
      have hsub : n₀ + k + 1 - x = n₀ + (k + 1 - x) := by omega
      rw [hsub] at hw
      have hnt := labelAt_add_ne_top_of_top h0 (d := k + 1 - x) (by omega) (by omega)
      rcases hw with ht | hs
      · rcases hnt with hs' | hb'
        · rw [ht] at hs'; cases hs'
        · rw [ht] at hb'; cases hb'
      · rcases hnt with hs' | hb'
        · rw [hs] at hs'
          injection hs' with hdx
          omega
        · rw [hs] at hb'; cases hb'
    · intro hx
      simp at hx
  · by_cases h1 : labelAt k (n₀ + k + 1) = .top
    · exact Or.inl h1
    · right
      have hnot1 : labelAt k (n₀ + k + 1) ≠ .single 1 := by
        intro hs1
        have heq1 : n₀ + k + 1 = (n₀ + k) + 1 := by omega
        rw [heq1, labelAt_succ_eq_moveSet, labelOfFinset_eq_single_iff] at hs1
        have hmem1 : 1 ∈ moveSet k (n₀ + k + 1) := by
          rw [hs1]
          exact Finset.mem_singleton_self 1
        rw [mem_moveSet_iff] at hmem1
        rcases hmem1 with ⟨_, _, hw1⟩
        rw [isWinningMove_eq_true_iff] at hw1
        have hsub1 : n₀ + k + 1 - 1 = n₀ + k := by omega
        rw [hsub1] at hw1
        have hntk := labelAt_add_ne_top_of_top h0 (d := k) (by omega) (by omega)
        rcases hw1 with ht | hs
        · rcases hntk with hs' | hb'
          · rw [ht] at hs'; cases hs'
          · rw [ht] at hb'; cases hb'
        · rcases hntk with hs' | hb'
          · rw [hs] at hs'
            injection hs' with hkeq
            omega
          · rw [hs] at hb'; cases hb'
      have heq2 : n₀ + k + 2 = (n₀ + k + 1) + 1 := by omega
      rw [heq2, labelAt_succ_eq_moveSet, labelOfFinset_eq_top_iff]
      ext x
      constructor
      · intro hx
        rw [mem_moveSet_iff] at hx
        rcases hx with ⟨hx1, hxk, hw⟩
        rw [isWinningMove_eq_true_iff] at hw
        have hxk' : x ≤ k := by omega
        by_cases hx_one : x = 1
        · subst hx_one
          have hsub1 : n₀ + k + 1 + 1 - 1 = n₀ + k + 1 := by omega
          rw [hsub1] at hw
          rcases hw with ht | hs
          · exact False.elim (h1 ht)
          · exact False.elim (hnot1 hs)
        · have hsub2 : n₀ + k + 1 + 1 - x = n₀ + (k + 2 - x) := by omega
          rw [hsub2] at hw
          have hnt := labelAt_add_ne_top_of_top h0 (d := k + 2 - x) (by omega) (by omega)
          rcases hw with ht | hs
          · rcases hnt with hs' | hb'
            · rw [ht] at hs'; cases hs'
            · rw [ht] at hb'; cases hb'
          · rcases hnt with hs' | hb'
            · rw [hs] at hs'
              injection hs' with hdx
              omega
            · rw [hs] at hb'; cases hb'
      · intro hx
        simp at hx

private def encodeLabel (k : ℕ) (l : Label) : Fin (k + 3) :=
  match l with
  | .top => ⟨0, by omega⟩
  | .bot => ⟨1, by omega⟩
  | .single q =>
    if h : q ≤ k then
      ⟨q + 2, by omega⟩
    else
      ⟨0, by omega⟩

private theorem encodeLabel_eq_of_bounds {k : ℕ} {l₁ l₂ : Label}
    (hb₁ : ∀ q, l₁ = .single q → q ≤ k)
    (hb₂ : ∀ q, l₂ = .single q → q ≤ k)
    (h : encodeLabel k l₁ = encodeLabel k l₂) :
    l₁ = l₂ := by
  cases l₁ with
  | top =>
    cases l₂ with
    | top => rfl
    | bot =>
      have hv := congrArg Fin.val h
      simp [encodeLabel] at hv
    | single q =>
      have hq := hb₂ q rfl
      have hv := congrArg Fin.val h
      simp [encodeLabel, dif_pos hq] at hv
  | bot =>
    cases l₂ with
    | top =>
      have hv := congrArg Fin.val h
      simp [encodeLabel] at hv
    | bot => rfl
    | single q =>
      have hq := hb₂ q rfl
      have hv := congrArg Fin.val h
      simp [encodeLabel, dif_pos hq] at hv
  | single q₁ =>
    have hq₁ := hb₁ q₁ rfl
    cases l₂ with
    | top =>
      have hv := congrArg Fin.val h
      simp [encodeLabel, dif_pos hq₁] at hv
    | bot =>
      have hv := congrArg Fin.val h
      simp [encodeLabel, dif_pos hq₁] at hv
    | single q₂ =>
      have hq₂ := hb₂ q₂ rfl
      have hv := congrArg Fin.val h
      simp only [encodeLabel, dif_pos hq₁, dif_pos hq₂] at hv
      exact congrArg Label.single (by omega)

private theorem labelAt_eq_of_encode_eq {k n₁ n₂ : ℕ}
    (h : encodeLabel k (labelAt k n₁) = encodeLabel k (labelAt k n₂)) :
    labelAt k n₁ = labelAt k n₂ :=
  encodeLabel_eq_of_bounds
    (fun _ hq => (labelAt_single_bounds hq).2)
    (fun _ hq => (labelAt_single_bounds hq).2)
    h

private def win (k n : ℕ) : Fin k → Fin (k + 3) :=
  fun r => encodeLabel k (labelAt k (n + r.val))

private theorem labelAt_add_k_eq {k u v : ℕ} (hk : 1 ≤ k)
    (h : ∀ r : ℕ, r < k → labelAt k (u + r) = labelAt k (v + r)) :
    labelAt k (u + k) = labelAt k (v + k) := by
  have hu : u + k = (u + k - 1) + 1 := by omega
  have hv : v + k = (v + k - 1) + 1 := by omega
  rw [hu, hv, labelAt_succ_eq_moveSet, labelAt_succ_eq_moveSet]
  congr 1
  ext x
  rw [mem_moveSet_iff, mem_moveSet_iff]
  have hminu : min (u + k - 1 + 1) k = k := by omega
  have hminv : min (v + k - 1 + 1) k = k := by omega
  rw [hminu, hminv]
  constructor
  · rintro ⟨hx1, hxk, hw⟩
    refine ⟨hx1, hxk, ?_⟩
    have hsu : u + k - 1 + 1 - x = u + (k - x) := by omega
    have hsv : v + k - 1 + 1 - x = v + (k - x) := by omega
    rw [hsv, ← h (k - x) (by omega), ← hsu]
    exact hw
  · rintro ⟨hx1, hxk, hw⟩
    refine ⟨hx1, hxk, ?_⟩
    have hsu : u + k - 1 + 1 - x = u + (k - x) := by omega
    have hsv : v + k - 1 + 1 - x = v + (k - x) := by omega
    rw [hsu, h (k - x) (by omega), ← hsv]
    exact hw

private def topSeq (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    match labelAt k (topSeq k t + k + 1) with
    | .top => topSeq k t + k + 1
    | _ => topSeq k t + k + 2

private theorem part2 (k : ℕ) (hk : 2 ≤ k) :
    ∃ (P T : ℕ), 1 ≤ T ∧
      (∀ n : ℕ, P ≤ n → W k (n + T) = W k n) ∧
      (∃ n : ℕ, P ≤ n ∧ W k n = 1) := by
  obtain ⟨a, b, hab, hwin⟩ := Finite.exists_ne_map_eq_of_infinite (win k)
  have ⟨i, j, hij, hwin'⟩ : ∃ i j : ℕ, i < j ∧ win k i = win k j := by
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hwin⟩
    · exact ⟨b, a, h, hwin.symm⟩
  have hbase : ∀ r : ℕ, r < k → labelAt k (i + r) = labelAt k (j + r) := by
    intro r hr
    apply labelAt_eq_of_encode_eq
    have := congrFun hwin' ⟨r, hr⟩
    simpa [win] using this
  have hper : ∀ m : ℕ, labelAt k (i + m) = labelAt k (j + m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < k
      · exact hbase m hm
      · have hprev : ∀ r : ℕ, r < k →
            labelAt k ((i + (m - k)) + r) = labelAt k ((j + (m - k)) + r) := by
          intro r hr
          have h1 : i + (m - k) + r = i + (m - k + r) := by omega
          have h2 : j + (m - k) + r = j + (m - k + r) := by omega
          rw [h1, h2]
          exact ih (m - k + r) (by omega)
        have hstep := labelAt_add_k_eq (by omega) hprev
        have h1 : i + (m - k) + k = i + m := by omega
        have h2 : j + (m - k) + k = j + m := by omega
        rw [h1, h2] at hstep
        exact hstep
  have hseq : ∀ t : ℕ, labelAt k (topSeq k t) = .top ∧ t * (k + 1) ≤ topSeq k t := by
    intro t
    induction t with
    | zero =>
      exact ⟨by rw [topSeq, labelAt], by rw [topSeq]; omega⟩
    | succ t ih =>
      rcases ih with ⟨htop, hle⟩
      have hstep := part1 k (topSeq k t) hk htop
      rw [topSeq]
      cases h1 : labelAt k (topSeq k t + k + 1) with
      | top =>
        dsimp only
        refine ⟨h1, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]
        omega
      | bot =>
        dsimp only
        have h2 : labelAt k (topSeq k t + k + 2) = .top := by
          rcases hstep with ht | h2
          · rw [h1] at ht; cases ht
          · exact h2
        refine ⟨h2, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]
        omega
      | single q =>
        dsimp only
        have h2 : labelAt k (topSeq k t + k + 2) = .top := by
          rcases hstep with ht | h2
          · rw [h1] at ht; cases ht
          · exact h2
        refine ⟨h2, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]
        omega
  refine ⟨i, j - i, by omega, ?_, ?_⟩
  · intro n hn
    have h1 : i + (n - i) = n := by omega
    have h2 : j + (n - i) = n + (j - i) := by omega
    have hl : labelAt k (n + (j - i)) = labelAt k n := by
      have hp := hper (n - i)
      rw [h1, h2] at hp
      exact hp.symm
    unfold W
    rw [hl]
  · refine ⟨topSeq k i, ?_, ?_⟩
    · have hmul : i ≤ i * (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      exact Nat.le_trans hmul (hseq i).2
    · unfold W
      rw [(hseq i).1]

theorem L0007 : L0007.Stmt :=
  ⟨part1, part2⟩

end NimA
