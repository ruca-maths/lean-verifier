import dowker_space.Statements.L0265
import dowker_space.Lemmas.L0001
import dowker_space.Lemmas.L0002
import dowker_space.Lemmas.L0264

namespace dowker_space

universe u

/-- 閉部分空間の閉集合の像は元の空間でも閉集合。 -/
private lemma isClosed_image_val {X : Type u} [TopologicalSpace X]
    {Y : Set X} (hY_closed : IsClosed Y)
    {A : Set (Subtype Y)} (hA_closed : IsClosed A) :
    IsClosed (Subtype.val '' A) := by
  obtain ⟨E, hE_closed, hE_eq⟩ := isClosed_induced_iff.mp hA_closed
  have h_eq : Subtype.val '' A = E ∩ Y := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, a.2⟩
      have : a ∈ Subtype.val ⁻¹' E := by rwa [hE_eq]
      exact this
    · rintro ⟨hxE, hxY⟩
      refine ⟨⟨x, hxY⟩, ?_, rfl⟩
      rw [← hE_eq]
      exact hxE
  rw [h_eq]
  exact hE_closed.inter hY_closed

/-- `K : Set (Subtype Y)` の `CountablyParacompactSpace` の否定を、
同相な `Subtype.val '' K : Set X` 上へ輸送する（`L0001` のみを経由）。 -/
private lemma not_cp_image_val {X : Type u} [TopologicalSpace X]
    {Y : Set X} (hY_closed : IsClosed Y) (hX_norm : NormalSpace X)
    {K : Set (Subtype Y)} (hK_closed : IsClosed K)
    (hNotCP : ¬ CountablyParacompactSpace (Subtype K)) :
    ¬ CountablyParacompactSpace (Subtype (Subtype.val '' K)) := by
  haveI : NormalSpace (Subtype Y) := (L0002.{u} X Y hY_closed).2.1 hX_norm
  haveI : NormalSpace (Subtype K) := (L0002.{u} (Subtype Y) K hK_closed).2.1 inferInstance
  have hImg_closed : IsClosed (Subtype.val '' K) := isClosed_image_val hY_closed hK_closed
  haveI : NormalSpace (Subtype (Subtype.val '' K)) :=
    (L0002.{u} X (Subtype.val '' K) hImg_closed).2.1 hX_norm
  let f : Subtype K → Subtype (Subtype.val '' K) :=
    fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  let g : Subtype (Subtype.val '' K) → Subtype K :=
    fun y => ⟨⟨y.1, by obtain ⟨k, _, hk⟩ := y.2; rw [← hk]; exact k.2⟩, by
      obtain ⟨k, hk, heq⟩ := y.2
      have hk_eq : (⟨y.1, by rw [← heq]; exact k.2⟩ : Subtype Y) = k := Subtype.ext heq.symm
      rwa [hk_eq]⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  have hg_cont : Continuous g :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  have hgf : ∀ x : Subtype K, g (f x) = x := fun x => by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  intro hCP
  apply hNotCP
  refine (L0001.{u} (Subtype K)).1.mpr ?_
  intro F hF_closed hF_anti hF_empty
  let F' : ℕ → Set (Subtype (Subtype.val '' K)) := fun n => g ⁻¹' F n
  have hF'_closed : ∀ n, IsClosed (F' n) := fun n => (hF_closed n).preimage hg_cont
  have hF'_anti : Antitone F' := fun m n hmn y hy => hF_anti hmn hy
  have hF'_empty : (⋂ n, F' n) = ∅ := by
    ext y
    constructor
    · intro hy
      have : g y ∈ ⋂ n, F n := Set.mem_iInter.mpr (fun n => Set.mem_iInter.mp hy n)
      rw [hF_empty] at this
      exact this
    · intro hy
      exact False.elim hy
  obtain ⟨U', hU'_open, hFU', hU'_empty⟩ :=
    (L0001.{u} (Subtype (Subtype.val '' K))).1.mp hCP F' hF'_closed hF'_anti hF'_empty
  refine ⟨fun n => f ⁻¹' U' n, fun n => (hU'_open n).preimage hf_cont, ?_, ?_⟩
  · intro n x hx
    change f x ∈ U' n
    apply hFU' n
    change g (f x) ∈ F n
    rw [hgf]
    exact hx
  · ext x
    constructor
    · intro hx
      have : f x ∈ ⋂ n, U' n := Set.mem_iInter.mpr (fun n => Set.mem_iInter.mp hx n)
      rw [hU'_empty] at this
      exact this
    · intro hx
      exact False.elim hx

/-- 帰納構成の各段 `n` における状態と不変条件 (IH1)–(IH6)。 -/
private structure L0265State (X : Type u) [TopologicalSpace X] (n : ℕ) where
  Y : ℕ → Set X
  B : ℕ → Set X
  V : ℕ → Set X
  hY0 : Y 0 = Set.univ
  hY_prop : ∀ k ≤ n, IsClosed (Y k) ∧ IsDowkerSpace (Subtype (Y k))
  hY_mono : ∀ k < n, Y (k + 1) ⊆ Y k
  hB_prop : ∀ k < n, IsClosed (B k) ∧ Cardinal.mk (Subtype (B k)) = Cardinal.aleph 1
  hV_prop : ∀ k < n, IsOpen (V k) ∧ B k ⊆ V k ∩ Y k
  hVY_disj : ∀ k < n, closure (V k) ∩ Y (k + 1) = ∅
  hVV_disj : ∀ j k, j < k → k < n → closure (V j) ∩ closure (V k) = ∅

/-- 1段延長 `n → n + 1` の構成補題。 -/
private lemma L0265_step {X : Type u} [TopologicalSpace X]
    (hDowker : IsDowkerSpace X)
    (hCard : Cardinal.mk X = Cardinal.aleph 1)
    (hUncount : ∀ Y : Set X,
      IsClosed Y →
      IsDowkerSpace (Subtype Y) →
      ¬ (∀ A B : Set (Subtype Y),
          IsClosed A → IsClosed B → Disjoint A B → A.Countable ∨ B.Countable))
    {n : ℕ} (s : L0265State X n) :
    ∃ s' : L0265State X (n + 1),
      (∀ k ≤ n, s'.Y k = s.Y k) ∧
      (∀ k < n, s'.B k = s.B k) ∧
      (∀ k < n, s'.V k = s.V k) := by
  haveI : NormalSpace X := hDowker.1.toNormalSpace
  have hYn_closed : IsClosed (s.Y n) := (s.hY_prop n le_rfl).1
  have hYn_dowker : IsDowkerSpace (Subtype (s.Y n)) := (s.hY_prop n le_rfl).2
  haveI : NormalSpace (Subtype (s.Y n)) := hYn_dowker.1.toNormalSpace
  -- 1. Y_n 内に非可算な互いに素閉集合 A, B を取る
  have h_exists_AB : ∃ A B : Set (Subtype (s.Y n)),
      IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧ ¬ A.Countable ∧ ¬ B.Countable := by
    by_contra h
    apply hUncount (s.Y n) hYn_closed hYn_dowker
    intro A B hA hB hAB
    by_contra hABc
    exact h ⟨A, B, hA, hB, hAB, fun hAc => hABc (Or.inl hAc), fun hBc => hABc (Or.inr hBc)⟩
  obtain ⟨A, B, hA_closed, hB_closed, hAB_disj, hA_uncount, hB_uncount⟩ := h_exists_AB
  -- 2. 正規性で互いに素な開集合 U_A, U_B により分離する
  obtain ⟨UA, UB, hUA_open, hUB_open, hA_sub, hB_sub, hUAB_disj⟩ :=
    normal_separation hA_closed hB_closed hAB_disj
  -- 3. L0264 により K_A = UAᶜ, K_B = UBᶜ の少なくとも一方は可算パラコンパクトでない
  have hKA_closed : IsClosed UAᶜ := hUA_open.isClosed_compl
  have hKB_closed : IsClosed UBᶜ := hUB_open.isClosed_compl
  have hK_union : UAᶜ ∪ UBᶜ = Set.univ := by
    rw [← Set.compl_inter, Set.disjoint_iff_inter_eq_empty.mp hUAB_disj, Set.compl_empty]
  have h_not_both : ¬ CountablyParacompactSpace (Subtype UAᶜ) ∨
      ¬ CountablyParacompactSpace (Subtype UBᶜ) := by
    by_cases hKA : CountablyParacompactSpace (Subtype UAᶜ)
    · right
      intro hKB
      exact hYn_dowker.2 (L0264.{u} (Subtype (s.Y n)) UAᶜ UBᶜ inferInstance
        hKA_closed hKB_closed hK_union hKA hKB)
    · exact Or.inl hKA
  -- 4. 対称に (A₀, K) を選ぶ
  have h_choose : ∃ (A₀ K : Set (Subtype (s.Y n))),
      IsClosed A₀ ∧ ¬ A₀.Countable ∧
      IsClosed K ∧ ¬ CountablyParacompactSpace (Subtype K) ∧
      Disjoint A₀ K := by
    rcases h_not_both with hKA | hKB
    · exact ⟨A, UAᶜ, hA_closed, hA_uncount, hKA_closed, hKA,
        Set.disjoint_left.mpr (fun x hx hx' => hx' (hA_sub hx))⟩
    · exact ⟨B, UBᶜ, hB_closed, hB_uncount, hKB_closed, hKB,
        Set.disjoint_left.mpr (fun x hx hx' => hx' (hB_sub hx))⟩
  obtain ⟨A₀, K, hA₀_closed, hA₀_uncount, hK_closed, hK_notCP, hA₀K_disj⟩ := h_choose
  -- 5. X 上の閉集合 B_curr, Y_next を定義
  let B_curr : Set X := Subtype.val '' A₀
  let Y_next : Set X := Subtype.val '' K
  have hBcurr_sub : B_curr ⊆ s.Y n := by
    rintro x ⟨a, _, rfl⟩
    exact a.2
  have hYnext_sub : Y_next ⊆ s.Y n := by
    rintro x ⟨k, _, rfl⟩
    exact k.2
  have hBcurr_closed : IsClosed B_curr := isClosed_image_val hYn_closed hA₀_closed
  have hYnext_closed : IsClosed Y_next := isClosed_image_val hYn_closed hK_closed
  have hBY_disj : Disjoint B_curr Y_next := by
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨k, hk, heq⟩
    have hka : k = a := Subtype.ext heq
    rw [hka] at hk
    exact Set.disjoint_left.mp hA₀K_disj ha hk
  -- B_curr の濃度 = ℵ₁
  have hBcurr_card : Cardinal.mk (Subtype B_curr) = Cardinal.aleph 1 := by
    have hB_uncount' : ¬ B_curr.Countable := by
      intro hBc
      have hpre : Subtype.val ⁻¹' B_curr = A₀ :=
        Set.preimage_image_eq A₀ Subtype.val_injective
      apply hA₀_uncount
      rw [← hpre]
      exact hBc.preimage Subtype.val_injective
    have hB_not_countable : ¬ Countable (Subtype B_curr) :=
      mt Set.countable_coe_iff.mpr hB_uncount'
    have h_gt : Cardinal.aleph0 < Cardinal.mk (Subtype B_curr) := by
      rw [← not_le]
      intro hle
      exact hB_not_countable (Cardinal.mk_le_aleph0_iff.mp hle)
    have h_ge : Cardinal.aleph 1 ≤ Cardinal.mk (Subtype B_curr) := by
      have h1 : (1 : Ordinal.{u}) = Order.succ 0 := (Ordinal.succ_zero).symm
      rw [h1, Cardinal.aleph_succ, Cardinal.aleph_zero]
      exact Order.succ_le_of_lt h_gt
    have h_le : Cardinal.mk (Subtype B_curr) ≤ Cardinal.aleph 1 := by
      rw [← hCard]
      exact Cardinal.mk_subtype_le B_curr
    exact le_antisymm h_le h_ge
  -- Y_next は Dowker 空間
  have hYnext_dowker : IsDowkerSpace (Subtype Y_next) :=
    ⟨(L0002.{u} X Y_next hYnext_closed).2.2 hDowker.1,
     not_cp_image_val hYn_closed hDowker.1.toNormalSpace hK_closed hK_notCP⟩
  -- 6. Y_n ⊆ Y_{k+1} (k < n) を帰納法で確認
  have hY_anti : ∀ i j, i ≤ j → j ≤ n → s.Y j ⊆ s.Y i := by
    intro i j hij hjn
    induction j, hij using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ j hij ih =>
      exact (s.hY_mono j (Nat.lt_of_succ_le hjn)).trans (ih (Nat.le_of_succ_le hjn))
  -- 7. 有限和 C_n と B_curr を正規性で分離し V_curr を得る
  let C_n : Set X := Y_next ∪ ⋃ (k : ℕ) (_ : k < n), closure (s.V k)
  have hUnion_closed : IsClosed (⋃ (k : ℕ) (_ : k < n), closure (s.V k)) := by
    have : ∀ m : ℕ, IsClosed (⋃ (k : ℕ) (_ : k < m), closure (s.V k)) := by
      intro m
      induction m with
      | zero =>
        have h0 : (⋃ (k : ℕ) (_ : k < 0), closure (s.V k)) = ∅ := by
          ext x
          constructor
          · intro hx
            rcases Set.mem_iUnion.mp hx with ⟨k, hx⟩
            rcases Set.mem_iUnion.mp hx with ⟨hk, _⟩
            exact (Nat.not_lt_zero k hk).elim
          · intro hx
            exact False.elim hx
        rw [h0]
        exact isClosed_empty
      | succ m ih =>
        have h_eq : (⋃ (k : ℕ) (_ : k < m + 1), closure (s.V k)) =
            (⋃ (k : ℕ) (_ : k < m), closure (s.V k)) ∪ closure (s.V m) := by
          ext x
          constructor
          · intro hx
            rcases Set.mem_iUnion.mp hx with ⟨k, hx⟩
            rcases Set.mem_iUnion.mp hx with ⟨hk, hxk⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact Or.inl (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hlt, hxk⟩⟩)
            · exact Or.inr hxk
          · rintro (hx | hx)
            · rcases Set.mem_iUnion.mp hx with ⟨k, hx⟩
              rcases Set.mem_iUnion.mp hx with ⟨hk, hxk⟩
              exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Nat.lt_succ_of_lt hk, hxk⟩⟩
            · exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨Nat.lt_succ_self m, hx⟩⟩
        rw [h_eq]
        exact ih.union isClosed_closure
    exact this n
  have hCn_closed : IsClosed C_n := hYnext_closed.union hUnion_closed
  have hBC_disj : Disjoint B_curr C_n := by
    rw [Set.disjoint_left]
    intro x hxB hxC
    rcases hxC with hxY | hxU
    · exact Set.disjoint_left.mp hBY_disj hxB hxY
    · rcases Set.mem_iUnion.mp hxU with ⟨k, hxU⟩
      rcases Set.mem_iUnion.mp hxU with ⟨hk_lt, hxk⟩
      have hx_Yk1 : x ∈ s.Y (k + 1) :=
        hY_anti (k + 1) n (Nat.succ_le_of_lt hk_lt) le_rfl (hBcurr_sub hxB)
      have h_mem : x ∈ closure (s.V k) ∩ s.Y (k + 1) := ⟨hxk, hx_Yk1⟩
      rw [s.hVY_disj k hk_lt] at h_mem
      exact h_mem
  obtain ⟨V_curr, W_curr, hVcurr_open, hWcurr_open, hB_sub_V, hC_sub_W, hVW_disj⟩ :=
    normal_separation hBcurr_closed hCn_closed hBC_disj
  have hclV_C_empty : closure V_curr ∩ C_n = ∅ := by
    have hclV_sub : closure V_curr ⊆ W_currᶜ :=
      closure_minimal (fun x hx hxW => Set.disjoint_left.mp hVW_disj hx hxW)
        hWcurr_open.isClosed_compl
    ext x
    constructor
    · rintro ⟨hx_clV, hx_C⟩
      exact hclV_sub hx_clV (hC_sub_W hx_C)
    · intro hx
      exact False.elim hx
  have hclV_Ynext : closure V_curr ∩ Y_next = ∅ := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      have : x ∈ closure V_curr ∩ C_n := ⟨hx1, Or.inl hx2⟩
      rw [hclV_C_empty] at this
      exact this
    · intro hx
      exact False.elim hx
  have hclVk_clV : ∀ k < n, closure (s.V k) ∩ closure V_curr = ∅ := by
    intro k hk
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      have hxU : x ∈ ⋃ (j : ℕ) (_ : j < n), closure (s.V j) :=
        Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hx1⟩⟩
      have : x ∈ closure V_curr ∩ C_n := ⟨hx2, Or.inr hxU⟩
      rw [hclV_C_empty] at this
      exact this
    · intro hx
      exact False.elim hx
  -- 8. 状態 s' の構築
  let Y' : ℕ → Set X := fun k => if k = n + 1 then Y_next else s.Y k
  let B' : ℕ → Set X := fun k => if k = n then B_curr else s.B k
  let V' : ℕ → Set X := fun k => if k = n then V_curr else s.V k
  have hY'_eq : ∀ k ≤ n, Y' k = s.Y k := fun k hk => if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le hk))
  have hB'_eq : ∀ k < n, B' k = s.B k := fun k hk => if_neg (Nat.ne_of_lt hk)
  have hV'_eq : ∀ k < n, V' k = s.V k := fun k hk => if_neg (Nat.ne_of_lt hk)
  refine ⟨{
    Y := Y'
    B := B'
    V := V'
    hY0 := by rw [hY'_eq 0 (Nat.zero_le n)]; exact s.hY0
    hY_prop := fun k hk => by
      by_cases hkn : k = n + 1
      · subst hkn
        dsimp only [Y']
        rw [if_pos rfl]
        exact ⟨hYnext_closed, hYnext_dowker⟩
      · have hle : k ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hk hkn)
        rw [hY'_eq k hle]
        exact s.hY_prop k hle
    hY_mono := fun k hk => by
      by_cases hkn : k = n
      · subst hkn
        rw [hY'_eq k le_rfl]
        dsimp only [Y']
        rw [if_pos rfl]
        exact hYnext_sub
      · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
        rw [hY'_eq (k + 1) (Nat.succ_le_of_lt hlt), hY'_eq k (Nat.le_of_lt hlt)]
        exact s.hY_mono k hlt
    hB_prop := fun k hk => by
      by_cases hkn : k = n
      · subst hkn
        dsimp only [B']
        rw [if_pos rfl]
        exact ⟨hBcurr_closed, hBcurr_card⟩
      · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
        rw [hB'_eq k hlt]
        exact s.hB_prop k hlt
    hV_prop := fun k hk => by
      by_cases hkn : k = n
      · subst hkn
        rw [hY'_eq k le_rfl]
        dsimp only [V', B']
        rw [if_pos rfl, if_pos rfl]
        exact ⟨hVcurr_open, fun x hx => ⟨hB_sub_V hx, hBcurr_sub hx⟩⟩
      · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
        rw [hV'_eq k hlt, hB'_eq k hlt, hY'_eq k (Nat.le_of_lt hlt)]
        exact s.hV_prop k hlt
    hVY_disj := fun k hk => by
      by_cases hkn : k = n
      · subst hkn
        dsimp only [V', Y']
        rw [if_pos rfl, if_pos rfl]
        exact hclV_Ynext
      · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
        rw [hV'_eq k hlt, hY'_eq (k + 1) (Nat.succ_le_of_lt hlt)]
        exact s.hVY_disj k hlt
    hVV_disj := fun j k hjk hk => by
      by_cases hkn : k = n
      · subst hkn
        rw [hV'_eq j hjk]
        dsimp only [V']
        rw [if_pos rfl]
        exact hclVk_clV j hjk
      · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
        rw [hV'_eq j (Nat.lt_trans hjk hlt), hV'_eq k hlt]
        exact s.hVV_disj j k hjk hlt
  }, hY'_eq, hB'_eq, hV'_eq⟩

theorem L0265 : L0265.Stmt.{u} := by
  intro X _ hDowker hCard hUncount
  -- 基底状態 n = 0: Y 0 = Set.univ
  have hT4_univ : T4Space (Subtype (Set.univ : Set X)) :=
    (L0002.{u} X Set.univ isClosed_univ).2.2 hDowker.1
  have hNotCP_univ : ¬ CountablyParacompactSpace (Subtype (Set.univ : Set X)) := by
    intro hCP
    exact hDowker.2 (L0264.{u} X Set.univ Set.univ hDowker.1.toNormalSpace
      isClosed_univ isClosed_univ (Set.union_self _) hCP hCP)
  let s0 : L0265State X 0 := {
    Y := fun _ => Set.univ
    B := fun _ => ∅
    V := fun _ => ∅
    hY0 := rfl
    hY_prop := fun _ _ => ⟨isClosed_univ, ⟨hT4_univ, hNotCP_univ⟩⟩
    hY_mono := fun _ hk => (Nat.not_lt_zero _ hk).elim
    hB_prop := fun _ hk => (Nat.not_lt_zero _ hk).elim
    hV_prop := fun _ hk => (Nat.not_lt_zero _ hk).elim
    hVY_disj := fun _ hk => (Nat.not_lt_zero _ hk).elim
    hVV_disj := fun _ _ _ hk => (Nat.not_lt_zero _ hk).elim
  }
  -- Nat.rec + Classical.choose による状態列の構成
  let seq : (n : ℕ) → L0265State X n := fun n =>
    Nat.rec s0 (fun k sk => Classical.choose (L0265_step hDowker hCard hUncount sk)) n
  -- 整合性補題
  have hY_coh : ∀ {n m : ℕ}, n ≤ m → (seq m).Y n = (seq n).Y n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      have hspec := Classical.choose_spec (L0265_step hDowker hCard hUncount (seq m))
      calc (seq (m + 1)).Y n = (seq m).Y n := hspec.1 n hnm
        _ = (seq n).Y n := ih
  have hV_coh : ∀ {n m : ℕ}, n < m → (seq m).V n = (seq (n + 1)).V n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      have hspec := Classical.choose_spec (L0265_step hDowker hCard hUncount (seq m))
      calc (seq (m + 1)).V n = (seq m).V n := hspec.2.2 n (Nat.lt_of_succ_le hnm)
        _ = (seq (n + 1)).V n := ih
  -- 最終列の定義
  let B : ℕ → Set X := fun n => (seq (n + 1)).B n
  let Y : ℕ → Set X := fun n => (seq n).Y n
  let V : ℕ → Set X := fun n => (seq (n + 1)).V n
  have hVV_final : ∀ n m : ℕ, n ≠ m → closure (V n) ∩ closure (V m) = ∅ := by
    intro n m hnm
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have h := (seq (m + 1)).hVV_disj n m hlt (Nat.lt_succ_self m)
      rwa [hV_coh (Nat.lt_trans hlt (Nat.lt_succ_self m))] at h
    · rw [Set.inter_comm]
      have h := (seq (n + 1)).hVV_disj m n hgt (Nat.lt_succ_self n)
      rwa [hV_coh (Nat.lt_trans hgt (Nat.lt_succ_self n))] at h
  refine ⟨B, Y, V, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hVV_final⟩
  · exact fun n => ((seq (n + 1)).hB_prop n (Nat.lt_succ_self n)).1
  · exact fun n => ((seq (n + 1)).hB_prop n (Nat.lt_succ_self n)).2
  · intro n m hnm
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    constructor
    · rintro ⟨hxn, hxm⟩
      have h1 : x ∈ closure (V n) :=
        subset_closure (((seq (n + 1)).hV_prop n (Nat.lt_succ_self n)).2 hxn).1
      have h2 : x ∈ closure (V m) :=
        subset_closure (((seq (m + 1)).hV_prop m (Nat.lt_succ_self m)).2 hxm).1
      have : x ∈ closure (V n) ∩ closure (V m) := ⟨h1, h2⟩
      rw [hVV_final n m hnm] at this
      exact this
    · intro hx
      exact False.elim hx
  · exact fun n => (seq n).hY_prop n le_rfl
  · exact (seq 0).hY0
  · intro n
    have h := (seq (n + 1)).hY_mono n (Nat.lt_succ_self n)
    rwa [hY_coh (Nat.le_succ n)] at h
  · exact fun n => ((seq (n + 1)).hV_prop n (Nat.lt_succ_self n)).1
  · intro n
    have h := ((seq (n + 1)).hV_prop n (Nat.lt_succ_self n)).2
    rwa [hY_coh (Nat.le_succ n)] at h
  · exact fun n => (seq (n + 1)).hVY_disj n (Nat.lt_succ_self n)

end dowker_space
