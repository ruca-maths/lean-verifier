import dowker_space.Statements.L0267
import dowker_space.Lemmas.L0001
import dowker_space.Lemmas.L0002

namespace dowker_space
universe u

/-- In a discrete space, every singleton is open. -/
private lemma isOpen_singleton_of_discrete
    {α : Type u} [TopologicalSpace α] (h : DiscreteTopology α) (x : α) :
    IsOpen ({x} : Set α) :=
  (eq_bot_iff.mp h.eq_bot) {x} trivial

/-- A space in which every singleton is open has the discrete topology. -/
private lemma discreteTopology_of_isOpen_singleton
    {α : Type u} [TopologicalSpace α] (h : ∀ x : α, IsOpen ({x} : Set α)) :
    DiscreteTopology α :=
  ⟨eq_bot_iff.mpr fun s _ => by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    exact ⟨{x}, Set.singleton_subset_iff.mpr hx, h x, Set.mem_singleton x⟩⟩

/-- Finite union of closed sets indexed by a Finset is closed. -/
private lemma isClosed_biUnion_finset_aux
    {X : Type u} [TopologicalSpace X] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → Set X} (hf : ∀ i ∈ s, IsClosed (f i)) :
    IsClosed (⋃ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.not_mem_empty, Set.iUnion_of_empty, Set.iUnion_empty, isClosed_empty]
  | @insert a s ha ih =>
    have h_eq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      constructor
      · rintro ⟨i, rfl | his, hxi⟩
        · exact Or.inl hxi
        · exact Or.inr ⟨i, his, hxi⟩
      · rintro (hxa | ⟨i, his, hxi⟩)
        · exact ⟨a, Or.inl rfl, hxa⟩
        · exact ⟨i, Or.inr his, hxi⟩
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Closed subspace minus the image of a relatively open subset is closed in the ambient space. -/
private lemma isClosed_diff_image_isOpen
    {X : Type u} [TopologicalSpace X] {K : Set X} {W : Set ↥K}
    (hK : IsClosed K) (hW : IsOpen W) :
    IsClosed (K \ (Subtype.val '' W)) := by
  rcases isOpen_induced_iff.mp hW with ⟨O, hO_open, hO_eq⟩
  have h_eq : K \ (Subtype.val '' W) = K ∩ Oᶜ := by
    ext x
    constructor
    · rintro ⟨hxK, hxW⟩
      refine ⟨hxK, fun hxO => hxW ?_⟩
      refine ⟨⟨x, hxK⟩, ?_, rfl⟩
      rw [← hO_eq]
      exact hxO
    · rintro ⟨hxK, hxO⟩
      refine ⟨hxK, ?_⟩
      rintro ⟨⟨y, hyK⟩, hyW, rfl⟩
      apply hxO
      have hy : (⟨y, hyK⟩ : ↥K) ∈ Subtype.val ⁻¹' O := by
        rwa [hO_eq]
      exact hy
  rw [h_eq]
  exact hK.inter hO_open.isClosed_compl

/-- Every subset of a closed discrete subset is closed and discrete. -/
private lemma isClosed_and_discrete_of_subset
    {X : Type u} [TopologicalSpace X] {A D : Set X}
    (hAD : A ⊆ D) (hD_closed : IsClosed D) (hD_disc : DiscreteTopology ↥D) :
    IsClosed A ∧ DiscreteTopology ↥A := by
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hxA
    by_cases hxD : x ∈ D
    · have hsing : IsOpen ({⟨x, hxD⟩} : Set ↥D) :=
        isOpen_singleton_of_discrete hD_disc ⟨x, hxD⟩
      rcases isOpen_induced_iff.mp hsing with ⟨O, hO_open, hO_eq⟩
      refine ⟨O, ?_, hO_open, ?_⟩
      · intro y hyO hyA
        have hyD : y ∈ D := hAD hyA
        have hy_mem : (⟨y, hyD⟩ : ↥D) ∈ Subtype.val ⁻¹' O := hyO
        rw [hO_eq] at hy_mem
        simp only [Set.mem_singleton_iff, Subtype.mk.injEq] at hy_mem
        exact hxA (hy_mem ▸ hyA)
      · have hx_mem : (⟨x, hxD⟩ : ↥D) ∈ Subtype.val ⁻¹' O := by
          rw [hO_eq]
          rfl
        exact hx_mem
    · exact ⟨Dᶜ, Set.compl_subset_compl.mpr hAD, hD_closed.isOpen_compl, hxD⟩
  · refine discreteTopology_of_isOpen_singleton ?_
    rintro ⟨x, hxA⟩
    have hxD : x ∈ D := hAD hxA
    have hsing : IsOpen ({⟨x, hxD⟩} : Set ↥D) :=
      isOpen_singleton_of_discrete hD_disc ⟨x, hxD⟩
    rcases isOpen_induced_iff.mp hsing with ⟨O, hO_open, hO_eq⟩
    rw [isOpen_induced_iff]
    refine ⟨O, hO_open, ?_⟩
    ext ⟨y, hyA⟩
    constructor
    · intro hyO
      have hy_mem : (⟨y, hAD hyA⟩ : ↥D) ∈ Subtype.val ⁻¹' O := hyO
      rw [hO_eq] at hy_mem
      simp only [Set.mem_singleton_iff, Subtype.mk.injEq] at hy_mem ⊢
      exact hy_mem
    · intro hy_eq
      simp only [Set.mem_singleton_iff, Subtype.mk.injEq] at hy_eq
      have hy_mem : (⟨y, hAD hyA⟩ : ↥D) ∈ Subtype.val ⁻¹' O := by
        rw [hO_eq]
        simp only [Set.mem_singleton_iff, Subtype.mk.injEq]
        exact hy_eq
      exact hy_mem

/-- Part (1): Countable closed sum theorem for countably paracompact normal spaces. -/
private lemma countablyParacompact_of_countable_closed_cover
    (Z : Type u) [TopologicalSpace Z]
    (hZ_norm : NormalSpace Z)
    (K : ℕ → Set Z)
    (hK_closed : ∀ n : ℕ, IsClosed (K n))
    (hK_cover : (⋃ n : ℕ, K n) = Set.univ)
    (hK_cp : ∀ n : ℕ, CountablyParacompactSpace ↥(K n)) :
    CountablyParacompactSpace Z := by
  haveI : NormalSpace Z := hZ_norm
  refine (L0001.{u} Z).1.mpr ?_
  intro F hF_closed hF_anti hF_inter
  have h_exists_W : ∀ n : ℕ,
      ∃ W : ℕ → Set ↥(K n),
        (∀ m : ℕ, IsOpen (W m)) ∧
        Antitone W ∧
        (∀ m : ℕ, Subtype.val ⁻¹' F m ⊆ W m) ∧
        (⋂ m : ℕ, closure (W m)) = ∅ := by
    intro n
    haveI : NormalSpace ↥(K n) := (L0002.{u} Z (K n) (hK_closed n)).2.1 hZ_norm
    have h_iii := (L0001.{u} ↥(K n)).2.mp ((L0001.{u} ↥(K n)).1.mp (hK_cp n))
    apply h_iii (fun m => Subtype.val ⁻¹' F m)
    · intro m
      exact (hF_closed m).preimage continuous_subtype_val
    · intro m₁ m₂ hm
      exact Set.preimage_mono (hF_anti hm)
    · ext x
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hx
      have : (x : Z) ∈ ⋂ m : ℕ, F m := Set.mem_iInter.mpr hx
      rw [hF_inter] at this
      exact this
  let W : ∀ n : ℕ, ℕ → Set ↥(K n) := fun n => Classical.choose (h_exists_W n)
  have hW_open : ∀ n m : ℕ, IsOpen (W n m) := fun n => (Classical.choose_spec (h_exists_W n)).1
  have hW_anti : ∀ n : ℕ, Antitone (W n) := fun n => (Classical.choose_spec (h_exists_W n)).2.1
  have hW_sub : ∀ n m : ℕ, Subtype.val ⁻¹' F m ⊆ W n m :=
    fun n => (Classical.choose_spec (h_exists_W n)).2.2.1
  have hW_inter : ∀ n : ℕ, (⋂ m : ℕ, closure (W n m)) = ∅ :=
    fun n => (Classical.choose_spec (h_exists_W n)).2.2.2
  let C : ℕ → Set Z := fun m => ⋃ n ∈ Finset.range (m + 1), K n \ (Subtype.val '' W n m)
  have hC_closed : ∀ m : ℕ, IsClosed (C m) := by
    intro m
    exact isClosed_biUnion_finset_aux (Finset.range (m + 1)) fun n _ =>
      isClosed_diff_image_isOpen (hK_closed n) (hW_open n m)
  have hFC_disj : ∀ m : ℕ, Disjoint (F m) (C m) := by
    intro m
    rw [Set.disjoint_left]
    intro z hzF hzC
    rcases Set.mem_iUnion₂.mp hzC with ⟨n, _, hzK, hzW⟩
    exact hzW ⟨⟨z, hzK⟩, hW_sub n m hzF, rfl⟩
  have h_exists_U : ∀ m : ℕ,
      ∃ u : Set Z, IsOpen u ∧ F m ⊆ u ∧ Disjoint u (C m) := by
    intro m
    rcases normal_separation (hF_closed m) (hC_closed m) (hFC_disj m) with
      ⟨u, v, hu, hv, hFu, hCv, huv⟩
    exact ⟨u, hu, hFu, huv.mono_right hCv⟩
  let U : ℕ → Set Z := fun m => Classical.choose (h_exists_U m)
  have hU_open : ∀ m : ℕ, IsOpen (U m) := fun m => (Classical.choose_spec (h_exists_U m)).1
  have hU_sub : ∀ m : ℕ, F m ⊆ U m := fun m => (Classical.choose_spec (h_exists_U m)).2.1
  have hU_disj : ∀ m : ℕ, Disjoint (U m) (C m) := fun m => (Classical.choose_spec (h_exists_U m)).2.2
  refine ⟨U, hU_open, hU_sub, ?_⟩
  ext z
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hzU
  have hz_univ : z ∈ ⋃ n : ℕ, K n := by
    rw [hK_cover]
    exact Set.mem_univ z
  rcases Set.mem_iUnion.mp hz_univ with ⟨n, hzK⟩
  have h_mem_ge : ∀ m : ℕ, n ≤ m → (⟨z, hzK⟩ : ↥(K n)) ∈ W n m := by
    intro m hnm
    by_contra hnot
    have hz_not_img : z ∉ Subtype.val '' W n m := by
      rintro ⟨⟨y, hyK⟩, hyW, rfl⟩
      exact hnot hyW
    have hzC : z ∈ C m :=
      Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnm), hzK, hz_not_img⟩
    exact Set.disjoint_left.mp (hU_disj m) (hzU m) hzC
  have h_mem_all : (⟨z, hzK⟩ : ↥(K n)) ∈ ⋂ m : ℕ, closure (W n m) := by
    refine Set.mem_iInter.mpr fun m => subset_closure ?_
    by_cases hnm : n ≤ m
    · exact h_mem_ge m hnm
    · exact hW_anti n (Nat.le_of_not_ge hnm) (h_mem_ge n le_rfl)
  rw [hW_inter n] at h_mem_all
  exact h_mem_all

/-- Lemma 1: Every member of a Dowker witness sequence fails to be countably paracompact. -/
private lemma not_countablyParacompact_of_dowker_witness
    {X : Type u} [TopologicalSpace X] [NormalSpace X]
    {F : ℕ → Set X}
    (hF_closed : ∀ n : ℕ, IsClosed (F n))
    (hF_anti : Antitone F)
    (hF_inter : (⋂ n : ℕ, F n) = ∅)
    (hF_wit : ∀ U : ℕ → Set X, (∀ n : ℕ, IsOpen (U n)) → (∀ n : ℕ, F n ⊆ U n) → (⋂ n : ℕ, U n) ≠ ∅)
    (m₀ : ℕ) :
    ¬ CountablyParacompactSpace ↥(F m₀) := by
  intro hcp
  haveI : NormalSpace ↥(F m₀) := (L0002.{u} X (F m₀) (hF_closed m₀)).2.1 inferInstance
  let G : ℕ → Set ↥(F m₀) := fun k => Subtype.val ⁻¹' F (m₀ + k)
  have hG_closed : ∀ k : ℕ, IsClosed (G k) :=
    fun k => (hF_closed (m₀ + k)).preimage continuous_subtype_val
  have hG_anti : Antitone G :=
    fun k₁ k₂ hk => Set.preimage_mono (hF_anti (Nat.add_le_add_left hk m₀))
  have hG_inter : (⋂ k : ℕ, G k) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hx
    have h_all : (x : X) ∈ ⋂ n : ℕ, F n := by
      refine Set.mem_iInter.mpr fun n => ?_
      by_cases hle : m₀ ≤ n
      · have h_eq : m₀ + (n - m₀) = n := Nat.add_sub_of_le hle
        rw [← h_eq]
        exact hx (n - m₀)
      · exact hF_anti (Nat.le_of_not_ge hle) x.2
    rw [hF_inter] at h_all
    exact h_all
  rcases (L0001.{u} ↥(F m₀)).1.mp hcp G hG_closed hG_anti hG_inter with
    ⟨O', hO'_open, hO'_sub, hO'_inter⟩
  let B : ℕ → Set X := fun k => F m₀ \ (Subtype.val '' O' k)
  have hB_closed : ∀ k : ℕ, IsClosed (B k) :=
    fun k => isClosed_diff_image_isOpen (hF_closed m₀) (hO'_open k)
  have hFB_disj : ∀ k : ℕ, Disjoint (F (m₀ + k)) (B k) := by
    intro k
    rw [Set.disjoint_left]
    intro x hxF hxB
    exact hxB.2 ⟨⟨x, hF_anti (Nat.le_add_right m₀ k) hxF⟩, hO'_sub k hxF, rfl⟩
  have h_exists_U : ∀ k : ℕ,
      ∃ u : Set X, IsOpen u ∧ F (m₀ + k) ⊆ u ∧ Disjoint (closure u) (B k) := by
    intro k
    rcases normal_separation (hF_closed (m₀ + k)) (hB_closed k) (hFB_disj k) with
      ⟨u, w, hu, hw, hFu, hBw, huw⟩
    refine ⟨u, hu, hFu, ?_⟩
    have hcl : closure u ⊆ wᶜ := closure_minimal huw.subset_compl_right hw.isClosed_compl
    exact Set.disjoint_left.mpr fun x hxcl hxB => hcl hxcl (hBw hxB)
  let U : ℕ → Set X := fun k => Classical.choose (h_exists_U k)
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k => (Classical.choose_spec (h_exists_U k)).1
  have hU_sub : ∀ k : ℕ, F (m₀ + k) ⊆ U k := fun k => (Classical.choose_spec (h_exists_U k)).2.1
  have hU_disj : ∀ k : ℕ, Disjoint (closure (U k)) (B k) :=
    fun k => (Classical.choose_spec (h_exists_U k)).2.2
  let C : Set X := ⋂ k : ℕ, closure (U k)
  have hC_closed : IsClosed C := isClosed_iInter fun k => isClosed_closure
  have hCF_disj : Disjoint C (F m₀) := by
    rw [Set.disjoint_left]
    intro x hxC hxF
    have h_mem : (⟨x, hxF⟩ : ↥(F m₀)) ∈ ⋂ k : ℕ, O' k := by
      refine Set.mem_iInter.mpr fun k => ?_
      by_contra hnot
      have hx_not_img : x ∉ Subtype.val '' O' k := by
        rintro ⟨⟨y, hyF⟩, hyO, rfl⟩
        exact hnot hyO
      exact Set.disjoint_left.mp (hU_disj k) (Set.mem_iInter.mp hxC k) ⟨hxF, hx_not_img⟩
    rw [hO'_inter] at h_mem
    exact h_mem
  let V : ℕ → Set X := fun m => if m < m₀ then Set.univ else U (m - m₀) ∩ Cᶜ
  have hV_open : ∀ m : ℕ, IsOpen (V m) := by
    intro m
    by_cases hlt : m < m₀
    · simp only [V, hlt, ↓reduceIte, isOpen_univ]
    · simp only [V, hlt, ↓reduceIte]
      exact (hU_open (m - m₀)).inter hC_closed.isOpen_compl
  have hV_sub : ∀ m : ℕ, F m ⊆ V m := by
    intro m x hxF
    by_cases hlt : m < m₀
    · simp only [V, hlt, ↓reduceIte, Set.mem_univ]
    · simp only [V, hlt, ↓reduceIte, Set.mem_inter_iff, Set.mem_compl_iff]
      have hle : m₀ ≤ m := Nat.le_of_not_lt hlt
      have h_eq : m₀ + (m - m₀) = m := Nat.add_sub_of_le hle
      refine ⟨hU_sub (m - m₀) (by rwa [h_eq]), ?_⟩
      intro hxC
      exact Set.disjoint_left.mp hCF_disj hxC (hF_anti hle hxF)
  have hV_inter : (⋂ m : ℕ, V m) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hxV
    have hxC : x ∈ C := by
      refine Set.mem_iInter.mpr fun k => subset_closure ?_
      have h := hxV (m₀ + k)
      have h_not_lt : ¬ m₀ + k < m₀ := Nat.not_lt.mpr (Nat.le_add_right m₀ k)
      simp only [V, h_not_lt, ↓reduceIte, Set.mem_inter_iff] at h
      simpa only [Nat.add_sub_cancel_left] using h.1
    have h0 := hxV m₀
    have h_not_lt0 : ¬ m₀ < m₀ := Nat.lt_irrefl m₀
    simp only [V, h_not_lt0, ↓reduceIte, Set.mem_inter_iff, Set.mem_compl_iff] at h0
    exact h0.2 hxC
  exact hF_wit V hV_open hV_sub hV_inter

/-- Lemma 2: A T₄ space failing ω₁-collectionwise Hausdorffness has a closed discrete set of size ℵ₁. -/
private lemma exists_closed_discrete_aleph1
    {Y : Type u} [TopologicalSpace Y] [T4Space Y]
    (h_not_cwH : ¬ (∀ D : Set Y,
      IsClosed D →
      DiscreteTopology ↥D →
      Cardinal.mk ↥D ≤ Cardinal.aleph 1 →
      ∃ U : ↥D → Set Y,
        (∀ x : ↥D, IsOpen (U x) ∧ (x : Y) ∈ U x) ∧
        Pairwise (fun x y => Disjoint (U x) (U y)))) :
    ∃ D : Set Y,
      IsClosed D ∧
      DiscreteTopology ↥D ∧
      Cardinal.mk ↥D = Cardinal.aleph 1 := by
  push_neg at h_not_cwH
  rcases h_not_cwH with ⟨D, hD_closed, hD_disc, hD_le, hD_nosep⟩
  have hD_not_cnt : ¬ D.Countable := by
    intro hD_cnt
    haveI : Countable ↥D := Set.countable_coe_iff.mpr hD_cnt
    obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat ↥D
    let Inv (k : ℕ) (f : ℕ → Set Y) : Prop :=
      ∀ j < k,
        IsOpen (f j) ∧
        (∀ x : ↥D, e x = j → (x : Y) ∈ f j ∧ Disjoint (closure (f j)) (D \ {(x : Y)})) ∧
        ((¬ ∃ x : ↥D, e x = j) → f j = ∅) ∧
        (∀ i < j, Disjoint (f j) (f i))
    have hstep : ∀ (k : ℕ) (f : ℕ → Set Y), Inv k f →
        ∃ u : Set Y, Inv (k + 1) (fun n => if n = k then u else f n) := by
      intro k f hf
      by_cases h_ex : ∃ x : ↥D, e x = k
      · rcases h_ex with ⟨x, hx⟩
        let T : Set Y := (D \ {(x : Y)}) ∪ ⋃ i ∈ Finset.range k, closure (f i)
        have h_diff_closed : IsClosed (D \ {(x : Y)}) := by
          have hsing : IsOpen ({x} : Set ↥D) :=
            isOpen_singleton_of_discrete hD_disc x
          have h_eq : D \ {(x : Y)} = D \ (Subtype.val '' ({x} : Set ↥D)) := by
            simp only [Set.image_singleton]
          rw [h_eq]
          exact isClosed_diff_image_isOpen hD_closed hsing
        have hT_closed : IsClosed T :=
          h_diff_closed.union (isClosed_biUnion_finset_aux (Finset.range k) fun _ _ => isClosed_closure)
        have hxT_disj : Disjoint ({(x : Y)} : Set Y) T := by
          rw [Set.disjoint_left]
          intro y hy hxT
          simp only [Set.mem_singleton_iff] at hy
          subst hy
          rcases hxT with ⟨_, hne⟩ | hcl_u
          · exact hne rfl
          · rcases Set.mem_iUnion₂.mp hcl_u with ⟨i, hi_mem, hx_cl⟩
            have hi : i < k := Finset.mem_range.mp hi_mem
            by_cases h_exi : ∃ z : ↥D, e z = i
            · rcases h_exi with ⟨z, hz⟩
              have hxz_ne : (x : Y) ≠ (z : Y) := by
                intro heq
                have : x = z := Subtype.ext heq
                subst this
                omega
              exact Set.disjoint_left.mp ((hf i hi).2.1 z hz).2 hx_cl ⟨x.2, hxz_ne⟩
            · have hf_empty : f i = ∅ := (hf i hi).2.2.1 h_exi
              rw [hf_empty, closure_empty] at hx_cl
              exact hx_cl
        rcases normal_separation isClosed_singleton hT_closed hxT_disj with
          ⟨u, v, hu, hv, hxu, hTv, huv⟩
        have hcl_u_disj : Disjoint (closure u) T := by
          have hcl : closure u ⊆ vᶜ := closure_minimal huv.subset_compl_right hv.isClosed_compl
          exact Set.disjoint_left.mpr fun y hycl hyT => hcl hycl (hTv hyT)
        refine ⟨u, ?_⟩
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte]
          refine ⟨hu, ?_, ?_, ?_⟩
          · intro x' hx'
            have h_eq : x' = x := he_inj (hx'.trans hx.symm)
            subst h_eq
            exact ⟨hxu rfl, hcl_u_disj.mono_right Set.subset_union_left⟩
          · intro hno
            exact absurd ⟨x, hx⟩ hno
          · intro i hi
            simp only [Nat.ne_of_lt hi, ↓reduceIte]
            exact (hcl_u_disj.mono_left subset_closure).mono_right
              (fun y hy => Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, subset_closure hy⟩))
        · have hlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
          simp only [hjk, ↓reduceIte]
          refine ⟨(hf j hlt).1, (hf j hlt).2.1, (hf j hlt).2.2.1, ?_⟩
          intro i hi
          simp only [Nat.ne_of_lt (lt_trans hi hlt), ↓reduceIte]
          exact (hf j hlt).2.2.2 i hi
      · refine ⟨∅, ?_⟩
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte]
          refine ⟨isOpen_empty, ?_, fun _ => trivial, ?_⟩
          · intro x hx
            exact absurd ⟨x, hx⟩ h_ex
          · intro i _
            exact Set.empty_disjoint _
        · have hlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
          simp only [hjk, ↓reduceIte]
          refine ⟨(hf j hlt).1, (hf j hlt).2.1, (hf j hlt).2.2.1, ?_⟩
          intro i hi
          simp only [Nat.ne_of_lt (lt_trans hi hlt), ↓reduceIte]
          exact (hf j hlt).2.2.2 i hi
    let build : (k : ℕ) → { f : ℕ → Set Y // Inv k f } :=
      Nat.rec
        ⟨fun _ => ∅, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
        (fun k prev =>
          ⟨fun n => if n = k then Classical.choose (hstep k prev.1 prev.2) else prev.1 n,
            Classical.choose_spec (hstep k prev.1 prev.2)⟩)
    have h_agree : ∀ {k₁ k₂ j : ℕ}, k₁ ≤ k₂ → j < k₁ → (build k₂).1 j = (build k₁).1 j := by
      intro k₁ k₂ j hle hj
      induction k₂, hle using Nat.le_induction with
      | base => rfl
      | succ m h ih =>
        have hne : j ≠ m := Nat.ne_of_lt (lt_of_lt_of_le hj h)
        change (if j = m then _ else (build m).1 j) = (build k₁).1 j
        simp only [hne, ↓reduceIte, ih]
    let U : ℕ → Set Y := fun n => (build (n + 1)).1 n
    have hU_open : ∀ n : ℕ, IsOpen (U n) :=
      fun n => ((build (n + 1)).2 n (Nat.lt_succ_self n)).1
    have hU_mem : ∀ x : ↥D, (x : Y) ∈ U (e x) :=
      fun x => (((build (e x + 1)).2 (e x) (Nat.lt_succ_self (e x))).2.1 x rfl).1
    have hU_disj : ∀ {n m : ℕ}, m < n → Disjoint (U n) (U m) := by
      intro n m hmn
      have hd : Disjoint (U n) ((build (n + 1)).1 m) :=
        ((build (n + 1)).2 n (Nat.lt_succ_self n)).2.2.2 m hmn
      have heq : (build (n + 1)).1 m = U m :=
        h_agree (Nat.succ_le_succ (Nat.le_of_lt hmn)) (Nat.lt_succ_self m)
      rwa [heq] at hd
    refine hD_nosep (fun x => U (e x)) (fun x => ⟨hU_open (e x), hU_mem x⟩) ?_
    intro x y hxy
    have he_ne : e x ≠ e y := fun h => hxy (he_inj h)
    rcases lt_or_gt_of_ne he_ne with hlt | hgt
    · exact (hU_disj hlt).symm
    · exact hU_disj hgt
  refine ⟨D, hD_closed, hD_disc, le_antisymm hD_le ?_⟩
  have h_not_le0 : ¬ Cardinal.mk ↥D ≤ Cardinal.aleph 0 := by
    intro h
    rw [Cardinal.aleph_zero] at h
    exact hD_not_cnt (Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp h))
  have h_lt : Cardinal.aleph 0 < Cardinal.mk ↥D := lt_of_not_ge h_not_le0
  have h1 : (1 : Ordinal.{u}) = Order.succ 0 := (Ordinal.succ_zero).symm
  rw [h1, Cardinal.aleph_succ]
  exact Order.succ_le_of_lt h_lt

/-- Lemma 3: Given a decreasing closed exhaustion Y and closed discrete D' n ⊆ Y n \ Y (n+1),
    ⋃ n D' n is closed discrete and the D' n have open neighborhoods with pairwise disjoint closures. -/
private lemma disjoint_separation_of_strata
    {X : Type u} [TopologicalSpace X] [NormalSpace X]
    {Y D' : ℕ → Set X}
    (hY_closed : ∀ n : ℕ, IsClosed (Y n))
    (hY_anti : Antitone Y)
    (hY_inter : (⋂ n : ℕ, Y n) = ∅)
    (hD'_sub : ∀ n : ℕ, D' n ⊆ Y n \ Y (n + 1))
    (hD'_closed : ∀ n : ℕ, IsClosed (D' n))
    (hD'_disc : ∀ n : ℕ, DiscreteTopology ↥(D' n)) :
    (IsClosed (⋃ n : ℕ, D' n) ∧ DiscreteTopology ↥(⋃ n : ℕ, D' n)) ∧
    ∃ V : ℕ → Set X,
      (∀ n : ℕ, IsOpen (V n) ∧ D' n ⊆ V n ∩ Y n ∧ closure (V n) ∩ Y (n + 1) = ∅) ∧
      (∀ n m : ℕ, n ≠ m → closure (V n) ∩ closure (V m) = ∅) := by
  have h_inter_fin : ∀ r : ℕ,
      (⋃ n : ℕ, D' n) ∩ (Y r)ᶜ = (⋃ n ∈ Finset.range r, D' n) ∩ (Y r)ᶜ := by
    intro r
    ext x
    constructor
    · rintro ⟨hxU, hxYr⟩
      rcases Set.mem_iUnion.mp hxU with ⟨n, hxn⟩
      have hnr : n < r := by
        by_contra hge
        have hle : r ≤ n := Nat.le_of_not_lt hge
        exact hxYr (hY_anti hle (hD'_sub n hxn).1)
      exact ⟨Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hnr, hxn⟩, hxYr⟩
    · rintro ⟨hxU, hxYr⟩
      rcases Set.mem_iUnion₂.mp hxU with ⟨n, _, hxn⟩
      exact ⟨Set.mem_iUnion.mpr ⟨n, hxn⟩, hxYr⟩
  have h_D'_disj : ∀ {n m : ℕ}, n ≠ m → Disjoint (D' n) (D' m) := by
    intro n m hnm
    rw [Set.disjoint_left]
    intro x hxn hxm
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · exact (hD'_sub n hxn).2 (hY_anti (Nat.succ_le_of_lt hlt) (hD'_sub m hxm).1)
    · exact (hD'_sub m hxm).2 (hY_anti (Nat.succ_le_of_lt hgt) (hD'_sub n hxn).1)
  constructor
  · constructor
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      have hx_not_all : ¬ ∀ r : ℕ, x ∈ Y r := by
        intro hall
        have : x ∈ ⋂ r : ℕ, Y r := Set.mem_iInter.mpr hall
        rw [hY_inter] at this
        exact this
      push_neg at hx_not_all
      rcases hx_not_all with ⟨r, hxYr⟩
      let W : Set X := (Y r)ᶜ ∩ (⋃ n ∈ Finset.range r, D' n)ᶜ
      have hW_open : IsOpen W :=
        (hY_closed r).isOpen_compl.inter
          (isClosed_biUnion_finset_aux (Finset.range r) fun n _ => hD'_closed n).isOpen_compl
      refine ⟨W, ?_, hW_open, hxYr, ?_⟩
      · intro y hyW hyU
        have hmem : y ∈ (⋃ n : ℕ, D' n) ∩ (Y r)ᶜ := ⟨hyU, hyW.1⟩
        rw [h_inter_fin r] at hmem
        exact hyW.2 hmem.1
      · intro hfin
        rcases Set.mem_iUnion₂.mp hfin with ⟨n, _, hxn⟩
        exact hx (Set.mem_iUnion.mpr ⟨n, hxn⟩)
    · refine discreteTopology_of_isOpen_singleton ?_
      rintro ⟨x, hxU⟩
      rcases Set.mem_iUnion.mp hxU with ⟨n₀, hxn₀⟩
      have hx_not_Y : x ∉ Y (n₀ + 1) := (hD'_sub n₀ hxn₀).2
      have hsing : IsOpen ({⟨x, hxn₀⟩} : Set ↥(D' n₀)) :=
        isOpen_singleton_of_discrete (hD'_disc n₀) ⟨x, hxn₀⟩
      rcases isOpen_induced_iff.mp hsing with ⟨O, hO_open, hO_eq⟩
      let W : Set X := O ∩ (Y (n₀ + 1))ᶜ ∩ (⋃ n ∈ (Finset.range (n₀ + 1)).erase n₀, D' n)ᶜ
      have hW_open : IsOpen W :=
        (hO_open.inter (hY_closed (n₀ + 1)).isOpen_compl).inter
          (isClosed_biUnion_finset_aux ((Finset.range (n₀ + 1)).erase n₀) fun n _ => hD'_closed n).isOpen_compl
      rw [isOpen_induced_iff]
      refine ⟨W, hW_open, ?_⟩
      ext ⟨y, hyU⟩
      constructor
      · intro hyW
        have hmem : y ∈ (⋃ n : ℕ, D' n) ∩ (Y (n₀ + 1))ᶜ := ⟨hyU, hyW.1.2⟩
        rw [h_inter_fin (n₀ + 1)] at hmem
        rcases Set.mem_iUnion₂.mp hmem.1 with ⟨n, hn_range, hyn⟩
        have hn_eq : n = n₀ := by
          by_contra hne
          exact hyW.2 (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_erase.mpr ⟨hne, hn_range⟩, hyn⟩)
        have hyn₀ : y ∈ D' n₀ := hn_eq ▸ hyn
        have hy_mem : (⟨y, hyn₀⟩ : ↥(D' n₀)) ∈ Subtype.val ⁻¹' O := hyW.1.1
        rw [hO_eq] at hy_mem
        simp only [Set.mem_singleton_iff, Subtype.mk.injEq] at hy_mem ⊢
        exact hy_mem
      · intro hy_eq
        simp only [Set.mem_singleton_iff, Subtype.mk.injEq] at hy_eq
        have hxW : x ∈ W := by
          refine ⟨⟨?_, hx_not_Y⟩, ?_⟩
          · have hx_mem : (⟨x, hxn₀⟩ : ↥(D' n₀)) ∈ Subtype.val ⁻¹' O := by
              rw [hO_eq]
              rfl
            exact hx_mem
          · intro hfin
            rcases Set.mem_iUnion₂.mp hfin with ⟨n, hn_er, hxn⟩
            have hne : n ≠ n₀ := (Finset.mem_erase.mp hn_er).1
            exact Set.disjoint_left.mp (h_D'_disj hne) hxn hxn₀
        exact hy_eq.symm ▸ hxW
  · let Inv (k : ℕ) (f : ℕ → Set X) : Prop :=
      ∀ j < k,
        IsOpen (f j) ∧
        D' j ⊆ f j ∧
        closure (f j) ∩ Y (j + 1) = ∅ ∧
        (∀ i < j, closure (f j) ∩ closure (f i) = ∅)
    have hstep : ∀ (k : ℕ) (f : ℕ → Set X), Inv k f →
        ∃ u : Set X, Inv (k + 1) (fun n => if n = k then u else f n) := by
      intro k f hf
      let E : Set X := Y (k + 1) ∪ ⋃ i ∈ Finset.range k, closure (f i)
      have hE_closed : IsClosed E :=
        (hY_closed (k + 1)).union (isClosed_biUnion_finset_aux (Finset.range k) fun _ _ => isClosed_closure)
      have hDE_disj : Disjoint (D' k) E := by
        rw [Set.disjoint_left]
        intro x hxD hxE
        rcases hxE with hxY | hxcl_u
        · exact (hD'_sub k hxD).2 hxY
        · rcases Set.mem_iUnion₂.mp hxcl_u with ⟨i, hi_mem, hxcl⟩
          have hi : i < k := Finset.mem_range.mp hi_mem
          have hxY : x ∈ Y (i + 1) := hY_anti (Nat.succ_le_of_lt hi) (hD'_sub k hxD).1
          have hmem : x ∈ closure (f i) ∩ Y (i + 1) := ⟨hxcl, hxY⟩
          rw [(hf i hi).2.2.1] at hmem
          exact hmem
      rcases normal_separation (hD'_closed k) hE_closed hDE_disj with
        ⟨u, w, hu, hw, hDu, hEw, huw⟩
      have hcl_u_disj : closure u ∩ E = ∅ := by
        have hcl : closure u ⊆ wᶜ := closure_minimal huw.subset_compl_right hw.isClosed_compl
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxcl hxE
        exact hcl hxcl (hEw hxE)
      refine ⟨u, ?_⟩
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        refine ⟨hu, hDu, ?_, ?_⟩
        · ext x
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hxcl hxY
          have hmem : x ∈ closure u ∩ E := ⟨hxcl, Or.inl hxY⟩
          rw [hcl_u_disj] at hmem
          exact hmem
        · intro i hi
          simp only [Nat.ne_of_lt hi, ↓reduceIte]
          ext x
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hxcl hxcli
          have hmem : x ∈ closure u ∩ E :=
            ⟨hxcl, Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hxcli⟩)⟩
          rw [hcl_u_disj] at hmem
          exact hmem
      · have hlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
        simp only [hjk, ↓reduceIte]
        refine ⟨(hf j hlt).1, (hf j hlt).2.1, (hf j hlt).2.2.1, ?_⟩
        intro i hi
        simp only [Nat.ne_of_lt (lt_trans hi hlt), ↓reduceIte]
        exact (hf j hlt).2.2.2 i hi
    let build : (k : ℕ) → { f : ℕ → Set X // Inv k f } :=
      Nat.rec
        ⟨fun _ => ∅, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
        (fun k prev =>
          ⟨fun n => if n = k then Classical.choose (hstep k prev.1 prev.2) else prev.1 n,
            Classical.choose_spec (hstep k prev.1 prev.2)⟩)
    have h_agree : ∀ {k₁ k₂ j : ℕ}, k₁ ≤ k₂ → j < k₁ → (build k₂).1 j = (build k₁).1 j := by
      intro k₁ k₂ j hle hj
      induction k₂, hle using Nat.le_induction with
      | base => rfl
      | succ m h ih =>
        have hne : j ≠ m := Nat.ne_of_lt (lt_of_lt_of_le hj h)
        change (if j = m then _ else (build m).1 j) = (build k₁).1 j
        simp only [hne, ↓reduceIte, ih]
    let V : ℕ → Set X := fun n => (build (n + 1)).1 n
    refine ⟨V, ?_, ?_⟩
    · intro n
      have hn := (build (n + 1)).2 n (Nat.lt_succ_self n)
      exact ⟨hn.1, fun x hx => ⟨hn.2.1 hx, (hD'_sub n hx).1⟩, hn.2.2.1⟩
    · intro n m hnm
      rcases lt_or_gt_of_ne hnm with hlt | hgt
      · have hm := ((build (m + 1)).2 m (Nat.lt_succ_self m)).2.2.2 n hlt
        have heq : (build (m + 1)).1 n = V n :=
          h_agree (Nat.succ_le_succ (Nat.le_of_lt hlt)) (Nat.lt_succ_self n)
        rw [heq] at hm
        rwa [Set.inter_comm]
      · have hn := ((build (n + 1)).2 n (Nat.lt_succ_self n)).2.2.2 m hgt
        have heq : (build (n + 1)).1 m = V m :=
          h_agree (Nat.succ_le_succ (Nat.le_of_lt hgt)) (Nat.lt_succ_self m)
        rwa [heq] at hn

theorem L0267 : L0267.Stmt.{u} := by
  constructor
  · exact countablyParacompact_of_countable_closed_cover
  · intro X _ hX_card hX_dowker h_no_cwH
    rcases hX_dowker with ⟨hX_t4, hX_ncp⟩
    haveI : T4Space X := hX_t4
    have h_not_ii : ¬ ∀ F : ℕ → Set X,
        (∀ n : ℕ, IsClosed (F n)) →
        Antitone F →
        (⋂ n : ℕ, F n) = ∅ →
        ∃ U : ℕ → Set X, (∀ n : ℕ, IsOpen (U n)) ∧ (∀ n : ℕ, F n ⊆ U n) ∧ (⋂ n : ℕ, U n) = ∅ :=
      fun h => hX_ncp ((L0001.{u} X).1.mpr h)
    push_neg at h_not_ii
    rcases h_not_ii with ⟨F', hF'_closed, hF'_anti, hF'_inter, hF'_wit⟩
    let F : ℕ → Set X := fun n => match n with | 0 => Set.univ | m + 1 => F' (m + 1)
    have hF0 : F 0 = Set.univ := rfl
    have hF_closed : ∀ n : ℕ, IsClosed (F n) := by
      intro n
      cases n with
      | zero => exact isClosed_univ
      | succ m => exact hF'_closed (m + 1)
    have hF_anti : Antitone F := by
      intro a b hab
      cases a with
      | zero => exact Set.subset_univ _
      | succ a' =>
        cases b with
        | zero => exact absurd hab (Nat.not_succ_le_zero a')
        | succ b' => exact hF'_anti hab
    have hF_inter : (⋂ n : ℕ, F n) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hx
      have h_all : x ∈ ⋂ n : ℕ, F' n := by
        refine Set.mem_iInter.mpr fun n => ?_
        cases n with
        | zero => exact hF'_anti (Nat.zero_le 1) (hx 1)
        | succ m => exact hx (m + 1)
      rw [hF'_inter] at h_all
      exact h_all
    have hF_wit : ∀ U : ℕ → Set X,
        (∀ n : ℕ, IsOpen (U n)) → (∀ n : ℕ, F n ⊆ U n) → (⋂ n : ℕ, U n) ≠ ∅ := by
      intro U hU_open hU_sub
      exact Set.nonempty_iff_ne_empty.mp (hF'_wit U hU_open fun n => by
        cases n with
        | zero => exact Set.Subset.trans (Set.subset_univ _) (hU_sub 0)
        | succ m => exact hU_sub (m + 1))
    have hF_dowker : ∀ m : ℕ, IsDowkerSpace ↥(F m) := fun m =>
      ⟨(L0002.{u} X (F m) (hF_closed m)).2.2 hX_t4,
        not_countablyParacompact_of_dowker_witness hF_closed hF_anti hF_inter hF_wit m⟩
    have h_exists_D : ∀ m : ℕ,
        ∃ Dm : Set X,
          Dm ⊆ F m ∧
          IsClosed Dm ∧
          DiscreteTopology ↥Dm ∧
          Cardinal.mk ↥Dm = Cardinal.aleph 1 := by
      intro m
      haveI : T4Space ↥(F m) := (hF_dowker m).1
      rcases exists_closed_discrete_aleph1 (h_no_cwH (F m) (hF_closed m) (hF_dowker m)) with
        ⟨Dm, hDm_closed, hDm_disc, hDm_card⟩
      refine ⟨Subtype.val '' Dm, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨y, _, rfl⟩
        exact y.2
      · rcases isClosed_induced_iff.mp hDm_closed with ⟨S, hS_closed, hS_eq⟩
        have h_eq : Subtype.val '' Dm = F m ∩ S := by
          ext x
          constructor
          · rintro ⟨⟨y, hyF⟩, hyD, rfl⟩
            have hyS : (⟨y, hyF⟩ : ↥(F m)) ∈ Subtype.val ⁻¹' S := by rwa [hS_eq]
            exact ⟨hyF, hyS⟩
          · rintro ⟨hxF, hxS⟩
            exact ⟨⟨x, hxF⟩, by rwa [← hS_eq], rfl⟩
        rw [h_eq]
        exact (hF_closed m).inter hS_closed
      · refine discreteTopology_of_isOpen_singleton ?_
        rintro ⟨x, ⟨⟨y, hyF⟩, hyD, rfl⟩⟩
        have hsing : IsOpen ({⟨⟨y, hyF⟩, hyD⟩} : Set ↥Dm) :=
          isOpen_singleton_of_discrete hDm_disc ⟨⟨y, hyF⟩, hyD⟩
        rcases isOpen_induced_iff.mp hsing with ⟨O1, hO1_open, hO1_eq⟩
        rcases isOpen_induced_iff.mp hO1_open with ⟨O, hO_open, hO_eq⟩
        rw [isOpen_induced_iff]
        refine ⟨O, hO_open, ?_⟩
        ext ⟨z, hz⟩
        constructor
        · intro hzO
          rcases hz with ⟨⟨w, hwF⟩, hwD, rfl⟩
          have h1 : (⟨w, hwF⟩ : ↥(F m)) ∈ Subtype.val ⁻¹' O := hzO
          rw [hO_eq] at h1
          have h2 : (⟨⟨w, hwF⟩, hwD⟩ : ↥Dm) ∈ Subtype.val ⁻¹' O1 := h1
          rw [hO1_eq] at h2
          simp only [Set.mem_singleton_iff, Subtype.mk.injEq] at h2 ⊢
          exact h2
        · intro hz_eq
          simp only [Set.mem_singleton_iff, Subtype.mk.injEq] at hz_eq
          have h1 : (⟨⟨y, hyF⟩, hyD⟩ : ↥Dm) ∈ Subtype.val ⁻¹' O1 := by
            rw [hO1_eq]
            rfl
          have h2 : (⟨y, hyF⟩ : ↥(F m)) ∈ Subtype.val ⁻¹' O := by
            rw [hO_eq]
            exact h1
          have hyO : y ∈ O := h2
          exact hz_eq.symm ▸ hyO
      · have h_eqv : ↥Dm ≃ ↥(Subtype.val '' Dm) :=
          Equiv.Set.image Subtype.val Dm Subtype.val_injective
        rw [← Cardinal.mk_congr h_eqv, hDm_card]
    let D : ℕ → Set X := fun m => Classical.choose (h_exists_D m)
    have hD_sub : ∀ m : ℕ, D m ⊆ F m := fun m => (Classical.choose_spec (h_exists_D m)).1
    have hD_closed : ∀ m : ℕ, IsClosed (D m) := fun m => (Classical.choose_spec (h_exists_D m)).2.1
    have hD_disc : ∀ m : ℕ, DiscreteTopology ↥(D m) :=
      fun m => (Classical.choose_spec (h_exists_D m)).2.2.1
    have hD_card : ∀ m : ℕ, Cardinal.mk ↥(D m) = Cardinal.aleph 1 :=
      fun m => (Classical.choose_spec (h_exists_D m)).2.2.2
    have h_exists_k : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ ¬ (D m ∩ (F k \ F (k + 1))).Countable := by
      intro m
      by_contra hall
      push_neg at hall
      have h_cover : D m = ⋃ k : ℕ, if m ≤ k then D m ∩ (F k \ F (k + 1)) else ∅ := by
        ext x
        constructor
        · intro hxD
          classical
          have hx_not_all : ¬ ∀ r : ℕ, x ∈ F r := by
            intro h
            have : x ∈ ⋂ r : ℕ, F r := Set.mem_iInter.mpr h
            rw [hF_inter] at this
            exact this
          push_neg at hx_not_all
          let r := Nat.find hx_not_all
          have hr_spec : x ∉ F r := Nat.find_spec hx_not_all
          have hr_min : ∀ j < r, x ∈ F j := fun j hj => not_not.mp (Nat.find_min hx_not_all hj)
          have hmr : m < r := by
            by_contra hge
            exact hr_spec (hF_anti (Nat.le_of_not_lt hge) (hD_sub m hxD))
          let k := r - 1
          have hmk : m ≤ k := Nat.le_sub_one_of_lt hmr
          have hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le m) hmr
          have hk_succ : k + 1 = r := Nat.sub_add_cancel (Nat.succ_le_of_lt hr_pos)
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          simp only [hmk, ↓reduceIte, Set.mem_inter_iff, Set.mem_diff, hk_succ]
          exact ⟨hxD, hr_min k (Nat.sub_lt hr_pos Nat.one_pos), hr_spec⟩
        · intro hx
          rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
          by_cases hmk : m ≤ k
          · simp only [hmk, ↓reduceIte, Set.mem_inter_iff] at hxk
            exact hxk.1
          · simp only [hmk, ↓reduceIte, Set.mem_empty_iff_false] at hxk
      have hDm_cnt : (D m).Countable := by
        rw [h_cover]
        refine Set.countable_iUnion fun k => ?_
        by_cases hmk : m ≤ k
        · simp only [hmk, ↓reduceIte]
          exact hall k hmk
        · simp only [hmk, ↓reduceIte]
          exact Set.countable_empty
      haveI : Countable ↥(D m) := Set.countable_coe_iff.mpr hDm_cnt
      have h_le0 : Cardinal.mk ↥(D m) ≤ Cardinal.aleph 0 := by
        rw [Cardinal.aleph_zero]
        exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
      rw [hD_card m] at h_le0
      have h_lt : Cardinal.aleph 0 < Cardinal.aleph 1 := by
        have h1 : (1 : Ordinal.{u}) = Order.succ 0 := (Ordinal.succ_zero).symm
        rw [h1, Cardinal.aleph_succ]
        exact Order.lt_succ (Cardinal.aleph 0)
      exact not_lt_of_ge h_le0 h_lt
    let pickK : ℕ → ℕ := fun m => Classical.choose (h_exists_k m)
    have hpickK : ∀ m : ℕ, m ≤ pickK m ∧ ¬ (D m ∩ (F (pickK m) \ F (pickK m + 1))).Countable :=
      fun m => Classical.choose_spec (h_exists_k m)
    let nSeq : ℕ → ℕ := Nat.rec 0 (fun _ nj => pickK nj + 1)
    let Y : ℕ → Set X := fun j => F (nSeq j)
    let D' : ℕ → Set X := fun j => D (nSeq j) ∩ (F (pickK (nSeq j)) \ F (pickK (nSeq j) + 1))
    have hY0 : Y 0 = Set.univ := hF0
    have hY_closed : ∀ j : ℕ, IsClosed (Y j) := fun j => hF_closed (nSeq j)
    have hY_dowker : ∀ j : ℕ, IsDowkerSpace ↥(Y j) := fun j => hF_dowker (nSeq j)
    have hY_step : ∀ j : ℕ, Y (j + 1) ⊆ Y j := fun j =>
      hF_anti (Nat.le_succ_of_le (hpickK (nSeq j)).1)
    have hY_anti : Antitone Y := antitone_nat_of_succ_le hY_step
    have h_ge_id : ∀ j : ℕ, j ≤ nSeq j := by
      intro j
      induction j with
      | zero => exact Nat.zero_le 0
      | succ j ih =>
        exact Nat.succ_le_succ (le_trans ih (hpickK (nSeq j)).1)
    have hY_inter : (⋂ j : ℕ, Y j) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hx
      have h_all : x ∈ ⋂ j : ℕ, F j :=
        Set.mem_iInter.mpr fun j => hF_anti (h_ge_id j) (hx j)
      rw [hF_inter] at h_all
      exact h_all
    have hD'_sub : ∀ j : ℕ, D' j ⊆ Y j \ Y (j + 1) := by
      intro j x hx
      refine ⟨hF_anti (hpickK (nSeq j)).1 hx.2.1, hx.2.2⟩
    have hD'_cd : ∀ j : ℕ, IsClosed (D' j) ∧ DiscreteTopology ↥(D' j) := fun j =>
      isClosed_and_discrete_of_subset Set.inter_subset_left (hD_closed (nSeq j)) (hD_disc (nSeq j))
    have hD'_card : ∀ j : ℕ, Cardinal.mk ↥(D' j) = Cardinal.aleph 1 := by
      intro j
      apply le_antisymm
      · rw [← hX_card]
        exact Cardinal.mk_subtype_le _
      · have h_not_le0 : ¬ Cardinal.mk ↥(D' j) ≤ Cardinal.aleph 0 := by
          intro h
          rw [Cardinal.aleph_zero] at h
          exact (hpickK (nSeq j)).2 (Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp h))
        have h_lt : Cardinal.aleph 0 < Cardinal.mk ↥(D' j) := lt_of_not_ge h_not_le0
        have h1 : (1 : Ordinal.{u}) = Order.succ 0 := (Ordinal.succ_zero).symm
        rw [h1, Cardinal.aleph_succ]
        exact Order.succ_le_of_lt h_lt
    rcases disjoint_separation_of_strata hY_closed hY_anti hY_inter hD'_sub
        (fun j => (hD'_cd j).1) (fun j => (hD'_cd j).2) with
      ⟨hU_cd, V, hV_props, hV_disj⟩
    refine ⟨Y, D', V, hY0, ?_, hY_inter, ?_, hU_cd, hV_props, hV_disj⟩
    · intro j
      exact ⟨hY_closed j, hY_dowker j, hY_step j⟩
    · intro j
      exact ⟨hD'_sub j, (hD'_cd j).1, (hD'_cd j).2, hD'_card j⟩

end dowker_space
