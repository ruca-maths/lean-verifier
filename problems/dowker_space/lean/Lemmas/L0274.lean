import Mathlib.Topology.Homeomorph
import dowker_space.Statements.L0274

set_option autoImplicit false

namespace dowker_space

universe u

private lemma nfDeriv_zero (W : Type u) [TopologicalSpace W] :
    L0268.nfDeriv W (0 : Ordinal.{u}) = Set.univ := by
  simp only [L0268.nfDeriv, Ordinal.limitRecOn_zero]

private lemma nfDeriv_succ (W : Type u) [TopologicalSpace W] (α : Ordinal.{u}) :
    L0268.nfDeriv W (Order.succ α) =
      (Subtype.val : ↥(L0268.nfDeriv W α) → W) ''
        closure { y : ↥(L0268.nfDeriv W α) |
          ¬ L0268.IsFirstCountableAt ↥(L0268.nfDeriv W α) y } := by
  simp only [L0268.nfDeriv, Ordinal.limitRecOn_succ]

private lemma nfDeriv_limit (W : Type u) [TopologicalSpace W]
    (α : Ordinal.{u}) (hα : Ordinal.IsLimit α) :
    L0268.nfDeriv W α =
      ⋂ (β : Ordinal.{u}) (_ : β < α), L0268.nfDeriv W β := by
  unfold L0268.nfDeriv
  exact Ordinal.limitRecOn_limit α _ _ _ hα

private lemma isClosed_subtype_image_of_isClosed {W : Type u} [TopologicalSpace W]
    {s : Set W} (hs : IsClosed s) {F : Set ↥s} (hF : IsClosed F) :
    IsClosed ((Subtype.val : ↥s → W) '' F) := by
  rw [← isOpen_compl_iff]
  rcases isOpen_induced_iff.mp hF.isOpen_compl with ⟨U, hU_open, hU_eq⟩
  have hcompl : ((Subtype.val : ↥s → W) '' F)ᶜ = sᶜ ∪ U := by
    ext x
    constructor
    · intro hx
      by_cases hxs : x ∈ s
      · right
        have hxF : (⟨x, hxs⟩ : ↥s) ∈ Fᶜ := by
          intro hmem
          exact hx ⟨⟨x, hxs⟩, hmem, rfl⟩
        rw [← hU_eq] at hxF
        exact hxF
      · left; exact hxs
    · intro hx ⟨y, hyF, hyx⟩
      cases hx with
      | inl hxs => exact hxs (hyx ▸ y.2)
      | inr hxU =>
        have hyU : y ∈ (Subtype.val : ↥s → W) ⁻¹' U := by
          change y.1 ∈ U
          rwa [hyx]
        rw [hU_eq] at hyU
        exact hyU hyF
  rw [hcompl]
  exact hs.isOpen_compl.union hU_open

-- Lemma 1 (S1-S4): nfDeriv is closed and antitone in α.
private lemma nfDeriv_isClosed_and_antitone (W : Type u) [TopologicalSpace W] :
    ∀ α : Ordinal.{u},
      IsClosed (L0268.nfDeriv W α) ∧
      ∀ β : Ordinal.{u}, β ≤ α → L0268.nfDeriv W α ⊆ L0268.nfDeriv W β := by
  intro α
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · refine ⟨?_, ?_⟩
    · rw [nfDeriv_zero]; exact isClosed_univ
    · intro β hβ
      have h0 : β = 0 := le_antisymm hβ bot_le
      subst h0
      exact Set.Subset.rfl
  · intro γ ih
    have hsub : L0268.nfDeriv W (Order.succ γ) ⊆ L0268.nfDeriv W γ := by
      rw [nfDeriv_succ]
      intro x ⟨y, _, hy⟩
      exact hy ▸ y.2
    refine ⟨?_, ?_⟩
    · rw [nfDeriv_succ]
      exact isClosed_subtype_image_of_isClosed ih.1 isClosed_closure
    · intro β hβ
      rcases lt_or_eq_of_le hβ with hlt | heq
      · exact hsub.trans (ih.2 β (Order.le_of_lt_succ hlt))
      · subst heq; exact Set.Subset.rfl
  · intro γ hγ ih
    refine ⟨?_, ?_⟩
    · rw [nfDeriv_limit W γ hγ]
      exact isClosed_iInter (fun β => isClosed_iInter (fun hβ => (ih β hβ).1))
    · intro β hβ
      rcases lt_or_eq_of_le hβ with hlt | heq
      · rw [nfDeriv_limit W γ hγ]
        intro x hx
        exact Set.mem_iInter.mp (Set.mem_iInter.mp hx β) hlt
      · subst heq; exact Set.Subset.rfl

-- Lemma 2 (S5-S7): first countability agrees on an open subset contained in a subspace.
private lemma isFirstCountableAt_iff_of_open_subset {W : Type u} [TopologicalSpace W]
    {Y O : Set W} (hO_open : IsOpen O) (hOY : O ⊆ Y) {x : ↥Y} (hxO : x.1 ∈ O) :
    L0268.IsFirstCountableAt ↥Y x ↔ L0268.IsFirstCountableAt W x.1 := by
  constructor
  · rintro ⟨B, hB_open, hB_base⟩
    choose U hU_open hU_eq using fun n : ℕ => isOpen_induced_iff.mp (hB_open n).1
    refine ⟨fun n => U n ∩ O, ?_, ?_⟩
    · intro n
      refine ⟨(hU_open n).inter hO_open, ?_, hxO⟩
      have hxB : x ∈ (Subtype.val : ↥Y → W) ⁻¹' U n := by
        rw [hU_eq n]; exact (hB_open n).2
      exact hxB
    · intro V hV_open hxV
      rcases hB_base ((Subtype.val : ↥Y → W) ⁻¹' V)
        (hV_open.preimage continuous_subtype_val) hxV with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      intro z ⟨hzU, hzO⟩
      have hyB : (⟨z, hOY hzO⟩ : ↥Y) ∈ B n := by
        rw [← hU_eq n]; exact hzU
      exact hn hyB
  · rintro ⟨B, hB_open, hB_base⟩
    refine ⟨fun n => (Subtype.val : ↥Y → W) ⁻¹' B n, ?_, ?_⟩
    · intro n
      exact ⟨(hB_open n).1.preimage continuous_subtype_val, (hB_open n).2⟩
    · intro V hV_open hxV
      rcases isOpen_induced_iff.mp hV_open with ⟨U, hU_open, hU_eq⟩
      have hxU : x.1 ∈ U := by
        have : x ∈ (Subtype.val : ↥Y → W) ⁻¹' U := by
          rw [hU_eq]; exact hxV
        exact this
      rcases hB_base U hU_open hxU with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [← hU_eq]
      exact Set.preimage_mono hn

private lemma nfDeriv_one (W : Type u) [TopologicalSpace W] :
    L0268.nfDeriv W (1 : Ordinal.{u}) =
      closure { x : W | ¬ L0268.IsFirstCountableAt W x } := by
  have h1 : (1 : Ordinal.{u}) = Order.succ (0 : Ordinal.{u}) := by
    simp [Order.succ_eq_add_one]
  rw [h1, nfDeriv_succ]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closure_iff] at hy ⊢
    intro V hV hxV
    rcases hy ((Subtype.val : ↥(L0268.nfDeriv W 0) → W) ⁻¹' V)
      (hV.preimage continuous_subtype_val) hxV with ⟨z, hzV, hzN⟩
    refine ⟨z.1, hzV, ?_⟩
    intro hfc
    apply hzN
    exact (isFirstCountableAt_iff_of_open_subset isOpen_univ
      (by rw [nfDeriv_zero]) (Set.mem_univ z.1)).mpr hfc
  · intro hx
    have hx0 : x ∈ L0268.nfDeriv W 0 := by rw [nfDeriv_zero]; exact Set.mem_univ x
    refine ⟨⟨x, hx0⟩, ?_, rfl⟩
    rw [mem_closure_iff] at hx ⊢
    intro V hV hyV
    rcases isOpen_induced_iff.mp hV with ⟨U, hU_open, hU_eq⟩
    have hxU : x ∈ U := by
      have : (⟨x, hx0⟩ : ↥(L0268.nfDeriv W 0)) ∈ (Subtype.val : ↥(L0268.nfDeriv W 0) → W) ⁻¹' U := by
        rw [hU_eq]; exact hyV
      exact this
    rcases hx U hU_open hxU with ⟨z, hzU, hzN⟩
    have hz0 : z ∈ L0268.nfDeriv W 0 := by rw [nfDeriv_zero]; exact Set.mem_univ z
    refine ⟨⟨z, hz0⟩, ?_, ?_⟩
    · rw [← hU_eq]; exact hzU
    · intro hfc
      apply hzN
      exact (isFirstCountableAt_iff_of_open_subset isOpen_univ
        (by rw [nfDeriv_zero]) (Set.mem_univ z)).mp hfc

-- Lemma 3 (S8-S12): any open subset of nfDeriv W 1 remains in nfDeriv W α for all α ≥ 1.
private lemma open_subset_nfDeriv_one_subset_all {W : Type u} [TopologicalSpace W]
    {O : Set W} (hO_open : IsOpen O) (hO_sub : O ⊆ L0268.nfDeriv W (1 : Ordinal.{u})) :
    ∀ α : Ordinal.{u}, (1 : Ordinal.{u}) ≤ α → O ⊆ L0268.nfDeriv W α := by
  intro α
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · intro h1
    exact absurd h1 (not_le_of_gt (zero_lt_one : (0 : Ordinal.{u}) < 1))
  · intro γ ih _
    by_cases hγ0 : γ = 0
    · subst hγ0
      simpa [Order.succ_eq_add_one] using hO_sub
    · have h1_le_γ : (1 : Ordinal.{u}) ≤ γ := by
        have hpos : (0 : Ordinal.{u}) < γ := bot_lt_iff_ne_bot.mpr hγ0
        simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hpos
      have hOγ : O ⊆ L0268.nfDeriv W γ := ih h1_le_γ
      rw [nfDeriv_succ]
      intro x hxO
      refine ⟨⟨x, hOγ hxO⟩, ?_, rfl⟩
      rw [mem_closure_iff]
      intro V hV_open hxV
      rcases isOpen_induced_iff.mp hV_open with ⟨U, hU_open, hU_eq⟩
      have hxU : x ∈ U := by
        have : (⟨x, hOγ hxO⟩ : ↥(L0268.nfDeriv W γ)) ∈
            (Subtype.val : ↥(L0268.nfDeriv W γ) → W) ⁻¹' U := by
          rw [hU_eq]; exact hxV
        exact this
      have hx1 : x ∈ closure { z : W | ¬ L0268.IsFirstCountableAt W z } := by
        rw [← nfDeriv_one]; exact hO_sub hxO
      rw [mem_closure_iff] at hx1
      rcases hx1 (U ∩ O) (hU_open.inter hO_open) ⟨hxU, hxO⟩ with ⟨z, ⟨hzU, hzO⟩, hzN⟩
      refine ⟨⟨z, hOγ hzO⟩, ?_, ?_⟩
      · rw [← hU_eq]; exact hzU
      · intro hfc
        exact hzN ((isFirstCountableAt_iff_of_open_subset hO_open hOγ hzO).mp hfc)
  · intro γ hγ ih _
    rw [nfDeriv_limit W γ hγ]
    intro x hxO
    refine Set.mem_iInter.mpr (fun β => Set.mem_iInter.mpr (fun hβ => ?_))
    by_cases hβ0 : β = 0
    · subst hβ0; rw [nfDeriv_zero]; exact Set.mem_univ x
    · have h1_le_β : (1 : Ordinal.{u}) ≤ β := by
        have hpos : (0 : Ordinal.{u}) < β := bot_lt_iff_ne_bot.mpr hβ0
        simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hpos
      exact ih β hβ h1_le_β hxO

-- Theorem A (S13-S15): stabilization of closure ((nfDeriv W α)ᶜ) for α ≥ 1.
private lemma closure_compl_nfDeriv_eq (W : Type u) [TopologicalSpace W]
    (α : Ordinal.{u}) (hα : (1 : Ordinal.{u}) ≤ α) :
    closure ((L0268.nfDeriv W α)ᶜ) = closure ((L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ) := by
  apply Set.Subset.antisymm
  · let O : Set W := (closure ((L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ))ᶜ
    have hO_open : IsOpen O := isClosed_closure.isOpen_compl
    have hO_sub1 : O ⊆ L0268.nfDeriv W (1 : Ordinal.{u}) := by
      intro x hxO
      by_contra hx1
      exact hxO (subset_closure hx1)
    have hO_subα : O ⊆ L0268.nfDeriv W α :=
      open_subset_nfDeriv_one_subset_all hO_open hO_sub1 α hα
    have hsub : (L0268.nfDeriv W α)ᶜ ⊆ closure ((L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ) := by
      intro x hxα
      by_contra hxcl
      exact hxα (hO_subα hxcl)
    exact closure_minimal hsub isClosed_closure
  · exact closure_mono (Set.compl_subset_compl.mpr
      ((nfDeriv_isClosed_and_antitone W α).2 (1 : Ordinal.{u}) hα))

-- Lemma 4 (S16-S18): firstCountableOpenUnion W = (nfDeriv W 1)ᶜ.
private lemma firstCountableOpenUnion_eq_compl_nfDeriv_one
    (W : Type u) [TopologicalSpace W] :
    L0273.firstCountableOpenUnion W = (L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ := by
  ext x
  constructor
  · rintro ⟨U, ⟨hU_open, hU_fc⟩, hxU⟩
    rw [Set.mem_compl_iff, nfDeriv_one, mem_closure_iff]
    intro hcl
    rcases hcl U hU_open hxU with ⟨z, hzU, hzN⟩
    exact hzN ((isFirstCountableAt_iff_of_open_subset hU_open Set.Subset.rfl hzU).mp
      (hU_fc ⟨z, hzU⟩))
  · intro hx
    refine ⟨(L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ, ⟨?_, ?_⟩, hx⟩
    · exact (nfDeriv_isClosed_and_antitone W (1 : Ordinal.{u})).1.isOpen_compl
    · intro y
      have hy_fc : L0268.IsFirstCountableAt W y.1 := by
        by_contra hnot
        apply y.2
        exact (Set.ext_iff.mp (nfDeriv_one W) y.1).mpr (subset_closure hnot)
      exact (isFirstCountableAt_iff_of_open_subset
        (nfDeriv_isClosed_and_antitone W (1 : Ordinal.{u})).1.isOpen_compl
        Set.Subset.rfl y.2).mpr hy_fc

-- Homeomorphism transport helpers (S19-S21).
private lemma isFirstCountableAt_of_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} (hx : L0268.IsFirstCountableAt X x) :
    L0268.IsFirstCountableAt Y (e x) := by
  rcases hx with ⟨B, hB_open, hB_base⟩
  refine ⟨fun n => e.symm ⁻¹' B n, ?_, ?_⟩
  · intro n
    refine ⟨(hB_open n).1.preimage e.symm.continuous, ?_⟩
    simpa using (hB_open n).2
  · intro V hV_open hxeV
    rcases hB_base (e ⁻¹' V) (hV_open.preimage e.continuous) hxeV with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    intro y hy
    have : e.symm y ∈ e ⁻¹' V := hn hy
    simpa using this

private lemma mem_firstCountableOpenUnion_of_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {y : Y} (hy : y ∈ L0273.firstCountableOpenUnion Y) :
    e.symm y ∈ L0273.firstCountableOpenUnion X := by
  rw [firstCountableOpenUnion_eq_compl_nfDeriv_one, Set.mem_compl_iff, nfDeriv_one] at hy ⊢
  intro hmem
  apply hy
  rw [mem_closure_iff] at hmem ⊢
  intro V hV_open hyV
  rcases hmem (e ⁻¹' V) (hV_open.preimage e.continuous) (by simpa using hyV) with ⟨z, hzV, hzN⟩
  refine ⟨e z, hzV, ?_⟩
  intro hfc
  exact hzN (by simpa using isFirstCountableAt_of_homeomorph e.symm hfc)

private lemma closure_firstCountableOpenUnion_eq_univ_of_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : closure (L0273.firstCountableOpenUnion Y) = Set.univ) :
    closure (L0273.firstCountableOpenUnion X) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rw [mem_closure_iff]
  intro V hV_open hxV
  have hex : e x ∈ closure (L0273.firstCountableOpenUnion Y) := by
    rw [h]; exact Set.mem_univ _
  rw [mem_closure_iff] at hex
  rcases hex (e.symm ⁻¹' V) (hV_open.preimage e.symm.continuous) (by simpa using hxV) with
    ⟨y, hyV, hyF⟩
  exact ⟨e.symm y, hyV, mem_firstCountableOpenUnion_of_homeomorph e hyF⟩

private lemma countablyParacompactSpace_of_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : CountablyParacompactSpace X) :
    CountablyParacompactSpace Y := by
  intro V hV_open hV_cov
  have hpre_open : ∀ n, IsOpen (e ⁻¹' V n) := fun n => (hV_open n).preimage e.continuous
  have hpre_cov : (⋃ n, e ⁻¹' V n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have : e x ∈ ⋃ n, V n := by rw [hV_cov]; exact Set.mem_univ _
    exact Set.mem_iUnion.mp this
  rcases hX (fun n => e ⁻¹' V n) hpre_open hpre_cov with ⟨β, W, hW_open, hW_cov, hW_lf, hW_ref⟩
  refine ⟨β, fun b => e.symm ⁻¹' W b, ?_, ?_, ?_, ?_⟩
  · intro b; exact (hW_open b).preimage e.symm.continuous
  · ext y
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have : e.symm y ∈ ⋃ b, W b := by rw [hW_cov]; exact Set.mem_univ _
    exact Set.mem_iUnion.mp this
  · intro y
    rcases hW_lf (e.symm y) with ⟨t, ht_nhds, ht_fin⟩
    refine ⟨e.symm ⁻¹' t, e.symm.continuous.continuousAt.preimage_mem_nhds ht_nhds, ?_⟩
    refine ht_fin.subset ?_
    intro b ⟨z, hzb, hzt⟩
    exact ⟨e.symm z, hzb, hzt⟩
  · intro b
    rcases hW_ref b with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    intro y hy
    have : e.symm y ∈ e ⁻¹' V n := hn hy
    simpa using this

private lemma t4Space_of_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : T4Space X) : T4Space Y := by
  haveI : T1Space X := hX.toT1Space
  haveI : NormalSpace X := hX.toNormalSpace
  haveI : T1Space Y := ⟨fun y => by
    have hset : ({y} : Set Y) = e.symm ⁻¹' {e.symm y} := by
      ext z; simp [e.symm.injective.eq_iff]
    rw [hset]
    exact isClosed_singleton.preimage e.symm.continuous⟩
  haveI : NormalSpace Y := ⟨fun s t hs ht hst => by
    rcases normal_separation (hs.preimage e.continuous) (ht.preimage e.continuous)
      (hst.preimage e) with ⟨u, v, hu, hv, hsu, htv, huv⟩
    refine ⟨e.symm ⁻¹' u, e.symm ⁻¹' v,
      hu.preimage e.symm.continuous, hv.preimage e.symm.continuous, ?_, ?_, ?_⟩
    · intro y hy; exact hsu (by simpa using hy)
    · intro y hy; exact htv (by simpa using hy)
    · rw [Set.disjoint_iff] at huv ⊢
      intro y ⟨hyu, hyv⟩
      exact huv ⟨hyu, hyv⟩⟩
  exact T4Space.mk

private lemma isDowkerSpace_of_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : IsDowkerSpace X) : IsDowkerSpace Y :=
  ⟨t4Space_of_homeomorph e hX.1,
    fun hY => hX.2 (countablyParacompactSpace_of_homeomorph e.symm hY)⟩

theorem L0274 : L0274.Stmt.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro W _ α hα
    exact closure_compl_nfDeriv_eq W α hα
  · intro W _
    have hEq := firstCountableOpenUnion_eq_compl_nfDeriv_one W
    exact ⟨hEq, congrArg closure hEq⟩
  · intro W _ hDowker _ hDeriv hCpc _
    have h1_le_ord : (1 : Ordinal.{u}) ≤ (Cardinal.aleph.{u} (1 : Ordinal.{u})).ord := by
      have h0_lt : (0 : Ordinal.{u}) < (Cardinal.aleph.{u} (1 : Ordinal.{u})).ord := by
        rw [Cardinal.lt_ord, Ordinal.card_zero]
        exact lt_of_lt_of_le Cardinal.aleph0_pos
          (Cardinal.aleph0_le_aleph (1 : Ordinal.{u}))
      simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt h0_lt
    have hcl_one : closure ((L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ) = Set.univ := by
      rw [← closure_compl_nfDeriv_eq W (Cardinal.aleph.{u} (1 : Ordinal.{u})).ord h1_le_ord]
      rw [hDeriv.1, Set.compl_empty, closure_univ]
    have hcl_fcou : closure (L0273.firstCountableOpenUnion W) = Set.univ := by
      rw [firstCountableOpenUnion_eq_compl_nfDeriv_one W, hcl_one]
    let e : ↥(Set.univ : Set W) ≃ₜ W := Homeomorph.Set.univ W
    have hDowker_univ : IsDowkerSpace ↥(Set.univ : Set W) :=
      isDowkerSpace_of_homeomorph e.symm hDowker
    have hCpc_cl : CountablyParacompactSpace
        ↥(closure (L0273.firstCountableOpenUnion ↥(Set.univ : Set W))) :=
      hCpc Set.univ isClosed_univ hDowker_univ
    have hcl_fcou_univ :
        closure (L0273.firstCountableOpenUnion ↥(Set.univ : Set W)) = Set.univ :=
      closure_firstCountableOpenUnion_eq_univ_of_homeomorph e hcl_fcou
    have hCpc_W : CountablyParacompactSpace W :=
      countablyParacompactSpace_of_homeomorph
        (((Homeomorph.setCongr hcl_fcou_univ).trans
          (Homeomorph.Set.univ ↥(Set.univ : Set W))).trans e)
        hCpc_cl
    exact hDowker.2 hCpc_W

end dowker_space
