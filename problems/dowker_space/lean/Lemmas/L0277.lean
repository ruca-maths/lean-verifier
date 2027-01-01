import dowker_space.Statements.L0277
import dowker_space.Lemmas.L0002
import dowker_space.Lemmas.L0268
import dowker_space.Lemmas.L0273
import dowker_space.Lemmas.L0274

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
    {α : Ordinal.{u}} (hα : Ordinal.IsLimit α) :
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

private lemma nfDeriv_isClosed (W : Type u) [TopologicalSpace W] :
    ∀ α : Ordinal.{u}, IsClosed (L0268.nfDeriv W α) := by
  intro α
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · rw [nfDeriv_zero]; exact isClosed_univ
  · intro γ ih
    rw [nfDeriv_succ]
    exact isClosed_subtype_image_of_isClosed ih isClosed_closure
  · intro γ hγ ih
    rw [nfDeriv_limit W hγ]
    exact isClosed_iInter (fun β => isClosed_iInter (fun hβ => ih β hβ))

private lemma isFirstCountableAt_of_double_subtype
    {X : Type u} [TopologicalSpace X] {Y : Set X} {A : Set ↥Y} {B : Set X}
    (hsub : A ⊆ (Subtype.val : ↥Y → X) ⁻¹' B) (z : ↥A)
    (hfc : L0268.IsFirstCountableAt ↥B ⟨z.1.1, hsub z.2⟩) :
    L0268.IsFirstCountableAt ↥A z := by
  let ι : ↥A → ↥B := fun w => ⟨w.1.1, hsub w.2⟩
  have hι_cont : Continuous ι :=
    ⟨fun _ hV => by
      rcases isOpen_induced_iff.mp hV with ⟨U, hU_open, rfl⟩
      exact (hU_open.preimage (continuous_subtype_val : Continuous (Subtype.val : ↥Y → X))).preimage
        (continuous_subtype_val : Continuous (Subtype.val : ↥A → ↥Y))⟩
  rcases hfc with ⟨Bfun, hB_open, hB_base⟩
  refine ⟨fun n => ι ⁻¹' Bfun n, ?_, ?_⟩
  · intro n
    exact ⟨(hB_open n).1.preimage hι_cont, (hB_open n).2⟩
  · intro V hV_open hzV
    rcases isOpen_induced_iff.mp hV_open with ⟨V₁, hV₁_open, hV₁_eq⟩
    rcases isOpen_induced_iff.mp hV₁_open with ⟨U, hU_open, hU_eq⟩
    have hzU : z.1.1 ∈ U := by
      have hzV₁ : z.1 ∈ V₁ := by rw [← hV₁_eq] at hzV; exact hzV
      rw [← hU_eq] at hzV₁
      exact hzV₁
    rcases hB_base ((Subtype.val : ↥B → X) ⁻¹' U)
      (hU_open.preimage continuous_subtype_val) hzU with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    intro w hw
    have hwU : w.1.1 ∈ U := hn hw
    rw [← hV₁_eq]
    change w.1 ∈ V₁
    rw [← hU_eq]
    exact hwU

private lemma nfDeriv_subset_preimage
    (X : Type u) [TopologicalSpace X] (Y : Set X) :
    ∀ α : Ordinal.{u}, L0268.nfDeriv ↥Y α ⊆ (Subtype.val : ↥Y → X) ⁻¹' L0268.nfDeriv X α := by
  intro α
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · intro y _
    rw [Set.mem_preimage, nfDeriv_zero]
    exact Set.mem_univ y.1
  · intro β ih y hy
    rw [nfDeriv_succ] at hy
    rw [Set.mem_preimage, nfDeriv_succ]
    rcases hy with ⟨z, hz_cl, rfl⟩
    let ι : ↥(L0268.nfDeriv ↥Y β) → ↥(L0268.nfDeriv X β) := fun w => ⟨w.1.1, ih w.2⟩
    have hι_cont : Continuous ι :=
      ⟨fun _ hV => by
        rcases isOpen_induced_iff.mp hV with ⟨U, hU_open, rfl⟩
        exact (hU_open.preimage (continuous_subtype_val : Continuous (Subtype.val : ↥Y → X))).preimage
          (continuous_subtype_val : Continuous (Subtype.val : ↥(L0268.nfDeriv ↥Y β) → ↥Y))⟩
    refine ⟨ι z, ?_, rfl⟩
    rw [mem_closure_iff] at hz_cl ⊢
    intro V hV_open hιzV
    rcases hz_cl (ι ⁻¹' V) (hV_open.preimage hι_cont) hιzV with ⟨w, hwV, hwNF⟩
    refine ⟨ι w, hwV, ?_⟩
    intro hfc
    exact hwNF (isFirstCountableAt_of_double_subtype ih w hfc)
  · intro γ hγ ih y hy
    rw [nfDeriv_limit ↥Y hγ] at hy
    rw [Set.mem_preimage, nfDeriv_limit X hγ]
    refine Set.mem_iInter.mpr (fun β => Set.mem_iInter.mpr (fun hβ => ?_))
    exact ih β hβ (Set.mem_iInter.mp (Set.mem_iInter.mp hy β) hβ)

private lemma cp_of_isEmpty {X : Type u} [TopologicalSpace X] (hE : IsEmpty X) :
    CountablyParacompactSpace X := by
  intro _ _ _
  refine ⟨PEmpty.{u + 1}, fun b => PEmpty.elim b, fun b => PEmpty.elim b, ?_,
    fun x => hE.elim x, fun b => PEmpty.elim b⟩
  ext x
  exact hE.elim x

private lemma firstCountableOpenUnion_isOpen (W : Type u) [TopologicalSpace W] :
    IsOpen (L0273.firstCountableOpenUnion W) :=
  isOpen_sUnion (fun _ hU => hU.1)

private lemma firstCountableOpenUnion_isFirstCountableSpace (W : Type u) [TopologicalSpace W] :
    L0268.IsFirstCountableSpace ↥(L0273.firstCountableOpenUnion W) := by
  intro x
  rcases x.2 with ⟨U, ⟨hU_open, hU_fc⟩, hxU⟩
  rcases hU_fc ⟨x.1, hxU⟩ with ⟨B, hB_open, hB_base⟩
  choose G hG_open hG_eq using fun n : ℕ => isOpen_induced_iff.mp (hB_open n).1
  refine ⟨fun n => (Subtype.val : ↥(L0273.firstCountableOpenUnion W) → W) ⁻¹' (G n ∩ U), ?_, ?_⟩
  · intro n
    refine ⟨((hG_open n).inter hU_open).preimage continuous_subtype_val, ?_, hxU⟩
    have hxG : (⟨x.1, hxU⟩ : ↥U) ∈ (Subtype.val : ↥U → W) ⁻¹' G n := by
      rw [hG_eq n]; exact (hB_open n).2
    exact hxG
  · intro V hV_open hxV
    rcases isOpen_induced_iff.mp hV_open with ⟨V', hV'_open, hV'_eq⟩
    have hxV' : x.1 ∈ V' := by
      have : x ∈ (Subtype.val : ↥(L0273.firstCountableOpenUnion W) → W) ⁻¹' V' := by
        rw [hV'_eq]; exact hxV
      exact this
    rcases hB_base ((Subtype.val : ↥U → W) ⁻¹' V')
      (hV'_open.preimage continuous_subtype_val) hxV' with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    intro z ⟨hzG, hzU⟩
    rw [← hV'_eq]
    have hzB : (⟨z.1, hzU⟩ : ↥U) ∈ B n := by
      rw [← hG_eq n]; exact hzG
    exact hn hzB

theorem L0277 : L0277.Stmt.{u} := by
  refine ⟨?_, (L0273.{u}).2⟩
  intro X _ hDowker _ _ _ lam hCP_lam
  have hnf_closed : IsClosed (L0268.nfDeriv X lam) := nfDeriv_isClosed X lam
  have hExistsW : ∃ W : Set X,
      IsClosed W ∧ L0268.nfDeriv X lam ∩ W = ∅ ∧ ¬ CountablyParacompactSpace ↥W := by
    by_contra hNotEx
    have hAll : ∀ K : Set X, IsClosed K → L0268.nfDeriv X lam ∩ K = ∅ →
        CountablyParacompactSpace ↥K := by
      intro K hK hdisj
      by_contra hNCP
      exact hNotEx ⟨K, hK, hdisj, hNCP⟩
    haveI : NormalSpace X := hDowker.1.toNormalSpace
    exact hDowker.2 ((L0268.{u}).1 X (L0268.nfDeriv X lam) hnf_closed hCP_lam hAll)
  rcases hExistsW with ⟨W, hW_closed, hW_disj, hW_ncp⟩
  have hW_t4 : T4Space ↥W := ((L0002.{u}) X W hW_closed).2.2 hDowker.1
  have hW_dowker : IsDowkerSpace ↥W := ⟨hW_t4, hW_ncp⟩
  have hW_disj' : W ∩ L0268.nfDeriv X lam = ∅ := by
    rw [Set.inter_comm]; exact hW_disj
  have hW_mem : W ∈ L0273.WCal X lam := ⟨hW_closed, hW_dowker, hW_disj'⟩
  have hW_nf_empty : L0268.nfDeriv ↥W lam = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hw
    have hmem : w.1 ∈ W ∩ L0268.nfDeriv X lam :=
      ⟨w.2, nfDeriv_subset_preimage X W lam hw⟩
    rw [hW_disj'] at hmem
    exact hmem
  have hlam_ne_zero : lam ≠ (0 : Ordinal.{u}) := by
    intro h0
    subst h0
    rw [nfDeriv_zero] at hW_nf_empty
    have hE : IsEmpty ↥W := ⟨fun w => by
      have : w ∈ (Set.univ : Set ↥W) := Set.mem_univ w
      rw [hW_nf_empty] at this
      exact this⟩
    exact hW_ncp (cp_of_isEmpty hE)
  have h1_le_lam : (1 : Ordinal.{u}) ≤ lam := by
    have hpos : (0 : Ordinal.{u}) < lam := bot_lt_iff_ne_bot.mpr hlam_ne_zero
    simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hpos
  have hcl_eq :
      closure ((L0268.nfDeriv ↥W lam)ᶜ) =
        closure ((L0268.nfDeriv ↥W (1 : Ordinal.{u}))ᶜ) :=
    (L0274.{u}).1 ↥W lam h1_le_lam
  have hcl_fc :
      closure (L0273.firstCountableOpenUnion ↥W) =
        closure ((L0268.nfDeriv ↥W (1 : Ordinal.{u}))ᶜ) :=
    ((L0274.{u}).2.1 ↥W).2
  have hcl_univ : closure (L0273.firstCountableOpenUnion ↥W) = Set.univ := by
    rw [hcl_fc, ← hcl_eq, hW_nf_empty, Set.compl_empty, closure_univ]
  refine ⟨W, hW_mem, fun x => by rw [hcl_univ]; exact Set.mem_univ x,
    firstCountableOpenUnion_isOpen ↥W,
    firstCountableOpenUnion_isFirstCountableSpace ↥W⟩

end dowker_space
