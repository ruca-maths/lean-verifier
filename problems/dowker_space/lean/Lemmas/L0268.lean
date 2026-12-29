import dowker_space.Statements.L0268
import dowker_space.Lemmas.L0001
import dowker_space.Lemmas.L0002
import dowker_space.Lemmas.L0261
import Mathlib.Topology.Homeomorph

namespace dowker_space

universe u

section Helpers

private lemma isClosed_image_val_of_isClosed
    {X : Type u} [TopologicalSpace X] {s : Set X} (hs : IsClosed s)
    {t : Set ↥s} (ht : IsClosed t) :
    IsClosed ((Subtype.val : ↥s → X) '' t) := by
  rw [isClosed_induced_iff] at ht
  obtain ⟨t', ht'_closed, rfl⟩ := ht
  have heq : (Subtype.val : ↥s → X) '' ((Subtype.val : ↥s → X) ⁻¹' t') = t' ∩ s := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hyt, rfl⟩
      exact ⟨hyt, hy⟩
    · rintro ⟨hxt, hxs⟩
      exact ⟨⟨x, hxs⟩, hxt, rfl⟩
  rw [heq]
  exact ht'_closed.inter hs

private lemma countablyParacompact_of_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace X] [NormalSpace Y]
    (e : X ≃ₜ Y) (hX : CountablyParacompactSpace X) :
    CountablyParacompactSpace Y := by
  rw [(L0001.{u} Y).1]
  intro F hF_closed hF_anti hF_empty
  have hE := (L0001.{u} X).1.mp hX (fun n => e ⁻¹' F n)
    (fun n => (hF_closed n).preimage e.continuous)
    (fun m n hmn x hx => hF_anti hmn hx)
    (by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hmem : e x ∈ ⋂ n : ℕ, F n := Set.mem_iInter.mpr hx
      rw [hF_empty] at hmem
      exact hmem)
  obtain ⟨U, hU_open, hFU, hU_empty⟩ := hE
  refine ⟨fun n => e.symm ⁻¹' U n, ?_, ?_, ?_⟩
  · intro n
    exact (hU_open n).preimage e.symm.continuous
  · intro n y hy
    change e.symm y ∈ U n
    apply hFU n
    change e (e.symm y) ∈ F n
    rw [e.apply_symm_apply]
    exact hy
  · ext y
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hy
    have hmem : e.symm y ∈ ⋂ n : ℕ, U n := Set.mem_iInter.mpr hy
    rw [hU_empty] at hmem
    exact hmem

private def subtypePreimageHomeomorph
    {X : Type u} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B) :
    ↥((Subtype.val : ↥B → X) ⁻¹' A) ≃ₜ ↥A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hAB y.2⟩, y.2⟩
  left_inv x := by cases x with | mk val prop => cases val; rfl
  right_inv y := by cases y; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

private def subtypeImageHomeomorph
    {X : Type u} [TopologicalSpace X] {B : Set X} (t : Set ↥B) :
    ↥t ≃ₜ ↥((Subtype.val : ↥B → X) '' t) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨y.1, by
    obtain ⟨z, _, hz⟩ := y.2
    exact hz ▸ z.2⟩, by
    obtain ⟨z, hzt, hz⟩ := y.2
    have heq : (⟨y.1, hz ▸ z.2⟩ : ↥B) = z := Subtype.ext hz.symm
    exact heq ▸ hzt⟩
  left_inv x := by cases x with | mk val prop => cases val; rfl
  right_inv y := by cases y; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

private lemma isFirstCountableAt_of_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} (hx : L0268.IsFirstCountableAt X x) :
    L0268.IsFirstCountableAt Y (e x) := by
  obtain ⟨B, hB, hbasis⟩ := hx
  refine ⟨fun n => e.symm ⁻¹' B n, ?_, ?_⟩
  · intro n
    refine ⟨(hB n).1.preimage e.symm.continuous, ?_⟩
    change e.symm (e x) ∈ B n
    rw [e.symm_apply_apply]
    exact (hB n).2
  · intro V hV_open hyV
    obtain ⟨n, hn⟩ := hbasis (e ⁻¹' V) (hV_open.preimage e.continuous) hyV
    refine ⟨n, fun y hy => ?_⟩
    have hmem : e (e.symm y) ∈ V := hn hy
    rwa [e.apply_symm_apply] at hmem

private lemma isFirstCountableAt_subtype
    {X : Type u} [TopologicalSpace X] {s : Set X} {y : ↥s}
    (h : L0268.IsFirstCountableAt X y.1) :
    L0268.IsFirstCountableAt ↥s y := by
  obtain ⟨B, hB, hbasis⟩ := h
  refine ⟨fun n => (Subtype.val : ↥s → X) ⁻¹' B n, ?_, ?_⟩
  · intro n
    exact ⟨(hB n).1.preimage continuous_subtype_val, (hB n).2⟩
  · intro V hV_open hyV
    rw [isOpen_induced_iff] at hV_open
    obtain ⟨V', hV'_open, rfl⟩ := hV_open
    obtain ⟨n, hn⟩ := hbasis V' hV'_open hyV
    exact ⟨n, fun z hz => hn hz⟩

private lemma nfDeriv_zero (X : Type u) [TopologicalSpace X] :
    L0268.nfDeriv X 0 = Set.univ := by
  unfold L0268.nfDeriv
  rw [Ordinal.limitRecOn_zero]

private lemma nfDeriv_succ (X : Type u) [TopologicalSpace X] (α : Ordinal.{u}) :
    L0268.nfDeriv X (α + 1) =
      (Subtype.val : ↥(L0268.nfDeriv X α) → X) ''
        closure { y : ↥(L0268.nfDeriv X α) | ¬ L0268.IsFirstCountableAt ↥(L0268.nfDeriv X α) y } := by
  unfold L0268.nfDeriv
  rw [Ordinal.add_one_eq_succ, Ordinal.limitRecOn_succ]

private lemma nfDeriv_limit (X : Type u) [TopologicalSpace X]
    {α : Ordinal.{u}} (hα : Ordinal.IsLimit α) :
    L0268.nfDeriv X α = ⋂ (β : Ordinal.{u}) (_ : β < α), L0268.nfDeriv X β := by
  unfold L0268.nfDeriv
  exact Ordinal.limitRecOn_limit α _ _ _ hα

private lemma nfDeriv_isClosed_and_antitone (X : Type u) [TopologicalSpace X] :
    ∀ γ : Ordinal.{u},
      IsClosed (L0268.nfDeriv X γ) ∧
      ∀ β : Ordinal.{u}, β ≤ γ → L0268.nfDeriv X γ ⊆ L0268.nfDeriv X β := by
  intro γ
  refine Ordinal.limitRecOn γ ?_ ?_ ?_
  · refine ⟨by rw [nfDeriv_zero]; exact isClosed_univ, ?_⟩
    intro β hβ
    have hβ0 : β = 0 := le_antisymm hβ (Ordinal.zero_le β)
    subst hβ0
    exact Set.Subset.rfl
  · intro α ih
    have hsucc : Order.succ α = α + 1 := (Ordinal.add_one_eq_succ α).symm
    rw [hsucc]
    refine ⟨?_, ?_⟩
    · rw [nfDeriv_succ]
      exact isClosed_image_val_of_isClosed ih.1 isClosed_closure
    · intro β hβ
      have hsub : L0268.nfDeriv X (α + 1) ⊆ L0268.nfDeriv X α := by
        rw [nfDeriv_succ]
        rintro _ ⟨y, _, rfl⟩
        exact y.2
      rw [← hsucc] at hβ
      rcases lt_or_eq_of_le hβ with hlt | rfl
      · exact hsub.trans (ih.2 β (Order.lt_succ_iff.mp hlt))
      · rw [hsucc]
        exact Set.Subset.rfl
  · intro α hα ih
    refine ⟨?_, ?_⟩
    · rw [nfDeriv_limit X hα]
      exact isClosed_iInter (fun β => isClosed_iInter (fun h => (ih β h).1))
    · intro β hβ
      rcases lt_or_eq_of_le hβ with hlt | rfl
      · rw [nfDeriv_limit X hα]
        intro x hx
        exact Set.mem_iInter.mp (Set.mem_iInter.mp hx β) hlt
      · exact Set.Subset.rfl

private lemma isLimit_add_omega0 (β : Ordinal.{u}) :
    Ordinal.IsLimit (β + Ordinal.omega0) := by
  refine ⟨?_, ?_⟩
  · intro h0
    have hle : Ordinal.omega0 ≤ β + Ordinal.omega0 := Ordinal.le_add_left Ordinal.omega0 β
    rw [h0] at hle
    exact not_lt_of_ge hle Ordinal.omega0_pos
  · intro a ha
    rw [← Ordinal.add_one_eq_succ]
    rcases lt_or_ge a β with haβ | hβa
    · have h1 : a + 1 ≤ β := by
        rw [Ordinal.add_one_eq_succ]
        exact Order.succ_le_of_lt haβ
      have hβ_lt : β < β + Ordinal.omega0 := by
        simpa only [add_zero] using (add_lt_add_iff_left β).mpr Ordinal.omega0_pos
      exact lt_of_le_of_lt h1 hβ_lt
    · have hadd : β + (a - β) = a := Ordinal.add_sub_cancel_of_le hβa
      have hsub_lt : a - β < Ordinal.omega0 := by
        rw [← hadd] at ha
        exact (add_lt_add_iff_left β).mp ha
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub_lt
      have ha_eq : a = β + (n : Ordinal.{u}) := by
        rw [← hadd, hn]
      rw [ha_eq, add_assoc, ← Nat.cast_one, ← Nat.cast_add]
      exact (add_lt_add_iff_left β).mpr (Ordinal.lt_omega0.mpr ⟨n + 1, rfl⟩)

private lemma nfDeriv_add_omega0 (X : Type u) [TopologicalSpace X] (β : Ordinal.{u}) :
    L0268.nfDeriv X (β + Ordinal.omega0) =
      ⋂ n : ℕ, L0268.nfDeriv X (β + (n : Ordinal.{u})) := by
  rw [nfDeriv_limit X (isLimit_add_omega0 β)]
  ext x
  simp only [Set.mem_iInter]
  constructor
  · intro hx n
    exact hx (β + (n : Ordinal.{u}))
      ((add_lt_add_iff_left β).mpr (Ordinal.lt_omega0.mpr ⟨n, rfl⟩))
  · intro hx γ hγ
    rcases lt_or_ge γ β with hγβ | hβγ
    · have hle : γ ≤ β + ((0 : ℕ) : Ordinal.{u}) := by
        rw [Nat.cast_zero, add_zero]
        exact le_of_lt hγβ
      exact (nfDeriv_isClosed_and_antitone X (β + ((0 : ℕ) : Ordinal.{u}))).2 γ hle (hx 0)
    · have hadd : β + (γ - β) = γ := Ordinal.add_sub_cancel_of_le hβγ
      have hsub_lt : γ - β < Ordinal.omega0 := by
        rw [← hadd] at hγ
        exact (add_lt_add_iff_left β).mp hγ
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub_lt
      have hγ_eq : γ = β + (n : Ordinal.{u}) := by
        rw [← hadd, hn]
      rw [hγ_eq]
      exact hx n

private lemma part0 :
    ∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (Z : Set X),
      IsClosed Z →
      CountablyParacompactSpace ↥Z →
      (∀ K : Set X, IsClosed K → Z ∩ K = ∅ → CountablyParacompactSpace ↥K) →
      CountablyParacompactSpace X := by
  intro X _ hNormX Z hZ_closed hZ_cp hK
  rw [(L0001.{u} X).1]
  intro F hF_closed hF_anti hF_empty
  haveI : NormalSpace ↥Z := (L0002.{u} X Z hZ_closed).2.1 hNormX
  have hE := (L0001.{u} ↥Z).1.mp hZ_cp (fun n => (Subtype.val : ↥Z → X) ⁻¹' F n)
    (fun n => (hF_closed n).preimage continuous_subtype_val)
    (fun m n hmn x hx => hF_anti hmn hx)
    (by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hmem : x.1 ∈ ⋂ n : ℕ, F n := Set.mem_iInter.mpr hx
      rw [hF_empty] at hmem
      exact hmem)
  obtain ⟨V, hV_open, hEV, hV_empty⟩ := hE
  have hsep : ∀ n : ℕ,
      ∃ (u o : Set X),
        IsOpen u ∧ IsOpen o ∧
        F n ⊆ u ∧
        Z \ ((Subtype.val : ↥Z → X) '' V n) ⊆ o ∧
        Disjoint u o := by
    intro n
    have hB_eq : Z \ ((Subtype.val : ↥Z → X) '' V n) = (Subtype.val : ↥Z → X) '' (V n)ᶜ := by
      ext x
      constructor
      · rintro ⟨hxZ, hxV⟩
        refine ⟨⟨x, hxZ⟩, ?_, rfl⟩
        intro hxVn
        exact hxV ⟨⟨x, hxZ⟩, hxVn, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z.2, ?_⟩
        rintro ⟨w, hw, hwz⟩
        have heq : w = z := Subtype.ext hwz
        exact hz (heq ▸ hw)
    have hB_closed : IsClosed (Z \ ((Subtype.val : ↥Z → X) '' V n)) := by
      rw [hB_eq]
      exact isClosed_image_val_of_isClosed hZ_closed (hV_open n).isClosed_compl
    have hFB_disj : Disjoint (F n) (Z \ ((Subtype.val : ↥Z → X) '' V n)) := by
      rw [Set.disjoint_left]
      intro x hxF hxB
      exact hxB.2 ⟨⟨x, hxB.1⟩, hEV n hxF, rfl⟩
    exact normal_separation (hF_closed n) hB_closed hFB_disj
  choose U O hU_open hO_open hFU hBO hUO_disj using hsep
  let C : Set X := ⋂ n : ℕ, closure (U n)
  have hC_closed : IsClosed C := isClosed_iInter (fun n => isClosed_closure)
  have hZC_empty : Z ∩ C = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxZ hxC
    have hxV_all : (⟨x, hxZ⟩ : ↥Z) ∈ ⋂ n : ℕ, V n := by
      refine Set.mem_iInter.mpr (fun n => ?_)
      by_contra hxVn
      have hxB : x ∈ Z \ ((Subtype.val : ↥Z → X) '' V n) := by
        refine ⟨hxZ, ?_⟩
        rintro ⟨w, hw, hwx⟩
        have heq : w = ⟨x, hxZ⟩ := Subtype.ext hwx
        exact hxVn (heq ▸ hw)
      have hxO : x ∈ O n := hBO n hxB
      have hxcl : x ∈ closure (U n) := Set.mem_iInter.mp hxC n
      obtain ⟨y, hyO, hyU⟩ := mem_closure_iff.mp hxcl (O n) (hO_open n) hxO
      exact Set.disjoint_left.mp (hUO_disj n) hyU hyO
    rw [hV_empty] at hxV_all
    exact hxV_all
  have hC_cp : CountablyParacompactSpace ↥C := hK C hC_closed hZC_empty
  haveI : NormalSpace ↥C := (L0002.{u} X C hC_closed).2.1 hNormX
  have hG := (L0001.{u} ↥C).1.mp hC_cp (fun n => (Subtype.val : ↥C → X) ⁻¹' F n)
    (fun n => (hF_closed n).preimage continuous_subtype_val)
    (fun m n hmn x hx => hF_anti hmn hx)
    (by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hmem : x.1 ∈ ⋂ n : ℕ, F n := Set.mem_iInter.mpr hx
      rw [hF_empty] at hmem
      exact hmem)
  obtain ⟨G, hG_open, hKG, hG_empty⟩ := hG
  refine ⟨fun n => U n \ ((Subtype.val : ↥C → X) '' (G n)ᶜ), ?_, ?_, ?_⟩
  · intro n
    exact (hU_open n).sdiff (isClosed_image_val_of_isClosed hC_closed (hG_open n).isClosed_compl)
  · intro n x hxF
    refine ⟨hFU n hxF, ?_⟩
    rintro ⟨c, hc, hcx⟩
    have hcF : c.1 ∈ F n := hcx ▸ hxF
    exact hc (hKG n hcF)
  · ext x
    simp only [Set.mem_iInter, Set.mem_diff, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxC : x ∈ C := Set.mem_iInter.mpr (fun n => subset_closure (hx n).1)
    have hxG_all : (⟨x, hxC⟩ : ↥C) ∈ ⋂ n : ℕ, G n := by
      refine Set.mem_iInter.mpr (fun n => ?_)
      by_contra hxGn
      exact (hx n).2 ⟨⟨x, hxC⟩, hxGn, rfl⟩
    rw [hG_empty] at hxG_all
    exact hxG_all

private lemma parta :
    ∀ (X : Type u) [TopologicalSpace X],
      IsDowkerSpace X →
      (∀ F : Set X, IsClosed F → L0268.IsFirstCountableSpace ↥F → CountablyParacompactSpace ↥F) →
      ∀ α : Ordinal.{u},
        IsDowkerSpace ↥(L0268.nfDeriv X α) →
        IsClosed (L0268.nfDeriv X (α + 1)) ∧
        IsDowkerSpace ↥(L0268.nfDeriv X (α + 1)) ∧
        (L0268.nfDeriv X (α + 1)).Nonempty ∧
        (Cardinal.mk X = Cardinal.aleph 1 →
          Cardinal.mk ↥(L0268.nfDeriv X (α + 1)) = Cardinal.aleph 1) := by
  intro X _ hDowkerX hFC α hDowkerα
  have hXα_closed : IsClosed (L0268.nfDeriv X α) :=
    (nfDeriv_isClosed_and_antitone X α).1
  have hXα1_closed : IsClosed (L0268.nfDeriv X (α + 1)) :=
    (nfDeriv_isClosed_and_antitone X (α + 1)).1
  have hsub : L0268.nfDeriv X (α + 1) ⊆ L0268.nfDeriv X α :=
    (nfDeriv_isClosed_and_antitone X (α + 1)).2 α (by
      rw [Ordinal.add_one_eq_succ]
      exact Order.le_succ α)
  haveI hT4_Xα1 : T4Space ↥(L0268.nfDeriv X (α + 1)) :=
    (L0002.{u} X (L0268.nfDeriv X (α + 1)) hXα1_closed).2.2 hDowkerX.1
  have hncp : ¬ CountablyParacompactSpace ↥(L0268.nfDeriv X (α + 1)) := by
    intro hcp
    let Z' : Set ↥(L0268.nfDeriv X α) :=
      (Subtype.val : ↥(L0268.nfDeriv X α) → X) ⁻¹' L0268.nfDeriv X (α + 1)
    have hZ'_closed : IsClosed Z' := hXα1_closed.preimage continuous_subtype_val
    haveI : NormalSpace ↥(L0268.nfDeriv X α) :=
      (L0002.{u} X (L0268.nfDeriv X α) hXα_closed).2.1 hDowkerX.1.toNormalSpace
    haveI : NormalSpace ↥(L0268.nfDeriv X (α + 1)) := hT4_Xα1.toNormalSpace
    haveI : NormalSpace ↥Z' :=
      (L0002.{u} ↥(L0268.nfDeriv X α) Z' hZ'_closed).2.1 inferInstance
    have hZ'_cp : CountablyParacompactSpace ↥Z' :=
      countablyParacompact_of_homeomorph (subtypePreimageHomeomorph hsub).symm hcp
    have hK' : ∀ K' : Set ↥(L0268.nfDeriv X α),
        IsClosed K' → Z' ∩ K' = ∅ → CountablyParacompactSpace ↥K' := by
      intro K' hK'_closed hZK'_empty
      let K : Set X := (Subtype.val : ↥(L0268.nfDeriv X α) → X) '' K'
      have hK_closed : IsClosed K := isClosed_image_val_of_isClosed hXα_closed hK'_closed
      have hK_fc : L0268.IsFirstCountableSpace ↥K := by
        intro y
        obtain ⟨z, hzK', hz_eq⟩ := y.2
        have hz_not_Z' : z ∉ Z' := by
          intro hzZ'
          have hmem : z ∈ Z' ∩ K' := ⟨hzZ', hzK'⟩
          rw [hZK'_empty] at hmem
          exact hmem
        have hz_fc_α : L0268.IsFirstCountableAt ↥(L0268.nfDeriv X α) z := by
          by_contra hnot
          apply hz_not_Z'
          change z.1 ∈ L0268.nfDeriv X (α + 1)
          rw [nfDeriv_succ]
          exact ⟨z, subset_closure hnot, rfl⟩
        have hz_fc_K' : L0268.IsFirstCountableAt ↥K' ⟨z, hzK'⟩ :=
          isFirstCountableAt_subtype hz_fc_α
        have heq_y : subtypeImageHomeomorph K' ⟨z, hzK'⟩ = y := Subtype.ext hz_eq
        have hy_fc := isFirstCountableAt_of_homeomorph (subtypeImageHomeomorph K') hz_fc_K'
        rwa [heq_y] at hy_fc
      have hK_cp : CountablyParacompactSpace ↥K := hFC K hK_closed hK_fc
      haveI : NormalSpace ↥K := (L0002.{u} X K hK_closed).2.1 hDowkerX.1.toNormalSpace
      haveI : NormalSpace ↥K' :=
        (L0002.{u} ↥(L0268.nfDeriv X α) K' hK'_closed).2.1 inferInstance
      exact countablyParacompact_of_homeomorph (subtypeImageHomeomorph K').symm hK_cp
    exact hDowkerα.2 (part0.{u} ↥(L0268.nfDeriv X α) Z' hZ'_closed hZ'_cp hK')
  have hne : (L0268.nfDeriv X (α + 1)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    haveI : IsEmpty ↥(L0268.nfDeriv X (α + 1)) := by
      rw [hemp]
      exact Set.isEmpty_coe_sort.mpr rfl
    have hcard0 : Cardinal.mk ↥(L0268.nfDeriv X (α + 1)) ≤ Cardinal.aleph0 := by
      rw [Cardinal.mk_eq_zero]
      exact zero_le _
    exact hncp (L0261.{u} ↥(L0268.nfDeriv X (α + 1)) hcard0)
  have hcard_eq : Cardinal.mk X = Cardinal.aleph 1 →
      Cardinal.mk ↥(L0268.nfDeriv X (α + 1)) = Cardinal.aleph 1 := by
    intro hcardX
    have hle : Cardinal.mk ↥(L0268.nfDeriv X (α + 1)) ≤ Cardinal.aleph 1 := by
      rw [← hcardX]
      exact Cardinal.mk_subtype_le (L0268.nfDeriv X (α + 1))
    by_contra hneq
    have hlt : Cardinal.mk ↥(L0268.nfDeriv X (α + 1)) < Cardinal.aleph 1 :=
      lt_of_le_of_ne hle hneq
    have haleph1 : Cardinal.aleph (1 : Ordinal.{u}) = Order.succ Cardinal.aleph0 := by
      have h1 : (1 : Ordinal.{u}) = Order.succ 0 := by
        rw [← Ordinal.add_one_eq_succ, zero_add]
      rw [h1, Cardinal.aleph_succ, Cardinal.aleph_zero]
    rw [haleph1, Order.lt_succ_iff] at hlt
    exact hncp (L0261.{u} ↥(L0268.nfDeriv X (α + 1)) hlt)
  exact ⟨hXα1_closed, ⟨hT4_Xα1, hncp⟩, hne, hcard_eq⟩

private lemma partb :
    ∀ (X : Type u) [TopologicalSpace X],
      IsDowkerSpace X →
      (∀ F : Set X, IsClosed F → L0268.IsFirstCountableSpace ↥F → CountablyParacompactSpace ↥F) →
      ∀ β : Ordinal.{u},
        (∀ n : ℕ, IsDowkerSpace ↥(L0268.nfDeriv X (β + (n : Ordinal.{u})))) →
        CountablyParacompactSpace ↥(L0268.nfDeriv X (β + Ordinal.omega0)) →
        ∃ W : Set X,
          IsClosed W ∧
          IsDowkerSpace ↥W ∧
          W ⊆ L0268.nfDeriv X β ∧
          W ∩ L0268.nfDeriv X (β + Ordinal.omega0) = ∅ ∧
          (∀ n : ℕ,
            IsClosed (L0268.nfDeriv ↥W (n : Ordinal.{u})) ∧
            IsDowkerSpace ↥(L0268.nfDeriv ↥W (n : Ordinal.{u}))) ∧
          (⋂ n : ℕ, L0268.nfDeriv ↥W (n : Ordinal.{u})) = ∅ ∧
          (∀ n : ℕ,
            L0268.IsFirstCountableSpace
              ↥(L0268.nfDeriv ↥W (n : Ordinal.{u}) \ L0268.nfDeriv ↥W ((n + 1 : ℕ) : Ordinal.{u}))) := by
  intro X _ hDowkerX hFC β hD hcp_lim
  have hXβ_closed : IsClosed (L0268.nfDeriv X β) :=
    (nfDeriv_isClosed_and_antitone X β).1
  have hXβ_dowker : IsDowkerSpace ↥(L0268.nfDeriv X β) := by
    have heq : β + ((0 : ℕ) : Ordinal.{u}) = β := by rw [Nat.cast_zero, add_zero]
    exact Eq.mp (congrArg (fun x : Ordinal.{u} => IsDowkerSpace ↥(L0268.nfDeriv X x)) heq) (hD 0)
  have hXlim_closed : IsClosed (L0268.nfDeriv X (β + Ordinal.omega0)) :=
    (nfDeriv_isClosed_and_antitone X (β + Ordinal.omega0)).1
  have hlim_sub : L0268.nfDeriv X (β + Ordinal.omega0) ⊆ L0268.nfDeriv X β :=
    (nfDeriv_isClosed_and_antitone X (β + Ordinal.omega0)).2 β
      (Ordinal.le_add_right β Ordinal.omega0)
  let Z' : Set ↥(L0268.nfDeriv X β) :=
    (Subtype.val : ↥(L0268.nfDeriv X β) → X) ⁻¹' L0268.nfDeriv X (β + Ordinal.omega0)
  have hZ'_closed : IsClosed Z' := hXlim_closed.preimage continuous_subtype_val
  haveI : NormalSpace ↥(L0268.nfDeriv X β) :=
    (L0002.{u} X (L0268.nfDeriv X β) hXβ_closed).2.1 hDowkerX.1.toNormalSpace
  haveI : NormalSpace ↥(L0268.nfDeriv X (β + Ordinal.omega0)) :=
    (L0002.{u} X (L0268.nfDeriv X (β + Ordinal.omega0)) hXlim_closed).2.1 hDowkerX.1.toNormalSpace
  haveI : NormalSpace ↥Z' :=
    (L0002.{u} ↥(L0268.nfDeriv X β) Z' hZ'_closed).2.1 inferInstance
  have hZ'_cp : CountablyParacompactSpace ↥Z' :=
    countablyParacompact_of_homeomorph (subtypePreimageHomeomorph hlim_sub).symm hcp_lim
  have hW'_exists : ∃ W' : Set ↥(L0268.nfDeriv X β),
      IsClosed W' ∧ Z' ∩ W' = ∅ ∧ ¬ CountablyParacompactSpace ↥W' := by
    by_contra hall
    push_neg at hall
    exact hXβ_dowker.2 (part0.{u} ↥(L0268.nfDeriv X β) Z' hZ'_closed hZ'_cp hall)
  obtain ⟨W', hW'_closed, hZW'_empty, hW'_ncp⟩ := hW'_exists
  let W : Set X := (Subtype.val : ↥(L0268.nfDeriv X β) → X) '' W'
  have hW_closed : IsClosed W := isClosed_image_val_of_isClosed hXβ_closed hW'_closed
  have hW_sub : W ⊆ L0268.nfDeriv X β := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hW_inter_empty : W ∩ L0268.nfDeriv X (β + Ordinal.omega0) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨z, hzW', rfl⟩ hx_lim
    have hzZ' : z ∈ Z' := hx_lim
    have hmem : z ∈ Z' ∩ W' := ⟨hzZ', hzW'⟩
    rw [hZW'_empty] at hmem
    exact hmem
  have hW_t4 : T4Space ↥W := (L0002.{u} X W hW_closed).2.2 hDowkerX.1
  haveI : NormalSpace ↥W := hW_t4.toNormalSpace
  haveI : NormalSpace ↥W' :=
    (L0002.{u} ↥(L0268.nfDeriv X β) W' hW'_closed).2.1 inferInstance
  have hW_ncp : ¬ CountablyParacompactSpace ↥W := fun hW_cp =>
    hW'_ncp (countablyParacompact_of_homeomorph (subtypeImageHomeomorph W').symm hW_cp)
  have hW_dowker : IsDowkerSpace ↥W := ⟨hW_t4, hW_ncp⟩
  have hW_fc : ∀ F' : Set ↥W,
      IsClosed F' → L0268.IsFirstCountableSpace ↥F' → CountablyParacompactSpace ↥F' := by
    intro F' hF'_closed hF'_fc
    let F : Set X := (Subtype.val : ↥W → X) '' F'
    have hF_closed : IsClosed F := isClosed_image_val_of_isClosed hW_closed hF'_closed
    have hF_fc : L0268.IsFirstCountableSpace ↥F := by
      intro y
      have h := isFirstCountableAt_of_homeomorph (subtypeImageHomeomorph F')
        (hF'_fc ((subtypeImageHomeomorph F').symm y))
      rwa [(subtypeImageHomeomorph F').apply_symm_apply] at h
    have hF_cp : CountablyParacompactSpace ↥F := hFC F hF_closed hF_fc
    haveI : NormalSpace ↥F := (L0002.{u} X F hF_closed).2.1 hDowkerX.1.toNormalSpace
    haveI : NormalSpace ↥F' := (L0002.{u} ↥W F' hF'_closed).2.1 inferInstance
    exact countablyParacompact_of_homeomorph (subtypeImageHomeomorph F').symm hF_cp
  have hW_deriv : ∀ n : ℕ,
      IsClosed (L0268.nfDeriv ↥W (n : Ordinal.{u})) ∧
      IsDowkerSpace ↥(L0268.nfDeriv ↥W (n : Ordinal.{u})) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, nfDeriv_zero]
      refine ⟨isClosed_univ, ?_, ?_⟩
      · exact (L0002.{u} ↥W Set.univ isClosed_univ).2.2 hW_t4
      · intro hcp_univ
        haveI : NormalSpace ↥(Set.univ : Set ↥W) :=
          (L0002.{u} ↥W Set.univ isClosed_univ).2.1 hW_t4.toNormalSpace
        exact hW_ncp (countablyParacompact_of_homeomorph (Homeomorph.Set.univ ↥W) hcp_univ)
    | succ n ih =>
      rw [Nat.cast_succ]
      have ha := parta.{u} ↥W hW_dowker hW_fc (n : Ordinal.{u}) ih.2
      exact ⟨ha.1, ha.2.1⟩
  have hW_mono : ∀ n : ℕ,
      (Subtype.val : ↥W → X) '' L0268.nfDeriv ↥W (n : Ordinal.{u}) ⊆
        L0268.nfDeriv X (β + (n : Ordinal.{u})) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero, nfDeriv_zero]
      rintro _ ⟨w, _, rfl⟩
      exact hW_sub w.2
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, nfDeriv_succ, nfDeriv_succ]
      let f : ↥(L0268.nfDeriv ↥W (n : Ordinal.{u})) → ↥(L0268.nfDeriv X (β + (n : Ordinal.{u}))) :=
        fun y => ⟨y.1.1, ih ⟨y.1, y.2, rfl⟩⟩
      have hf_cont : Continuous f := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val
      have hf_fc : ∀ y : ↥(L0268.nfDeriv ↥W (n : Ordinal.{u})),
          ¬ L0268.IsFirstCountableAt ↥(L0268.nfDeriv ↥W (n : Ordinal.{u})) y →
          ¬ L0268.IsFirstCountableAt ↥(L0268.nfDeriv X (β + (n : Ordinal.{u}))) (f y) := by
        intro y hy_nfc hfy_fc
        apply hy_nfc
        let A : Set ↥(L0268.nfDeriv X (β + (n : Ordinal.{u}))) :=
          (Subtype.val : ↥(L0268.nfDeriv X (β + (n : Ordinal.{u}))) → X) ⁻¹'
            ((Subtype.val : ↥W → X) '' L0268.nfDeriv ↥W (n : Ordinal.{u}))
        have hfy_A : f y ∈ A := ⟨y.1, y.2, rfl⟩
        have hA_fc : L0268.IsFirstCountableAt ↥A ⟨f y, hfy_A⟩ :=
          isFirstCountableAt_subtype hfy_fc
        let eA : ↥A ≃ₜ ↥(L0268.nfDeriv ↥W (n : Ordinal.{u})) :=
          (subtypePreimageHomeomorph ih).trans (subtypeImageHomeomorph _).symm
        have heA_eq : eA ⟨f y, hfy_A⟩ = y := by
          apply Subtype.ext
          apply Subtype.ext
          rfl
        have hy_fc := isFirstCountableAt_of_homeomorph eA hA_fc
        rwa [heA_eq] at hy_fc
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨y, hy_cl, rfl⟩ := hw
      have hfy_cl : f y ∈ closure { z : ↥(L0268.nfDeriv X (β + (n : Ordinal.{u}))) |
          ¬ L0268.IsFirstCountableAt ↥(L0268.nfDeriv X (β + (n : Ordinal.{u}))) z } := by
        have h1 : f y ∈ f '' closure { y' : ↥(L0268.nfDeriv ↥W (n : Ordinal.{u})) |
            ¬ L0268.IsFirstCountableAt ↥(L0268.nfDeriv ↥W (n : Ordinal.{u})) y' } :=
          ⟨y, hy_cl, rfl⟩
        have h2 := image_closure_subset_closure_image hf_cont h1
        exact closure_mono (by rintro _ ⟨y', hy', rfl⟩; exact hf_fc y' hy') h2
      exact ⟨f y, hfy_cl, rfl⟩
  have hW_inter_nat : (⋂ n : ℕ, L0268.nfDeriv ↥W (n : Ordinal.{u})) = ∅ := by
    ext w
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hw
    have hw_lim : w.1 ∈ L0268.nfDeriv X (β + Ordinal.omega0) := by
      rw [nfDeriv_add_omega0]
      exact Set.mem_iInter.mpr (fun n => hW_mono n ⟨w, hw n, rfl⟩)
    have hmem : w.1 ∈ W ∩ L0268.nfDeriv X (β + Ordinal.omega0) := ⟨w.2, hw_lim⟩
    rw [hW_inter_empty] at hmem
    exact hmem
  have hW_layers_fc : ∀ n : ℕ,
      L0268.IsFirstCountableSpace
        ↥(L0268.nfDeriv ↥W (n : Ordinal.{u}) \ L0268.nfDeriv ↥W ((n + 1 : ℕ) : Ordinal.{u})) := by
    intro n y
    have hy_not_cl : (⟨y.1, y.2.1⟩ : ↥(L0268.nfDeriv ↥W (n : Ordinal.{u}))) ∉
        closure { z : ↥(L0268.nfDeriv ↥W (n : Ordinal.{u})) |
          ¬ L0268.IsFirstCountableAt ↥(L0268.nfDeriv ↥W (n : Ordinal.{u})) z } := by
      intro hcl
      have hmem : y.1 ∈ L0268.nfDeriv ↥W ((n : Ordinal.{u}) + 1) :=
        Eq.mpr (congrArg (fun S : Set ↥W => y.1 ∈ S) (nfDeriv_succ ↥W (n : Ordinal.{u})))
          ⟨⟨y.1, y.2.1⟩, hcl, rfl⟩
      have hmem' : y.1 ∈ L0268.nfDeriv ↥W ((n + 1 : ℕ) : Ordinal.{u}) :=
        Eq.mp (congrArg (fun o : Ordinal.{u} => y.1 ∈ L0268.nfDeriv ↥W o) (Nat.cast_succ n).symm) hmem
      exact y.2.2 hmem'
    have hy_fc_n : L0268.IsFirstCountableAt ↥(L0268.nfDeriv ↥W (n : Ordinal.{u})) ⟨y.1, y.2.1⟩ := by
      by_contra hnot
      exact hy_not_cl (subset_closure hnot)
    let P : Set ↥(L0268.nfDeriv ↥W (n : Ordinal.{u})) :=
      (Subtype.val : ↥(L0268.nfDeriv ↥W (n : Ordinal.{u})) → ↥W) ⁻¹'
        (L0268.nfDeriv ↥W (n : Ordinal.{u}) \ L0268.nfDeriv ↥W ((n + 1 : ℕ) : Ordinal.{u}))
    have hy_P : (⟨y.1, y.2.1⟩ : ↥(L0268.nfDeriv ↥W (n : Ordinal.{u}))) ∈ P := y.2
    have hP_fc : L0268.IsFirstCountableAt ↥P ⟨⟨y.1, y.2.1⟩, hy_P⟩ :=
      isFirstCountableAt_subtype hy_fc_n
    let eP := subtypePreimageHomeomorph (Set.diff_subset :
      L0268.nfDeriv ↥W (n : Ordinal.{u}) \ L0268.nfDeriv ↥W ((n + 1 : ℕ) : Ordinal.{u}) ⊆
      L0268.nfDeriv ↥W (n : Ordinal.{u}))
    have heP_eq : eP ⟨⟨y.1, y.2.1⟩, hy_P⟩ = y := Subtype.ext rfl
    have hy_fc := isFirstCountableAt_of_homeomorph eP hP_fc
    rwa [heP_eq] at hy_fc
  exact ⟨W, hW_closed, hW_dowker, hW_sub, hW_inter_empty, hW_deriv, hW_inter_nat, hW_layers_fc⟩

end Helpers

theorem L0268 : L0268.Stmt.{u} :=
  ⟨part0, parta, partb⟩

end dowker_space
