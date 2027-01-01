import Mathlib.Topology.Homeomorph
import dowker_space.Statements.L0276
import dowker_space.Lemmas.L0274

set_option autoImplicit false

namespace dowker_space

universe u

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

private lemma isFirstCountableSpace_of_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : L0268.IsFirstCountableSpace X) :
    L0268.IsFirstCountableSpace Y := by
  intro y
  have h := isFirstCountableAt_of_homeomorph e (hX (e.symm y))
  simpa using h

private lemma preimage_firstCountableOpenUnion_subset
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    e ⁻¹' L0273.firstCountableOpenUnion Y ⊆ L0273.firstCountableOpenUnion X := by
  intro x hx
  rcases hx with ⟨U, ⟨hU_open, hU_fc⟩, hxU⟩
  refine ⟨e ⁻¹' U, ⟨hU_open.preimage e.continuous, ?_⟩, hxU⟩
  let eVU : ↥U ≃ₜ ↥(e ⁻¹' U) :=
    { toFun := fun y => ⟨e.symm y.1, by simp [y.2]⟩
      invFun := fun z => ⟨e z.1, z.2⟩
      left_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
      continuous_toFun :=
        (e.symm.continuous.comp continuous_subtype_val).subtype_mk (fun y => by simp [y.2])
      continuous_invFun :=
        (e.continuous.comp continuous_subtype_val).subtype_mk (fun z => z.2) }
  exact isFirstCountableSpace_of_homeomorph eVU hU_fc

private lemma preimage_firstCountableOpenUnion_eq
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    e ⁻¹' L0273.firstCountableOpenUnion Y = L0273.firstCountableOpenUnion X := by
  apply Set.Subset.antisymm
  · exact preimage_firstCountableOpenUnion_subset e
  · intro x hx
    have hx' : e x ∈ e.symm ⁻¹' L0273.firstCountableOpenUnion X := by
      simp [hx]
    exact preimage_firstCountableOpenUnion_subset e.symm hx'

private lemma preimage_closure_eq
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (s : Set Y) :
    closure (e ⁻¹' s) = e ⁻¹' closure s := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.preimage_mono subset_closure)
      (isClosed_closure.preimage e.continuous)
  · intro x hx
    have hsub : closure (e.symm ⁻¹' (e ⁻¹' s)) ⊆ e.symm ⁻¹' closure (e ⁻¹' s) :=
      closure_minimal (Set.preimage_mono subset_closure)
        (isClosed_closure.preimage e.symm.continuous)
    have hs : e.symm ⁻¹' (e ⁻¹' s) = s := by
      ext y
      simp
    rw [hs] at hsub
    have hmem : e x ∈ e.symm ⁻¹' closure (e ⁻¹' s) := hsub hx
    simpa using hmem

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

theorem L0276 : L0276.Stmt.{u} := by
  intro W _ γ hW _ _ hadd _ hderiv hcp
  have h1_le_γ : (1 : Ordinal.{u}) ≤ γ := by
    simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hadd.1
  have h_cl_eq :
      closure ((L0268.nfDeriv W γ)ᶜ) =
        closure ((L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ) :=
    (L0274.{u}).1 W γ h1_le_γ
  have h_cl_fc :
      closure (L0273.firstCountableOpenUnion W) =
        closure ((L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ) :=
    ((L0274.{u}).2.1 W).2
  have h_cl_W : closure (L0273.firstCountableOpenUnion W) = Set.univ := by
    rw [h_cl_fc, ← h_cl_eq, hderiv.1, Set.compl_empty, closure_univ]
  let e : ↥(Set.univ : Set W) ≃ₜ W := Homeomorph.Set.univ W
  have h_univ_dowker : IsDowkerSpace ↥(Set.univ : Set W) :=
    isDowkerSpace_of_homeomorph e.symm hW
  have h_cp_cl :
      CountablyParacompactSpace
        ↥(closure (L0273.firstCountableOpenUnion ↥(Set.univ : Set W))) :=
    hcp Set.univ isClosed_univ h_univ_dowker
  have h_cl_univ :
      closure (L0273.firstCountableOpenUnion ↥(Set.univ : Set W)) = Set.univ := by
    rw [← preimage_firstCountableOpenUnion_eq e, preimage_closure_eq e, h_cl_W,
      Set.preimage_univ]
  have h_cp_W : CountablyParacompactSpace W :=
    countablyParacompactSpace_of_homeomorph
      (((Homeomorph.setCongr h_cl_univ).trans
        (Homeomorph.Set.univ ↥(Set.univ : Set W))).trans e)
      h_cp_cl
  exact hW.2 h_cp_W

end dowker_space
