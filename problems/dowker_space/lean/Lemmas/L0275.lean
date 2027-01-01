import Mathlib.Topology.Homeomorph
import dowker_space.Statements.L0275
import dowker_space.Lemmas.L0274

set_option autoImplicit false

namespace dowker_space

universe u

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

theorem L0275 : L0275.Stmt.{u} := by
  intro W _ hDowker _ hDeriv _ hCP_A
  let ω₁ : Ordinal.{u} := (Cardinal.aleph.{u} (1 : Ordinal.{u})).ord
  have h1_lt_ω₁ : (1 : Ordinal.{u}) < ω₁ := by
    dsimp only [ω₁]
    rw [Cardinal.lt_ord, Ordinal.card_one]
    exact lt_of_lt_of_le Cardinal.one_lt_aleph0 (Cardinal.aleph0_le_aleph (1 : Ordinal.{u}))
  have h1_le_ω₁ : (1 : Ordinal.{u}) ≤ ω₁ := le_of_lt h1_lt_ω₁
  have hcl_eq :
      closure ((L0268.nfDeriv W ω₁)ᶜ) =
        closure ((L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ) :=
    (L0274.{u}).1 W ω₁ h1_le_ω₁
  have hA1_univ : L0274.Aset W (1 : Ordinal.{u}) = Set.univ := by
    change closure ((L0268.nfDeriv W (1 : Ordinal.{u}))ᶜ) = Set.univ
    rw [← hcl_eq, hDeriv.1, Set.compl_empty, closure_univ]
  have hCP_A1 : CountablyParacompactSpace ↥(L0274.Aset W (1 : Ordinal.{u})) :=
    hCP_A (1 : Ordinal.{u}) h1_lt_ω₁
  have e : ↥(L0274.Aset W (1 : Ordinal.{u})) ≃ₜ W :=
    (Homeomorph.setCongr hA1_univ).trans (Homeomorph.Set.univ W)
  have hCP_W : CountablyParacompactSpace W :=
    countablyParacompactSpace_of_homeomorph e hCP_A1
  exact hDowker.2 hCP_W

end dowker_space
