import dowker_space.Defs
import dowker_space.Statements.L0080a

namespace dowker_space

universe u

theorem L0080a : L0080a.Stmt.{u} := by
  intro X _ ι U hU_open hU_disj hU_cov hcp V hV_open hV_cov
  have hsub : ∀ i : ι,
      ∃ (β : Type u) (W : β → Set (U i)),
        (∀ b, IsOpen (W b)) ∧
        (⋃ b, W b) = Set.univ ∧
        LocallyFinite W ∧
        ∀ b, ∃ n, W b ⊆ (Subtype.val : U i → X) ⁻¹' V n := by
    intro i
    apply hcp i (fun n => (Subtype.val : U i → X) ⁻¹' V n)
    · intro n
      exact (hV_open n).preimage continuous_subtype_val
    · ext ⟨x, hx⟩
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      have hx_cov : x ∈ ⋃ n, V n := hV_cov.symm ▸ Set.mem_univ x
      exact Set.mem_iUnion.mp hx_cov
  choose β W hW_open hW_cov hW_lf hW_ref using hsub
  let G : (Σ i : ι, β i) → Set X := fun p => (Subtype.val : U p.1 → X) '' W p.1 p.2
  refine ⟨Σ i : ι, β i, G, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, b⟩
    exact (hU_open i).isOpenMap_subtype_val _ (hW_open i b)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx_u : x ∈ ⋃ i, U i := hU_cov.symm ▸ Set.mem_univ x
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_u
    have hx_w : (⟨x, hxi⟩ : U i) ∈ ⋃ b, W i b := (hW_cov i).symm ▸ Set.mem_univ (⟨x, hxi⟩ : U i)
    obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp hx_w
    exact ⟨⟨i, b⟩, ⟨x, hxi⟩, hxb, rfl⟩
  · intro x
    have hx_u : x ∈ ⋃ i, U i := hU_cov.symm ▸ Set.mem_univ x
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_u
    obtain ⟨t, ht_nhds, ht_fin⟩ := hW_lf i ⟨x, hxi⟩
    obtain ⟨O, hOt, hO_open, hxO⟩ := mem_nhds_iff.mp ht_nhds
    let O' : Set X := (Subtype.val : U i → X) '' O
    have hO'_open : IsOpen O' := (hU_open i).isOpenMap_subtype_val _ hO_open
    have hxO' : x ∈ O' := ⟨⟨x, hxi⟩, hxO, rfl⟩
    refine ⟨O', hO'_open.mem_nhds hxO', ?_⟩
    refine (ht_fin.image (Sigma.mk i)).subset ?_
    rintro ⟨j, b⟩ ⟨y, ⟨⟨z, hzj⟩, hzW, rfl⟩, ⟨⟨w, hwi⟩, hwO, hwz⟩⟩
    have hji : j = i := by
      by_contra hne
      have hz_eq : z = w := hwz.symm
      exact Set.disjoint_left.mp (hU_disj hne) hzj (hz_eq ▸ hwi)
    subst hji
    refine ⟨b, ?_, rfl⟩
    refine ⟨⟨z, hzj⟩, hzW, ?_⟩
    have hzw : (⟨z, hzj⟩ : U j) = ⟨w, hwi⟩ := Subtype.ext hwz.symm
    rw [hzw]
    exact hOt hwO
  · rintro ⟨i, b⟩
    obtain ⟨n, hn⟩ := hW_ref i b
    refine ⟨n, ?_⟩
    rintro x ⟨y, hyW, rfl⟩
    exact hn hyW

end dowker_space
