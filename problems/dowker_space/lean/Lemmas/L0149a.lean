import dowker_space.Statements.L0149a

namespace dowker_space
universe u

theorem L0149a.proof : L0149a.Stmt.{u} := by
  intro X _ _ hP1 ⟨x, hx⟩ ι U hU_open hU_cover
  have hx_mem : x ∈ ⋃ i, U i := by
    rw [hU_cover]
    exact Set.mem_univ x
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx_mem
  obtain ⟨F, ⟨hF_mem, hF_closed⟩, hFU⟩ :=
    (closed_nhds_basis x).mem_iff.mp ((hU_open i₀).mem_nhds hi₀)
  obtain ⟨W, hWF, hW_open, hxW⟩ := mem_nhds_iff.mp hF_mem
  have hF_unc : ¬ F.Countable := fun hF_cnt =>
    hx W hW_open hxW (hF_cnt.mono hWF)
  have hcompl_cnt : (U i₀)ᶜ.Countable :=
    hP1 F (U i₀) hF_closed (hU_open i₀) hF_unc hFU
  have hcov : ∀ y : X, ∃ i : ι, y ∈ U i := fun y =>
    Set.mem_iUnion.mp (by rw [hU_cover]; exact Set.mem_univ y)
  let g : X → ι := fun y => Classical.choose (hcov y)
  have hg : ∀ y : X, y ∈ U (g y) := fun y => Classical.choose_spec (hcov y)
  refine ⟨insert i₀ (g '' (U i₀)ᶜ), (hcompl_cnt.image g).insert i₀, ?_⟩
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hy : y ∈ U i₀
  · exact ⟨i₀, Set.mem_insert i₀ _, hy⟩
  · exact ⟨g y, Set.mem_insert_of_mem i₀ ⟨y, hy, rfl⟩, hg y⟩

end dowker_space
