import dowker_space.Statements.L0220a

namespace dowker_space
universe u

theorem L0220a : L0220a.Stmt.{u} := by
  intro X _ _ F hF hF_empty x
  have hx_not_all : ¬ ∀ m, x ∈ F m := by
    intro hall
    have hmem : x ∈ ⋂ m, F m := Set.mem_iInter.mpr hall
    rw [hF_empty] at hmem
    exact hmem
  push_neg at hx_not_all
  obtain ⟨m, hxm⟩ := hx_not_all
  have hnhds : (F m)ᶜ ∈ nhds x := (hF m).isOpen_compl.mem_nhds hxm
  obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hCF⟩ := (closed_nhds_basis x).mem_iff.mp hnhds
  obtain ⟨W, hWC, hW_open, hxW⟩ := mem_nhds_iff.mp hC_nhds
  refine ⟨m, W, hW_open, hxW, ?_⟩
  rw [Set.disjoint_left]
  intro y hycl hyFm
  have hyC : y ∈ C := closure_minimal hWC hC_closed hycl
  exact hCF hyC hyFm

end dowker_space
