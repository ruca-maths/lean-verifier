import dowker_space.Statements.L0169a

namespace dowker_space
universe u

theorem L0169a : L0169a.Stmt.{u} := by
  intro X _ _ U hU x hxU
  obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hCU⟩ := (closed_nhds_basis x).mem_iff.mp (hU.mem_nhds hxU)
  obtain ⟨V, hVC, hV_open, hxV⟩ := mem_nhds_iff.mp hC_nhds
  exact ⟨V, hV_open, hxV, Set.Subset.trans (closure_minimal hVC hC_closed) hCU⟩

end dowker_space
