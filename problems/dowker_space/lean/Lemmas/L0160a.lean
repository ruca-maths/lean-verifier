import dowker_space.Statements.L0160a

namespace dowker_space
universe u

theorem L0160a : L0160a.Stmt.{u} := by
  intro X _ _ E hE
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hcl : x ∈ closure E
  · have hxE : x ∈ E := by
      by_contra hnotE
      exact hx ⟨hcl, hnotE⟩
    rcases hE x hxE with ⟨W, hW_open, hW_inter⟩
    have hxW : x ∈ W := by
      have hmem : x ∈ W ∩ E := by
        rw [hW_inter]
        exact Set.mem_singleton x
      exact hmem.1
    refine ⟨W, ?_, hW_open, hxW⟩
    intro y hyW ⟨hy_cl, hy_nE⟩
    have hyx : y ≠ x := by
      intro h
      rw [h] at hy_nE
      exact hy_nE hxE
    rcases mem_closure_iff.mp hy_cl (W \ {x}) (hW_open.sdiff isClosed_singleton) ⟨hyW, hyx⟩
      with ⟨z, ⟨hzW, hzx⟩, hzE⟩
    have hz : z ∈ ({x} : Set X) := by
      rw [← hW_inter]
      exact ⟨hzW, hzE⟩
    exact hzx hz
  · refine ⟨(closure E)ᶜ, ?_, isClosed_closure.isOpen_compl, hcl⟩
    intro y hy ⟨hy_cl, _⟩
    exact hy hy_cl

end dowker_space
