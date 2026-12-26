import dowker_space.Statements.L0145a

namespace dowker_space
universe u

theorem L0145a : L0145a.Stmt.{u} := by
  intro X _
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  have hx' : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V.Countable := by
    by_contra h
    exact hx fun V hVo hxV hVc => h ⟨V, hVo, hxV, hVc⟩
  rcases hx' with ⟨V, hVo, hxV, hVc⟩
  exact ⟨V, fun y hyV hy => hy V hVo hyV hVc, hVo, hxV⟩

end dowker_space
