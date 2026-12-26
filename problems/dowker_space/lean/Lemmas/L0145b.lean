import dowker_space.Statements.L0145b

namespace dowker_space
universe u

theorem L0145b : L0145b.Stmt.{u} := by
  intro X _
  constructor
  · refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    rcases hx with ⟨V, hVo, hxV, hVc⟩
    exact ⟨V, fun y hyV => ⟨V, hVo, hyV, hVc⟩, hVo, hxV⟩
  · intro x hx
    rcases hx with ⟨V, hVo, hxV, hVc⟩
    exact ⟨V, hVo, hxV, hVc, fun y hyV => ⟨V, hVo, hyV, hVc⟩⟩

end dowker_space
