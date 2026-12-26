import dowker_space.Statements.L0170a

namespace dowker_space
universe u

theorem L0170a : L0170a.Stmt.{u} := by
  intro X _ _ s
  exact s.finite_toSet.isClosed

end dowker_space
