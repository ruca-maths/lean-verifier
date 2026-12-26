import dowker_space.Statements.L0182a

namespace dowker_space
universe u

theorem L0182a : L0182a.Stmt.{u} := by
  intro X _ E hE
  exact isClosed_closure.sdiff hE

end dowker_space
