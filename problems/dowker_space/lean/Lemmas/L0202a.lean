import dowker_space.Statements.L0202a

namespace dowker_space
universe u

theorem L0202a : L0202a.Stmt.{u} := by
  intro X _ K S hK hS_closed hS_dec hne
  exact hK S hS_closed hS_dec hne

end dowker_space
