import dowker_space.Statements.L0165a

namespace dowker_space
universe u

theorem L0165a : L0165a.Stmt.{u} := by
  intro X _ Y _ hω1 D _ hD_closed hD_disc
  exact hω1 D hD_closed hD_disc

end dowker_space
