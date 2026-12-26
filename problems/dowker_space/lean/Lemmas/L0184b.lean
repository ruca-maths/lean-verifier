import dowker_space.Statements.L0184b

namespace dowker_space
universe u

theorem L0184b : L0184b.Stmt.{u} := by
  intro X _ hP1 D hD_closed D₁ D₂ h1 h2 hdisj
  exact hP1 D₁ D₂ (hD_closed D₁ h1) (hD_closed D₂ h2) hdisj

end dowker_space
