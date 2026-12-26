import dowker_space.Statements.L0151a

namespace dowker_space
universe u

theorem L0151a : L0151a.Stmt.{u} := by
  intro X _ hP1 F U hF hU hFnc hsub
  rw [Set.compl_iInter]
  exact Set.countable_iUnion (fun n => hP1 (F n) (U n) (hF n) (hU n) (hFnc n) (hsub n))

end dowker_space
