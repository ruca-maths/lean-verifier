import dowker_space.Statements.L0151b

namespace dowker_space
universe u

theorem L0151b : L0151b.Stmt.{u} := by
  intro X _ hX hP1 F U hF hU hFnc hsub
  have hc : (⋂ n, U n)ᶜ.Countable := by
    rw [Set.compl_iInter]
    exact Set.countable_iUnion (fun n => hP1 (F n) (U n) (hF n) (hU n) (hFnc n) (hsub n))
  refine Set.nonempty_iff_ne_empty.mpr ?_
  intro hempty
  rw [hempty, Set.compl_empty] at hc
  exact hX hc

end dowker_space
