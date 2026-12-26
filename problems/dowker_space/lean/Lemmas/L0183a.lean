import dowker_space.Statements.L0183a

namespace dowker_space
universe u

theorem L0183a : L0183a.Stmt.{u} := by
  intro X _ hP1 E U hE hU hAE_nc hsub
  have hAE_closed : IsClosed (closure E \ E) := isClosed_closure.sdiff hE
  have hUc : Uᶜ.Countable := hP1 (closure E \ E) U hAE_closed hU hAE_nc hsub
  exact hUc.mono (fun x hx => hx.2)

end dowker_space
