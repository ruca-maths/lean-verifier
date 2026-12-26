import dowker_space.Statements.L0214a

namespace dowker_space
universe u

theorem L0214a : L0214a.Stmt.{u} := by
  intro X _ O K U hO hK hU m
  refine (hO m).sdiff ?_
  refine (Finset.finite_toSet (Finset.range m)).isClosed_biUnion ?_
  intro n _
  exact (hK n).sdiff (hU n m)

end dowker_space
