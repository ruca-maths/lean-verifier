import dowker_space.Statements.L0220b

namespace dowker_space
universe u

theorem L0220b : L0220b.Stmt.{u} := by
  intro X _ F W m hF_anti hdisj
  dsimp only
  constructor
  · intro n
    rw [isOpen_compl_iff]
    refine (Finset.finite_toSet (Finset.range (n + 1))).isClosed_biUnion ?_
    intro k _
    split_ifs
    · exact isClosed_closure
    · exact isClosed_empty
  · intro n y hyFn hyU
    obtain ⟨k, _, hyk⟩ := Set.mem_iUnion₂.mp hyU
    by_cases hmk : m k ≤ n
    · rw [if_pos hmk] at hyk
      exact Set.disjoint_left.mp (hdisj k) hyk (hF_anti (m k) n hmk hyFn)
    · rw [if_neg hmk] at hyk
      exact hyk

end dowker_space
