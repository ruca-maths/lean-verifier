import dowker_space.Statements.L0195a

namespace dowker_space
universe u

theorem L0195a : L0195a.Stmt.{u} := by
  intro X _ S F W O hwit hW hO hFS hFO hOS hWS_empty
  have hcov : ∀ n, F n ⊆ W n ∪ O n := by
    intro n x hx
    by_cases hxW : x ∈ W n
    · exact Or.inl hxW
    · exact Or.inr (hFO n ⟨hx, hxW⟩)
  refine ⟨hwit (fun n => W n ∪ O n) (fun n => (hW n).union (hO n)) hcov, ?_⟩
  rw [Set.disjoint_left]
  intro x hxI hxS
  have hxWS : x ∈ ⋂ n, W n ∩ S := by
    rw [Set.mem_iInter]
    intro n
    rcases Set.mem_iInter.mp hxI n with hxW | hxO
    · exact ⟨hxW, hxS⟩
    · exact False.elim (hOS n hxO hxS)
  rw [hWS_empty] at hxWS
  exact hxWS

end dowker_space
