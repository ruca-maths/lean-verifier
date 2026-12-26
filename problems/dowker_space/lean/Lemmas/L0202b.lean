import dowker_space.Statements.L0202b

namespace dowker_space
universe u

theorem L0202b : L0202b.Stmt.{u} := by
  intro X K S hK_nc
  by_contra h
  push_neg at h
  rcases h with ⟨hI_cnt, hD_cnt⟩
  apply hK_nc
  have hunion : ((K ∩ ⋂ n, S n) ∪ ⋃ n, (K \ S n)).Countable :=
    hI_cnt.union (Set.countable_iUnion hD_cnt)
  apply hunion.mono
  intro x hxK
  by_cases hall : ∀ n, x ∈ S n
  · exact Or.inl ⟨hxK, Set.mem_iInter.mpr hall⟩
  · push_neg at hall
    rcases hall with ⟨n, hn⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨n, hxK, hn⟩)

end dowker_space
