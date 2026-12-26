import dowker_space.Statements.L0224b

namespace dowker_space
universe u

theorem L0224b : L0224b.Stmt.{u} := by
  intro X _ Y K hY_closed hY_anti hY_empty hK_closed hKY
  rw [← closure_subset_iff_isClosed]
  intro x hxcl
  by_contra hxnot
  have hxY : x ∈ ⋂ m, Y m := by
    refine Set.mem_iInter.mpr fun m => ?_
    have hdecomp : (⋃ n, K n) ⊆ (⋃ n ∈ Finset.range m, K n) ∪ Y m := by
      intro y hy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      by_cases hnm : n < m
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hnm, hn⟩)
      · exact Or.inr (hY_anti m n (Nat.le_of_not_lt hnm) (hKY n hn))
    have hfin_closed : IsClosed (⋃ n ∈ Finset.range m, K n) :=
      (Finset.finite_toSet (Finset.range m)).isClosed_biUnion fun n _ => hK_closed n
    have hcl_sub : closure (⋃ n, K n) ⊆ (⋃ n ∈ Finset.range m, K n) ∪ Y m :=
      closure_minimal hdecomp (hfin_closed.union (hY_closed m))
    rcases hcl_sub hxcl with hfin | hyYm
    · obtain ⟨n, _, hyn⟩ := Set.mem_iUnion₂.mp hfin
      exact False.elim (hxnot (Set.mem_iUnion.mpr ⟨n, hyn⟩))
    · exact hyYm
  rw [hY_empty] at hxY
  exact hxY

end dowker_space
