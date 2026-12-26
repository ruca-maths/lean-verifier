import dowker_space.Statements.L0224c

namespace dowker_space
universe u

theorem L0224c : L0224c.Stmt.{u} := by
  intro X _ K W hW_open hKW hW_disj hU_closed x
  by_cases hxU : x ∈ ⋃ n, K n
  · obtain ⟨n₀, hxn₀⟩ := Set.mem_iUnion.mp hxU
    refine ⟨W n₀, (hW_open n₀).mem_nhds (hKW n₀ hxn₀), ?_⟩
    have hsub : {n : ℕ | (K n ∩ W n₀).Nonempty} ⊆ {n₀} := by
      intro n ⟨y, hyKn, hyWn₀⟩
      by_contra hne
      exact Set.disjoint_left.mp (hW_disj n n₀ hne) (hKW n hyKn) hyWn₀
    exact (Set.finite_singleton n₀).subset hsub
  · refine ⟨(⋃ n, K n)ᶜ, hU_closed.isOpen_compl.mem_nhds hxU, ?_⟩
    have hempty : {n : ℕ | (K n ∩ (⋃ m, K m)ᶜ).Nonempty} = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, hyKn, hyNot⟩
      exact hyNot (Set.mem_iUnion.mpr ⟨n, hyKn⟩)
    rw [hempty]
    exact Set.finite_empty

end dowker_space
