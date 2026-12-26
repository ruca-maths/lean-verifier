import dowker_space.Statements.L0214c

namespace dowker_space
universe u

theorem L0214c : L0214c.Stmt.{u} := by
  intro X X_lim O K U hcov hO_lim hU_anti hU_empty
  ext x
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hxH
  have hx_cov : x ∈ X_lim ∪ ⋃ n, K n := by rw [hcov]; trivial
  rcases hx_cov with hxLim | hxK
  · have hmem : x ∈ ⋂ m, O m ∩ X_lim := Set.mem_iInter.mpr fun m => ⟨(hxH m).1, hxLim⟩
    rw [hO_lim] at hmem
    exact hmem
  · obtain ⟨n₀, hxn₀⟩ := Set.mem_iUnion.mp hxK
    have hnot_all : ¬ ∀ m, x ∈ U n₀ m := by
      intro hall
      have hmem : x ∈ ⋂ m, U n₀ m := Set.mem_iInter.mpr hall
      rw [hU_empty n₀] at hmem
      exact hmem
    push_neg at hnot_all
    obtain ⟨m₀, hxm₀⟩ := hnot_all
    let m : ℕ := max (n₀ + 1) m₀
    have hn₀_lt : n₀ < m := Nat.lt_of_succ_le (le_max_left (n₀ + 1) m₀)
    have hx_not_Um : x ∉ U n₀ m := fun h => hxm₀ (hU_anti n₀ m₀ m (le_max_right (n₀ + 1) m₀) h)
    exact (hxH m).2 (Set.mem_iUnion₂.mpr ⟨n₀, Finset.mem_range.mpr hn₀_lt, hxn₀, hx_not_Um⟩)

end dowker_space
