import dowker_space.Statements.L0220c

namespace dowker_space
universe u

theorem L0220c : L0220c.Stmt.{u} := by
  intro X _ W m N k x hWk hxWk
  dsimp only
  intro hxcl
  rw [mem_closure_iff] at hxcl
  obtain ⟨y, hyW, hyG⟩ := hxcl (W k) hWk hxWk
  let n : ℕ := max N (max k (m k))
  have hk_le : k ≤ n := le_trans (le_max_left k (m k)) (le_max_right N (max k (m k)))
  have hmk_le : m k ≤ n := le_trans (le_max_right k (m k)) (le_max_right N (max k (m k)))
  have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
  apply hyG
  refine Set.mem_iUnion₂.mpr ⟨k, hk_mem, ?_⟩
  rw [if_pos hmk_le]
  exact subset_closure hyW

end dowker_space
