import dowker_space.Statements.L0198a

namespace dowker_space
universe u

theorem L0198a : L0198a.Stmt.{u} := by
  intro I _ X S hanti hstrict
  let f : I → X := fun i => Classical.choose (hstrict i)
  have hf : ∀ i, f i ∈ S i ∧ ∀ j, i < j → f i ∉ S j := fun i => Classical.choose_spec (hstrict i)
  refine ⟨f, ?_⟩
  intro i j hEq
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hmem : f i ∈ S j := by
      rw [hEq]
      exact (hf j).1
    exact False.elim ((hf i).2 j hij hmem)
  · rfl
  · have hmem : f j ∈ S i := by
      rw [← hEq]
      exact (hf i).1
    exact False.elim ((hf j).2 i hji hmem)

end dowker_space
