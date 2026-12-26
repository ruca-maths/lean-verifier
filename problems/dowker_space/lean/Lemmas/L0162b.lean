import dowker_space.Statements.L0162b

namespace dowker_space
universe u

theorem L0162b : L0162b.Stmt.{u} := by
  intro X Y _ _ _ f hf A x a W hx hxA haA hW hfa huniq hfx
  let U : Set X := f ⁻¹' W ∩ ({a} : Set X)ᶜ
  have hUopen : IsOpen U := (hW.preimage hf).inter isClosed_singleton.isOpen_compl
  have hxU : x ∈ U := by
    refine ⟨?_, ?_⟩
    · show f x ∈ W
      rw [hfx]
      exact hfa
    · intro hxa
      rw [Set.mem_singleton_iff] at hxa
      rw [hxa] at hxA
      exact hxA haA
  obtain ⟨b, hbU, hbA⟩ := mem_closure_iff.mp hx U hUopen hxU
  have hba : b = a := huniq b hbA hbU.1
  exact hbU.2 (Set.mem_singleton_iff.mpr hba)

end dowker_space
