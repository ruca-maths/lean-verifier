import dowker_space.Statements.L0216a

namespace dowker_space
universe u

theorem L0216a : L0216a.Stmt.{u} := by
  intro X _ K S hK
  apply Set.Subset.antisymm
  · intro x ⟨hxcl, hxK⟩
    rw [mem_closure_iff] at hxcl ⊢
    intro U hU hxU
    obtain ⟨y, ⟨hyU, hyK⟩, hyS⟩ := hxcl (U ∩ K) (hU.inter hK.isOpen) ⟨hxU, hxK⟩
    exact ⟨y, hyU, hyS, hyK⟩
  · intro x hx
    exact ⟨closure_mono Set.inter_subset_left hx, (closure_minimal Set.inter_subset_right hK.isClosed) hx⟩

end dowker_space
