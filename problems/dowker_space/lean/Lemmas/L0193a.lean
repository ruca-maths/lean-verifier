import dowker_space.Statements.L0193a

namespace dowker_space
universe u

theorem L0193a : L0193a.Stmt.{u} := by
  intro X _ F hF hloc
  have hloc' : ∀ x : F, ∃ K : Set X, IsCompact K ∧ IsClopen K ∧ x.1 ∈ K :=
    fun x => hloc x.1 x.2
  let K : F → Set X := fun x => Classical.choose (hloc' x)
  have hK : ∀ x : F, IsCompact (K x) ∧ IsClopen (K x) ∧ x.1 ∈ K x :=
    fun x => Classical.choose_spec (hloc' x)
  have hcov : F ⊆ ⋃ x : F, K x := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hK ⟨x, hx⟩).2.2⟩
  rcases hF.elim_finite_subcover K (fun x => (hK x).2.1.isOpen) hcov with ⟨t, ht⟩
  refine ⟨⋃ x ∈ t, K x, ?_, ?_, ht⟩
  · exact t.isCompact_biUnion fun x _ => (hK x).1
  · refine ⟨?_, ?_⟩
    · exact isClosed_biUnion_finset fun x _ => (hK x).2.1.isClosed
    · exact isOpen_biUnion fun x _ => (hK x).2.1.isOpen

end dowker_space
