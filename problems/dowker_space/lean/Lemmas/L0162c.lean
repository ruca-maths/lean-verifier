import dowker_space.Statements.L0162c

namespace dowker_space
universe u

theorem L0162c : L0162c.Stmt.{u} := by
  intro K _ _ F hclosed hanti hne
  by_contra hempty
  have hcover : (Set.univ : Set K) ⊆ ⋃ n, (F n)ᶜ := by
    intro x _
    by_contra hx
    apply hempty
    refine ⟨x, Set.mem_iInter.mpr fun n => ?_⟩
    by_contra hxn
    exact hx (Set.mem_iUnion.mpr ⟨n, hxn⟩)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun n => (F n)ᶜ)
    (fun n => (hclosed n).isOpen_compl) hcover
  obtain ⟨x, hx⟩ := hne (t.sup id)
  have hx' : x ∈ ⋃ n ∈ t, (F n)ᶜ := ht (Set.mem_univ x)
  obtain ⟨n, hnt, hxn⟩ := Set.mem_iUnion₂.mp hx'
  exact hxn (hanti (Finset.le_sup (f := id) hnt) hx)

end dowker_space
