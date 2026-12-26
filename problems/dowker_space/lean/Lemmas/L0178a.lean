import dowker_space.Statements.L0178a

namespace dowker_space
universe u

theorem L0178a : L0178a.Stmt.{u} := by
  intro X Y _ _ f hf_closed hf_fib hY_cc F hF_closed hF_dec hF_ne
  have hE_closed : ∀ n, IsClosed (f '' F n) := fun n => hf_closed (F n) (hF_closed n)
  have hE_dec : ∀ n, f '' F (n + 1) ⊆ f '' F n := fun n => Set.image_subset f (hF_dec n)
  have hE_ne : ∀ n, (f '' F n).Nonempty := fun n => (hF_ne n).image f
  rcases hY_cc (fun n => f '' F n) hE_closed hE_dec hE_ne with ⟨y, hy⟩
  have hfib_ne : ∀ n, (f ⁻¹' {y} ∩ F n).Nonempty := by
    intro n
    rcases Set.mem_iInter.mp hy n with ⟨x, hxF, rfl⟩
    exact ⟨x, rfl, hxF⟩
  have hF_anti : Antitone F := antitone_nat_of_succ_le hF_dec
  have hfin : ∀ t : Finset ℕ, (f ⁻¹' {y} ∩ ⋂ i ∈ t, F i).Nonempty := by
    intro t
    by_cases ht : t.Nonempty
    · let m := t.max' ht
      rcases hfib_ne m with ⟨x, hxf, hxm⟩
      refine ⟨x, hxf, Set.mem_iInter₂.mpr fun i hi => ?_⟩
      exact hF_anti (t.le_max' i hi) hxm
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      rcases hfib_ne 0 with ⟨x, hxf, _⟩
      exact ⟨x, hxf, by simp⟩
  rcases (hf_fib y).inter_iInter_nonempty F hF_closed hfin with ⟨x, _, hxI⟩
  exact ⟨x, hxI⟩

end dowker_space
