import dowker_space.Statements.L0210a

namespace dowker_space
universe u

theorem L0210a : L0210a.Stmt.{u} := by
  intro X _ _ V K Y' hV hK hY' hKV hY'V hdisj
  rcases normal_separation hK hY' hdisj with ⟨U₁, U₂, hU₁, hU₂, hKU₁, hY'U₂, hUdisj⟩
  have hcl1 : closure U₁ ⊆ U₂ᶜ :=
    closure_minimal (Set.subset_compl_iff_disjoint_right.mpr hUdisj) hU₂.isClosed_compl
  have hdisj2 : Disjoint (closure U₁) Y' := by
    rw [Set.disjoint_left]
    intro x hx1 hxY'
    exact hcl1 hx1 (hY'U₂ hxY')
  rcases normal_separation isClosed_closure hY' hdisj2 with ⟨A₁, A₂, hA₁, hA₂, hclU₁A₁, hY'A₂, hAdisj⟩
  have hclA₂ : closure A₂ ⊆ A₁ᶜ :=
    closure_minimal (Set.subset_compl_iff_disjoint_right.mpr hAdisj.symm) hA₁.isClosed_compl
  refine ⟨U₁ ∩ V, A₂ ∩ V, hU₁.inter hV, hA₂.inter hV,
    Set.inter_subset_right, Set.inter_subset_right,
    Set.subset_inter hKU₁ hKV, Set.subset_inter hY'A₂ hY'V, ?_⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hxclU₁ : x ∈ closure U₁ := closure_mono Set.inter_subset_left hx1
  have hxclA₂ : x ∈ closure A₂ := closure_mono Set.inter_subset_left hx2
  exact hclA₂ hxclA₂ (hclU₁A₁ hxclU₁)

end dowker_space
