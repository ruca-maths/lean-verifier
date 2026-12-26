import dowker_space.Statements.L0209b

namespace dowker_space
universe u

theorem L0209b : L0209b.Stmt.{u} := by
  intro X _ _ F₀ F₁ P hF₀ hF₁ hF₀_nc hF₁_nc hdisj hP
  rcases normal_separation hF₀ hF₁ hdisj with ⟨U₀, U₁, hU₀, hU₁, hF₀U₀, hF₁U₁, hUdisj⟩
  have hcl_sub : closure U₀ ⊆ U₁ᶜ :=
    closure_minimal (Set.subset_compl_iff_disjoint_right.mpr hUdisj) hU₁.isClosed_compl
  have hunion : closure U₀ ∪ U₀ᶜ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hx : x ∈ U₀
    · exact Or.inl (subset_closure hx)
    · exact Or.inr hx
  rcases hP (closure U₀) U₀ᶜ isClosed_closure hU₀.isClosed_compl hunion with h1 | h2
  · refine ⟨F₁, closure U₀, hF₁, isClosed_closure, hF₁_nc, h1, ?_⟩
    rw [Set.disjoint_left]
    intro x hxF₁ hxcl
    exact hcl_sub hxcl (hF₁U₁ hxF₁)
  · refine ⟨F₀, U₀ᶜ, hF₀, hU₀.isClosed_compl, hF₀_nc, h2, ?_⟩
    rw [Set.disjoint_left]
    intro x hxF₀ hxU₀c
    exact hxU₀c (hF₀U₀ hxF₀)

end dowker_space
