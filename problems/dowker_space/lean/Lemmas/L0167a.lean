import dowker_space.Statements.L0167a

namespace dowker_space
universe u

theorem L0167a : L0167a.Stmt.{u} := by
  intro X _ _ U A B G hU hAU hBU _ _ _ hG hF
  have h1 : IsClosed (closure A \ G) := isClosed_closure.inter hG.isClosed_compl
  have h2 : IsClosed (closure B \ G) := isClosed_closure.inter hG.isClosed_compl
  have hd : Disjoint (closure A \ G) (closure B \ G) := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact hxA.2 (hF ⟨hxA.1, hxB.1⟩)
  rcases normal_separation h1 h2 hd with ⟨V₀, W₀, hV₀, hW₀, hAV₀, hBW₀, hdisj⟩
  exact ⟨V₀ ∩ U, W₀ ∩ U, hV₀.inter hU, hW₀.inter hU,
    Set.inter_subset_right, Set.inter_subset_right,
    fun x hx => ⟨hAV₀ ⟨subset_closure hx.1, hx.2⟩, hAU hx.1⟩,
    fun x hx => ⟨hBW₀ ⟨subset_closure hx.1, hx.2⟩, hBU hx.1⟩,
    hdisj.mono Set.inter_subset_left Set.inter_subset_left⟩

end dowker_space
