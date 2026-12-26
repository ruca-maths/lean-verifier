import dowker_space.Statements.L0166a

namespace dowker_space
universe u

theorem L0166a : L0166a.Stmt.{u} := by
  intro X _ _ hloc x U hU hxU
  rcases hloc x with ⟨V, hV_open, hxV, hV_cnt⟩
  have hUV_nhds : U ∩ V ∈ nhds x := (hU.inter hV_open).mem_nhds ⟨hxU, hxV⟩
  rcases (closed_nhds_basis x).mem_iff.mp hUV_nhds with ⟨F, ⟨hF_nhds, hF_closed⟩, hF_sub⟩
  exact ⟨F, hF_closed, hV_cnt.mono (hF_sub.trans Set.inter_subset_right), hF_nhds,
    hF_sub.trans Set.inter_subset_left⟩

end dowker_space
