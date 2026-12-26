import dowker_space.Statements.L0149b

namespace dowker_space
universe u

theorem L0149b.proof : L0149b.Stmt.{u} := by
  intro X _ _ hloc K hK_closed hK_cnt
  let N : X → Set X := fun x => Classical.choose (hloc x)
  have hN : ∀ x : X, IsOpen (N x) ∧ x ∈ N x ∧ (N x).Countable :=
    fun x => Classical.choose_spec (hloc x)
  let U : Set X := ⋃ x ∈ K, N x
  have hU_open : IsOpen U := isOpen_biUnion fun x _ => (hN x).1
  have hU_cnt : U.Countable := hK_cnt.biUnion fun x _ => (hN x).2.2
  have hKU : K ⊆ U := fun x hx => Set.mem_biUnion hx (hN x).2.1
  have hdisj : Disjoint K Uᶜ := Set.disjoint_compl_right_iff_subset.mpr hKU
  obtain ⟨V, W, hV_open, hW_open, hKV, hUW, hVW⟩ :=
    normal_separation hK_closed hU_open.isClosed_compl hdisj
  have hV_sub_Wc : V ⊆ Wᶜ := Set.subset_compl_iff_disjoint_right.mpr hVW
  have hcl_sub_U : closure V ⊆ U :=
    (closure_minimal hV_sub_Wc hW_open.isClosed_compl).trans
      (Set.compl_subset_comm.mp hUW)
  exact ⟨V, hV_open, hKV, hU_cnt.mono hcl_sub_U⟩

end dowker_space
