import dowker_space.Statements.L0059b1

namespace dowker_space

universe u

theorem L0059b1.proof : L0059b1.Stmt.{u} := by
  intro X Y _ _ f hf_cont hf_closed _hf_surj hcomp hCP
  intro U hU_open hU_cover
  let W : ℕ → Set X := fun m => ⋃ (n : ℕ) (_ : n ≤ m), U n
  have hW_open : ∀ m, IsOpen (W m) := fun m =>
    isOpen_iUnion fun n => isOpen_iUnion fun _ => hU_open n
  let O : ℕ → Set Y := fun m => (f '' (W m)ᶜ)ᶜ
  have hO_open : ∀ m, IsOpen (O m) := fun m =>
    (hf_closed (W m)ᶜ (hW_open m).isClosed_compl).isOpen_compl
  have hO_cover : (⋃ m, O m) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun y => ?_
    have hsub : f ⁻¹' {y} ⊆ ⋃ n, U n := by
      rw [hU_cover]
      exact Set.subset_univ _
    obtain ⟨s, hs⟩ := (hcomp y).elim_finite_subcover U hU_open hsub
    refine Set.mem_iUnion.mpr ⟨s.sup id, ?_⟩
    intro hy
    obtain ⟨x, hxW, hxy⟩ := hy
    obtain ⟨n, hns, hxn⟩ := Set.mem_iUnion₂.mp (hs hxy)
    exact hxW (Set.mem_iUnion₂.mpr ⟨n, Finset.le_sup (f := id) hns, hxn⟩)
  obtain ⟨ιY, V, hV_open, hV_cover, hV_lf, hV_ref⟩ := hCP O hO_open hO_cover
  choose m hm using hV_ref
  let ιX : Type u := Σ i : ιY, Fin (m i + 1)
  let R : ιX → Set X := fun p => f ⁻¹' V p.1 ∩ U p.2.val
  refine ⟨ιX, R, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ((hV_open p.1).preimage hf_cont).inter (hU_open p.2.val)
  · refine Set.eq_univ_iff_forall.mpr fun x => ?_
    have hxV : f x ∈ ⋃ i, V i := by
      rw [hV_cover]
      exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxV
    have hiO : f x ∈ O (m i) := hm i hi
    have hxW : x ∈ W (m i) := by
      by_contra hnotW
      exact hiO ⟨x, hnotW, rfl⟩
    obtain ⟨n, hnm, hxn⟩ := Set.mem_iUnion₂.mp hxW
    exact Set.mem_iUnion.mpr ⟨⟨i, ⟨n, Nat.lt_succ_of_le hnm⟩⟩, ⟨hi, hxn⟩⟩
  · intro x
    obtain ⟨t, ht, hfin⟩ := hV_lf (f x)
    refine ⟨f ⁻¹' t, hf_cont.continuousAt.preimage_mem_nhds ht, ?_⟩
    have hT_fin :
        (⋃ i ∈ {i : ιY | (V i ∩ t).Nonempty},
          Set.range (fun k : Fin (m i + 1) => (⟨i, k⟩ : ιX))).Finite :=
      hfin.biUnion fun i _ => Set.finite_range _
    refine hT_fin.subset ?_
    intro p hp
    obtain ⟨y, ⟨hyV, _⟩, hyt⟩ := hp
    exact Set.mem_iUnion₂.mpr ⟨p.1, ⟨f y, hyV, hyt⟩, ⟨p.2, rfl⟩⟩
  · intro p
    exact ⟨p.2.val, Set.inter_subset_right⟩

end dowker_space
