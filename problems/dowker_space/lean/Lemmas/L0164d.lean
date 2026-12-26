import dowker_space.Statements.L0164d

namespace dowker_space
universe u

theorem L0164d : L0164d.Stmt.{u} := by
  intro X _ W hX_dowker hW_clopen hW_cp
  haveI : T1Space X := hX_dowker.1.toT1Space
  haveI : NormalSpace X := hX_dowker.1.toNormalSpace
  have hWc_closed : IsClosed (Wᶜ : Set X) := hW_clopen.isOpen.isClosed_compl
  haveI : NormalSpace (Wᶜ : Set X) := by
    refine ⟨fun s t hs ht hst => ?_⟩
    have hs' : IsClosed (Subtype.val '' s) := hWc_closed.isClosedMap_subtypeVal s hs
    have ht' : IsClosed (Subtype.val '' t) := hWc_closed.isClosedMap_subtypeVal t ht
    have hst' : Disjoint (Subtype.val '' s) (Subtype.val '' t) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact Set.disjoint_left.mp hst hx (by rw [Subtype.ext hyx]; exact hy)
    rcases normal_separation hs' ht' hst' with ⟨u, v, hu, hv, hsu, htv, huv⟩
    refine ⟨Subtype.val ⁻¹' u, Subtype.val ⁻¹' v,
      hu.preimage continuous_subtype_val, hv.preimage continuous_subtype_val,
      ?_, ?_, huv.preimage Subtype.val⟩
    · intro x hx
      exact hsu ⟨x, hx, rfl⟩
    · intro x hx
      exact htv ⟨x, hx, rfl⟩
  have hWc_t4 : T4Space (Wᶜ : Set X) :=
    { toT1Space := inferInstance
      toNormalSpace := inferInstance }
  refine ⟨hWc_t4, ?_⟩
  intro hWc_cp
  apply hX_dowker.2
  intro V hV_open hV_cover
  let VW : ℕ → Set W := fun n => Subtype.val ⁻¹' (V n)
  let VWc : ℕ → Set (Wᶜ : Set X) := fun n => Subtype.val ⁻¹' (V n)
  have hVW_open : ∀ n, IsOpen (VW n) := fun n => (hV_open n).preimage continuous_subtype_val
  have hVWc_open : ∀ n, IsOpen (VWc n) := fun n => (hV_open n).preimage continuous_subtype_val
  have hVW_cover : (⋃ n, VW n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, VW, Set.mem_preimage]
    have hx : x.1 ∈ (⋃ n, V n) := by
      rw [hV_cover]
      trivial
    exact Set.mem_iUnion.mp hx
  have hVWc_cover : (⋃ n, VWc n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, VWc, Set.mem_preimage]
    have hx : x.1 ∈ (⋃ n, V n) := by
      rw [hV_cover]
      trivial
    exact Set.mem_iUnion.mp hx
  rcases hW_cp VW hVW_open hVW_cover with ⟨βW, U1, hU1_open, hU1_cover, hU1_lf, hU1_ref⟩
  rcases hWc_cp VWc hVWc_open hVWc_cover with ⟨βWc, U2, hU2_open, hU2_cover, hU2_lf, hU2_ref⟩
  have hdisj : Disjoint W Wᶜ := disjoint_compl_right
  have hunion : W ∪ Wᶜ = Set.univ := Set.union_compl_self W
  let U : βW ⊕ βWc → Set X := fun
    | Sum.inl a => Subtype.val '' U1 a
    | Sum.inr b => Subtype.val '' U2 b
  refine ⟨βW ⊕ βWc, U, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | inl a => exact hW_clopen.isOpen.isOpenMap_subtypeVal (U1 a) (hU1_open a)
    | inr b => exact hW_clopen.compl.isOpen.isOpenMap_subtypeVal (U2 b) (hU2_open b)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ W ∪ Wᶜ := by
      rw [hunion]
      trivial
    rcases hx with hxW | hxWc
    · have hmem : (⟨x, hxW⟩ : W) ∈ (⋃ a, U1 a) := by
        rw [hU1_cover]
        trivial
      rcases Set.mem_iUnion.mp hmem with ⟨a, ha⟩
      exact ⟨Sum.inl a, ⟨⟨x, hxW⟩, ha, rfl⟩⟩
    · have hmem : (⟨x, hxWc⟩ : (Wᶜ : Set X)) ∈ (⋃ b, U2 b) := by
        rw [hU2_cover]
        trivial
      rcases Set.mem_iUnion.mp hmem with ⟨b, hb⟩
      exact ⟨Sum.inr b, ⟨⟨x, hxWc⟩, hb, rfl⟩⟩
  · intro x
    have hx : x ∈ W ∪ Wᶜ := by
      rw [hunion]
      trivial
    rcases hx with hxW | hxWc
    · rcases hU1_lf ⟨x, hxW⟩ with ⟨t, ht_nhds, ht_fin⟩
      refine ⟨Subtype.val '' t,
        hW_clopen.isOpen.isOpenMap_subtypeVal.image_mem_nhds ht_nhds, ?_⟩
      refine (ht_fin.image Sum.inl).subset ?_
      intro i hi
      cases i with
      | inl a =>
        rcases hi with ⟨y, ⟨y1, hy1, rfl⟩, ⟨y2, hy2, hy21⟩⟩
        have heq : y1 = y2 := Subtype.ext hy21.symm
        refine ⟨a, ⟨y1, hy1, ?_⟩, rfl⟩
        rw [heq]
        exact hy2
      | inr b =>
        rcases hi with ⟨y, ⟨y1, _, rfl⟩, ⟨y2, _, hy21⟩⟩
        have hyW : y1.1 ∈ W := by
          rw [← hy21]
          exact y2.2
        exact False.elim (Set.disjoint_left.mp hdisj hyW y1.2)
    · rcases hU2_lf ⟨x, hxWc⟩ with ⟨t, ht_nhds, ht_fin⟩
      refine ⟨Subtype.val '' t,
        hW_clopen.compl.isOpen.isOpenMap_subtypeVal.image_mem_nhds ht_nhds, ?_⟩
      refine (ht_fin.image Sum.inr).subset ?_
      intro i hi
      cases i with
      | inl a =>
        rcases hi with ⟨y, ⟨y1, _, rfl⟩, ⟨y2, _, hy21⟩⟩
        have hyWc : y1.1 ∈ Wᶜ := by
          rw [← hy21]
          exact y2.2
        exact False.elim (Set.disjoint_left.mp hdisj y1.2 hyWc)
      | inr b =>
        rcases hi with ⟨y, ⟨y1, hy1, rfl⟩, ⟨y2, hy2, hy21⟩⟩
        have heq : y1 = y2 := Subtype.ext hy21.symm
        refine ⟨b, ⟨y1, hy1, ?_⟩, rfl⟩
        rw [heq]
        exact hy2
  · intro i
    cases i with
    | inl a =>
      rcases hU1_ref a with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rintro x ⟨y, hy, rfl⟩
      exact hn hy
    | inr b =>
      rcases hU2_ref b with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rintro x ⟨y, hy, rfl⟩
      exact hn hy

end dowker_space
