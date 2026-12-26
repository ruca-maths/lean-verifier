import dowker_space.Statements.L0213b

namespace dowker_space
universe u

theorem L0213b : L0213b.Stmt.{u} := by
  intro X _ K hK hcpK hcpKc U hU_open hU_cov
  have h1 : ∀ n, IsOpen ((Subtype.val : K → X) ⁻¹' U n) := fun n => (hU_open n).preimage continuous_subtype_val
  have hc1 : (⋃ n, (Subtype.val : K → X) ⁻¹' U n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hx : (x : X) ∈ ⋃ n, U n := by rw [hU_cov]; trivial
    exact Set.mem_iUnion.mp hx
  obtain ⟨ι₁, V₁, hV₁_open, hV₁_cov, hV₁_lf, hV₁_ref⟩ := hcpK _ h1 hc1
  have h2 : ∀ n, IsOpen ((Subtype.val : (Kᶜ : Set X) → X) ⁻¹' U n) := fun n => (hU_open n).preimage continuous_subtype_val
  have hc2 : (⋃ n, (Subtype.val : (Kᶜ : Set X) → X) ⁻¹' U n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hx : (x : X) ∈ ⋃ n, U n := by rw [hU_cov]; trivial
    exact Set.mem_iUnion.mp hx
  obtain ⟨ι₂, V₂, hV₂_open, hV₂_cov, hV₂_lf, hV₂_ref⟩ := hcpKc _ h2 hc2
  let W : ι₁ ⊕ ι₂ → Set X := Sum.elim (fun i => (Subtype.val : K → X) '' V₁ i) (fun j => (Subtype.val : (Kᶜ : Set X) → X) '' V₂ j)
  refine ⟨ι₁ ⊕ ι₂, W, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp (hV₁_open i)
      have heq : (Subtype.val : K → X) '' V₁ i = O ∩ K := by
        ext x
        constructor
        · rintro ⟨⟨y, hyK⟩, hyV, rfl⟩
          have hyO : y ∈ O := by rw [← hOV] at hyV; exact hyV
          exact ⟨hyO, hyK⟩
        · rintro ⟨hxO, hxK⟩
          refine ⟨⟨x, hxK⟩, ?_, rfl⟩
          rw [← hOV]; exact hxO
      rw [show W (Sum.inl i) = (Subtype.val : K → X) '' V₁ i from rfl, heq]
      exact hO.inter hK.isOpen
    · obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp (hV₂_open j)
      have heq : (Subtype.val : (Kᶜ : Set X) → X) '' V₂ j = O ∩ Kᶜ := by
        ext x
        constructor
        · rintro ⟨⟨y, hyK⟩, hyV, rfl⟩
          have hyO : y ∈ O := by rw [← hOV] at hyV; exact hyV
          exact ⟨hyO, hyK⟩
        · rintro ⟨hxO, hxK⟩
          refine ⟨⟨x, hxK⟩, ?_, rfl⟩
          rw [← hOV]; exact hxO
      rw [show W (Sum.inr j) = (Subtype.val : (Kᶜ : Set X) → X) '' V₂ j from rfl, heq]
      exact hO.inter hK.isClosed.isOpen_compl
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxK : x ∈ K
    · have hx1 : (⟨x, hxK⟩ : K) ∈ ⋃ i, V₁ i := by rw [hV₁_cov]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx1
      exact ⟨Sum.inl i, ⟨⟨x, hxK⟩, hi, rfl⟩⟩
    · have hx2 : (⟨x, hxK⟩ : (Kᶜ : Set X)) ∈ ⋃ j, V₂ j := by rw [hV₂_cov]; trivial
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx2
      exact ⟨Sum.inr j, ⟨⟨x, hxK⟩, hj, rfl⟩⟩
  · intro x
    by_cases hxK : x ∈ K
    · obtain ⟨t, ht_nhds, ht_fin⟩ := hV₁_lf ⟨x, hxK⟩
      obtain ⟨s, hs_sub, hs_open, hxs⟩ := mem_nhds_iff.mp ht_nhds
      obtain ⟨O, hO_open, hOs⟩ := isOpen_induced_iff.mp hs_open
      have hxOK : x ∈ O ∩ K := ⟨by rw [← hOs] at hxs; exact hxs, hxK⟩
      refine ⟨O ∩ K, (hO_open.inter hK.isOpen).mem_nhds hxOK, ?_⟩
      have hsub : {k : ι₁ ⊕ ι₂ | (W k ∩ (O ∩ K)).Nonempty} ⊆ Sum.inl '' {i : ι₁ | (V₁ i ∩ t).Nonempty} := by
        rintro (i | j) ⟨y, hyW, hyO, hyK⟩
        · rcases hyW with ⟨⟨z, hzK⟩, hzV, rfl⟩
          have hzt : (⟨z, hzK⟩ : K) ∈ t := hs_sub (by rw [← hOs]; exact hyO)
          exact ⟨i, ⟨⟨z, hzK⟩, hzV, hzt⟩, rfl⟩
        · rcases hyW with ⟨⟨z, hzKc⟩, _, rfl⟩
          exact False.elim (hzKc hyK)
      exact (ht_fin.image Sum.inl).subset hsub
    · obtain ⟨t, ht_nhds, ht_fin⟩ := hV₂_lf ⟨x, hxK⟩
      obtain ⟨s, hs_sub, hs_open, hxs⟩ := mem_nhds_iff.mp ht_nhds
      obtain ⟨O, hO_open, hOs⟩ := isOpen_induced_iff.mp hs_open
      have hxOK : x ∈ O ∩ Kᶜ := ⟨by rw [← hOs] at hxs; exact hxs, hxK⟩
      refine ⟨O ∩ Kᶜ, (hO_open.inter hK.isClosed.isOpen_compl).mem_nhds hxOK, ?_⟩
      have hsub : {k : ι₁ ⊕ ι₂ | (W k ∩ (O ∩ Kᶜ)).Nonempty} ⊆ Sum.inr '' {j : ι₂ | (V₂ j ∩ t).Nonempty} := by
        rintro (i | j) ⟨y, hyW, hyO, hyKc⟩
        · rcases hyW with ⟨⟨z, hzK⟩, _, rfl⟩
          exact False.elim (hyKc hzK)
        · rcases hyW with ⟨⟨z, hzKc⟩, hzV, rfl⟩
          have hzt : (⟨z, hzKc⟩ : (Kᶜ : Set X)) ∈ t := hs_sub (by rw [← hOs]; exact hyO)
          exact ⟨j, ⟨⟨z, hzKc⟩, hzV, hzt⟩, rfl⟩
      exact (ht_fin.image Sum.inr).subset hsub
  · rintro (i | j)
    · obtain ⟨n, hn⟩ := hV₁_ref i
      refine ⟨n, ?_⟩
      rintro y ⟨z, hz, rfl⟩
      exact hn hz
    · obtain ⟨n, hn⟩ := hV₂_ref j
      refine ⟨n, ?_⟩
      rintro y ⟨z, hz, rfl⟩
      exact hn hz

end dowker_space
