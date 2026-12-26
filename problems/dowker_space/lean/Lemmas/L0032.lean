import dowker_space.Defs
import dowker_space.Statements.L0032

namespace dowker_space

universe u

theorem L0032.proof : L0032.Stmt.{u} := by
  intro X _ _ F hF_closed hF_anti hF_inter hDowker N
  constructor
  · by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    apply hDowker
    refine ⟨fun n => if n < N then Set.univ else ∅, ?_, ?_, ?_⟩
    · intro n
      dsimp only
      split_ifs
      · exact isOpen_univ
      · exact isOpen_empty
    · intro n x hx
      by_cases h : n < N
      · simp [h]
      · have hxN : x ∈ F N := hF_anti (Nat.le_of_not_lt h) hx
        rw [h_empty] at hxN
        exact False.elim hxN
    · ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨N, by simp⟩
  · by_contra h
    push_neg at h
    obtain ⟨hCP, G, hG_open, hFN_eq⟩ := h
    let W : ℕ → Set (F N) := fun k => ((Subtype.val : F N → X) ⁻¹' F (N + k))ᶜ
    have hW_open : ∀ k, IsOpen (W k) := fun k =>
      ((hF_closed (N + k)).preimage continuous_subtype_val).isOpen_compl
    have hW_cover : (⋃ k, W k) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, W, Set.mem_compl_iff, Set.mem_preimage]
      by_contra hx
      push_neg at hx
      have hx_inter : (x : X) ∈ ⋂ n, F n := by
        refine Set.mem_iInter.mpr fun n => ?_
        by_cases hle : N ≤ n
        · rw [← Nat.add_sub_of_le hle]
          exact hx (n - N)
        · exact hF_anti (Nat.le_of_not_le hle) x.property
      rw [hF_inter] at hx_inter
      exact hx_inter
    obtain ⟨ι, V, hV_open, hV_cover, hV_lf, hV_ref⟩ :=
      hCP W hW_open hW_cover
    choose k hk using hV_ref
    let U_sub : ℕ → Set (F N) := fun m => ⋃ (i : ι) (_ : m < k i), V i
    have hU_sub_open : ∀ m, IsOpen (U_sub m) := fun m =>
      isOpen_iUnion fun i => isOpen_iUnion fun _ => hV_open i
    have hU_sub_sup : ∀ m, (Subtype.val : F N → X) ⁻¹' F (N + m) ⊆ U_sub m := by
      intro m x hx
      have hxc : x ∈ ⋃ i, V i := by rw [hV_cover]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxc
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨?_, hi⟩⟩
      by_contra hlt
      have hle : k i ≤ m := Nat.le_of_not_lt hlt
      exact hk i hi (hF_anti (Nat.add_le_add_left hle N) hx)
    have hU_sub_inter : (⋂ m, U_sub m) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨t, ht_nhds, ht_fin⟩ := hV_lf x
      have hx_mem_t : x ∈ t := mem_of_mem_nhds ht_nhds
      have hS_fin : {i : ι | x ∈ V i}.Finite :=
        ht_fin.subset fun i hi => ⟨x, hi, hx_mem_t⟩
      refine ⟨hS_fin.toFinset.sup k, ?_⟩
      intro hxU
      obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.mp hxU
      obtain ⟨h_lt, hiV⟩ := Set.mem_iUnion.mp hi_mem
      have hi_fin : i ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr hiV
      exact absurd h_lt (Nat.not_lt.mpr (Finset.le_sup (f := k) hi_fin))
    have hO_ex : ∀ m, ∃ O : Set X, IsOpen O ∧ (Subtype.val : F N → X) ⁻¹' O = U_sub m :=
      fun m => isOpen_induced_iff.mp (hU_sub_open m)
    choose O hO_open hO_eq using hO_ex
    apply hDowker
    refine ⟨fun n => if n < N then Set.univ else O (n - N) ∩ G (n - N), ?_, ?_, ?_⟩
    · intro n
      dsimp only
      split_ifs
      · exact isOpen_univ
      · exact (hO_open (n - N)).inter (hG_open (n - N))
    · intro n x hx
      by_cases hlt : n < N
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, Set.mem_inter_iff]
        have hle : N ≤ n := Nat.le_of_not_lt hlt
        have hxFN : x ∈ F N := hF_anti hle hx
        constructor
        · have hx_sub : (⟨x, hxFN⟩ : F N) ∈ (Subtype.val : F N → X) ⁻¹' F (N + (n - N)) := by
            show x ∈ F (N + (n - N))
            rwa [Nat.add_sub_of_le hle]
          have hx_Usub : (⟨x, hxFN⟩ : F N) ∈ U_sub (n - N) := hU_sub_sup (n - N) hx_sub
          rw [← hO_eq (n - N)] at hx_Usub
          exact hx_Usub
        · rw [hFN_eq] at hxFN
          exact Set.mem_iInter.mp hxFN (n - N)
    · ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have hG_all : ∀ k, x ∈ G k := by
        intro k
        have hk_mem := hmem (N + k)
        have hnot_lt : ¬ N + k < N := by omega
        simp only [hnot_lt, ↓reduceIte, Nat.add_sub_cancel_left, Set.mem_inter_iff] at hk_mem
        exact hk_mem.2
      have hxFN : x ∈ F N := by
        rw [hFN_eq]
        exact Set.mem_iInter.mpr hG_all
      have hO_all : (⟨x, hxFN⟩ : F N) ∈ ⋂ m, U_sub m := by
        refine Set.mem_iInter.mpr fun m => ?_
        rw [← hO_eq m]
        have hm_mem := hmem (N + m)
        have hnot_lt : ¬ N + m < N := by omega
        simp only [hnot_lt, ↓reduceIte, Nat.add_sub_cancel_left, Set.mem_inter_iff] at hm_mem
        exact hm_mem.1
      rw [hU_sub_inter] at hO_all
      exact hO_all

end dowker_space
