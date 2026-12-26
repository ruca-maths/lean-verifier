import dowker_space.Defs
import dowker_space.Statements.L0068a
import dowker_space.Lemmas.L0053a

namespace dowker_space

universe u

theorem L0068a.proof : L0068a.Stmt.{u} := by
  intro X _ _ F N hF_closed hF_anti hF_empty hFN_cp
  let G : ℕ → Set (F N) := fun k => ((↑) : F N → X) ⁻¹' F (N + k)
  have hG_closed : ∀ k, IsClosed (G k) := fun k => (hF_closed (N + k)).preimage continuous_subtype_val
  have hG_anti : Antitone G := fun a b hab x hx => hF_anti (Nat.add_le_add_left hab N) hx
  have hG_empty : (⋂ k, G k) = ∅ := by
    ext ⟨x, hxN⟩
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hmem : x ∈ ⋂ n, F n := Set.mem_iInter.mpr fun n => by
      by_cases h : n ≤ N
      · exact hF_anti h hxN
      · have hle : N ≤ n := Nat.le_of_not_le h
        have hEq : N + (n - N) = n := Nat.add_sub_of_le hle
        have hxk := hx (n - N)
        simpa [G, hEq] using hxk
    rw [hF_empty] at hmem
    exact hmem
  obtain ⟨U, hU_open, hGU, hU_empty⟩ := (L0053a.proof (F N)).mp hFN_cp G hG_closed hG_anti hG_empty
  have hsep : ∀ k : ℕ, ∃ V : Set X, IsOpen V ∧ F (N + k) ⊆ V ∧
      ∀ x : X, (hxN : x ∈ F N) → x ∈ closure V → (⟨x, hxN⟩ : F N) ∈ U k := by
    intro k
    obtain ⟨C, hC_closed, hC_eq⟩ := isClosed_induced_iff.mp (hU_open k).isClosed_compl
    have hdisj : Disjoint (F (N + k)) (C ∩ F N) := by
      rw [Set.disjoint_left]
      rintro x hxFk ⟨hxC, hxN⟩
      have h1 : (⟨x, hxN⟩ : F N) ∈ (U k)ᶜ := by
        rw [← hC_eq]
        exact hxC
      exact h1 (hGU k hxFk)
    obtain ⟨V, S, hV_open, hS_open, hFV, hCS, hVS⟩ :=
      normal_separation (hF_closed (N + k)) (hC_closed.inter (hF_closed N)) hdisj
    refine ⟨V, hV_open, hFV, fun x hxN hxcl => ?_⟩
    by_contra hnot
    have hxC : x ∈ C := by
      have : (⟨x, hxN⟩ : F N) ∈ ((↑) : F N → X) ⁻¹' C := by
        rw [hC_eq]
        exact hnot
      exact this
    have hxS : x ∈ S := hCS ⟨hxC, hxN⟩
    have hcl_sub : closure V ⊆ Sᶜ :=
      closure_minimal (Set.subset_compl_iff_disjoint_right.mpr hVS) hS_open.isClosed_compl
    exact hcl_sub hxcl hxS
  choose V hV_open hFV hV_cl using hsep
  let H : Set X := ⋂ k, closure (V k)
  have hH_closed : IsClosed H := isClosed_iInter fun k => isClosed_closure
  have hFH_disj : Disjoint (F N) H := by
    rw [Set.disjoint_left]
    intro x hxN hxH
    have hxU : (⟨x, hxN⟩ : F N) ∈ ⋂ k, closure (U k) := Set.mem_iInter.mpr fun k =>
      subset_closure (hV_cl k x hxN (Set.mem_iInter.mp hxH k))
    rw [hU_empty] at hxU
    exact hxU
  obtain ⟨A, B, hA_open, hB_open, hFA, hHB, hAB⟩ :=
    normal_separation (hF_closed N) hH_closed hFH_disj
  let W : ℕ → Set X := fun n =>
    if n < N then Set.univ else A ∩ ⋂ k ∈ Finset.range (n - N + 1), V k
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp [W]
    split_ifs
    · exact isOpen_univ
    · exact hA_open.inter (isOpen_biInter_finset fun k _ => hV_open k)
  · intro m n hmn
    dsimp [W]
    split_ifs with hm hn hn
    · exact Set.Subset.rfl
    · exact Set.subset_univ _
    · omega
    · rintro x ⟨hxA, hxV⟩
      refine ⟨hxA, Set.mem_iInter₂.mpr fun k hk => ?_⟩
      have hk' : k ∈ Finset.range (n - N + 1) :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega))
      exact Set.mem_iInter₂.mp hxV k hk'
  · intro n x hx
    dsimp [W]
    split_ifs with hn
    · trivial
    · refine ⟨hFA (hF_anti (Nat.le_of_not_lt hn) hx), Set.mem_iInter₂.mpr fun k hk => ?_⟩
      have hle : N + k ≤ n := by
        have := Finset.mem_range.mp hk
        omega
      exact hFV k (hF_anti hle hx)
  · ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxA : x ∈ closure A := by
      have hsub : W N ⊆ A := by
        dsimp [W]
        simp only [lt_self_iff_false, ↓reduceIte]
        exact Set.inter_subset_left
      exact closure_mono hsub (hx N)
    have hxH : x ∈ H := Set.mem_iInter.mpr fun k => by
      have hsub : W (N + k) ⊆ V k := by
        dsimp [W]
        have hnot : ¬ (N + k < N) := by omega
        simp only [hnot, ↓reduceIte]
        intro z hz
        exact Set.mem_iInter₂.mp hz.2 k (Finset.mem_range.mpr (by omega))
      exact closure_mono hsub (hx (N + k))
    have hclA_sub : closure A ⊆ Bᶜ :=
      closure_minimal (Set.subset_compl_iff_disjoint_right.mpr hAB) hB_open.isClosed_compl
    exact hclA_sub hxA (hHB hxH)

end dowker_space
