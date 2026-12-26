import dowker_space.Defs
import dowker_space.Statements.L0059a
import dowker_space.Lemmas.L0053a

namespace dowker_space

universe u

theorem L0059a.proof : L0059a.Stmt.{u} := by
  intro X Y _ _ f hf_cont hf_closed hf_surj hf_comp
  rw [L0053a.proof X, L0053a.proof Y]
  constructor
  · intro hX F hF_closed hF_anti hF_empty
    have hpre_closed : ∀ n, IsClosed (f ⁻¹' F n) := fun n => (hF_closed n).preimage hf_cont
    have hpre_anti : Antitone (fun n => f ⁻¹' F n) := fun m n hmn x hx => hF_anti hmn hx
    have hpre_empty : (⋂ n, f ⁻¹' F n) = ∅ := by
      rw [← Set.preimage_iInter, hF_empty, Set.preimage_empty]
    obtain ⟨U, hU_open, hFU, hU_empty⟩ := hX (fun n => f ⁻¹' F n) hpre_closed hpre_anti hpre_empty
    let U' : ℕ → Set X := fun n => ⋂ i ∈ Finset.range (n + 1), U i
    have hU'_open : ∀ n, IsOpen (U' n) := fun n =>
      isOpen_biInter_finset fun i _ => hU_open i
    have hU'_anti : Antitone U' := by
      intro m n hmn x hx
      refine Set.mem_iInter₂.mpr fun i hi => ?_
      exact Set.mem_iInter₂.mp hx i
        (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.add_le_add_right hmn 1)))
    have hFU' : ∀ n, f ⁻¹' F n ⊆ U' n := by
      intro n x hx
      refine Set.mem_iInter₂.mpr fun i hi => ?_
      exact hFU i (hF_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hx)
    have hU'_empty : (⋂ n, closure (U' n)) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hx
      have : x ∈ ⋂ n, closure (U n) := Set.mem_iInter.mpr fun n =>
        closure_mono (fun z hz => Set.mem_iInter₂.mp hz n (Finset.mem_range.mpr (Nat.lt_succ_self n))) (hx n)
      rw [hU_empty] at this
      exact this
    let V : ℕ → Set Y := fun n => (f '' (U' n)ᶜ)ᶜ
    refine ⟨V, ?_, ?_, ?_⟩
    · intro n
      exact (hf_closed (U' n)ᶜ (hU'_open n).isClosed_compl).isOpen_compl
    · intro n y hy hmem
      obtain ⟨x, hxU', rfl⟩ := hmem
      exact hxU' (hFU' n hy)
    · ext y
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hy
      have hy_img : ∀ n, y ∈ f '' closure (U' n) := by
        intro n
        have hVsub : V n ⊆ f '' closure (U' n) := by
          intro z hz
          obtain ⟨x, rfl⟩ := hf_surj z
          have hxU' : x ∈ U' n := by
            by_contra hnot
            exact hz ⟨x, hnot, rfl⟩
          exact ⟨x, subset_closure hxU', rfl⟩
        exact closure_minimal hVsub (hf_closed (closure (U' n)) isClosed_closure) (hy n)
      have hfib_cov : f ⁻¹' {y} ⊆ ⋃ n, (closure (U' n))ᶜ := by
        intro x _
        rw [← Set.compl_iInter, hU'_empty, Set.compl_empty]
        trivial
      obtain ⟨s, hs⟩ := (hf_comp y).elim_finite_subcover (fun n => (closure (U' n))ᶜ)
        (fun n => isClosed_closure.isOpen_compl) hfib_cov
      let M : ℕ := s.sup id
      obtain ⟨x, hxcl, hfx⟩ := hy_img M
      have hx_mem : x ∈ ⋃ i ∈ s, (closure (U' i))ᶜ := hs hfx
      obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp hx_mem
      have hiM : i ≤ M := Finset.le_sup (f := id) his
      exact hxi (closure_mono (hU'_anti hiM) hxcl)
  · intro hY F hF_closed hF_anti hF_empty
    let K : ℕ → Set Y := fun n => f '' F n
    have hK_closed : ∀ n, IsClosed (K n) := fun n => hf_closed (F n) (hF_closed n)
    have hK_anti : Antitone K := fun m n hmn => Set.image_subset f (hF_anti hmn)
    have hK_empty : (⋂ n, K n) = ∅ := by
      ext y
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hy
      have hfib_cov : f ⁻¹' {y} ⊆ ⋃ n, (F n)ᶜ := by
        intro x _
        rw [← Set.compl_iInter, hF_empty, Set.compl_empty]
        trivial
      obtain ⟨s, hs⟩ := (hf_comp y).elim_finite_subcover (fun n => (F n)ᶜ)
        (fun n => (hF_closed n).isOpen_compl) hfib_cov
      let M : ℕ := s.sup id
      obtain ⟨x, hxFM, hfx⟩ := hy M
      have hx_mem : x ∈ ⋃ i ∈ s, (F i)ᶜ := hs hfx
      obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp hx_mem
      have hiM : i ≤ M := Finset.le_sup (f := id) his
      exact hxi (hF_anti hiM hxFM)
    obtain ⟨V, hV_open, hKV, hV_empty⟩ := hY K hK_closed hK_anti hK_empty
    refine ⟨fun n => f ⁻¹' V n, fun n => (hV_open n).preimage hf_cont, ?_, ?_⟩
    · intro n x hx
      exact hKV n ⟨x, hx, rfl⟩
    · ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hfx : f x ∈ ⋂ n, closure (V n) := Set.mem_iInter.mpr fun n =>
        closure_minimal (Set.preimage_mono subset_closure) (isClosed_closure.preimage hf_cont) (hx n)
      rw [hV_empty] at hfx
      exact hfx

end dowker_space
