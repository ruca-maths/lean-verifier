import dowker_space.Defs
import dowker_space.Statements.L0077a
import dowker_space.Lemmas.L0053a

namespace dowker_space

universe u

theorem L0077a.proof : L0077a.Stmt.{u} := by
  intro X _ _ F hF_closed hF_cp hcomp_cp
  rw [L0053a.proof X]
  intro E hE_closed hE_anti hE_empty
  let EF : ℕ → Set F := fun n => ((↑) : F → X) ⁻¹' E n
  have hEF_closed : ∀ n, IsClosed (EF n) := fun n => (hE_closed n).preimage continuous_subtype_val
  have hEF_anti : Antitone EF := fun m n hmn x hx => hE_anti hmn hx
  have hEF_empty : (⋂ n, EF n) = ∅ := by
    rw [← Set.preimage_iInter, hE_empty, Set.preimage_empty]
  obtain ⟨W, hW_open, hEFW, hW_empty⟩ :=
    (L0053a.proof F).mp hF_cp EF hEF_closed hEF_anti hEF_empty
  have hsepF : ∀ n : ℕ, ∃ G : Set X, IsOpen G ∧ E n ⊆ G ∧
      ∀ x : X, (hxF : x ∈ F) → x ∈ closure G → (⟨x, hxF⟩ : F) ∈ W n := by
    intro n
    obtain ⟨C, hC_closed, hC_eq⟩ := isClosed_induced_iff.mp (hW_open n).isClosed_compl
    have hdisj : Disjoint (E n) (C ∩ F) := by
      rw [Set.disjoint_left]
      rintro x hxE ⟨hxC, hxF⟩
      have h1 : (⟨x, hxF⟩ : F) ∈ (W n)ᶜ := by
        rw [← hC_eq]
        exact hxC
      exact h1 (hEFW n hxE)
    obtain ⟨G, S, hG_open, hS_open, hEG, hCS, hGS⟩ :=
      normal_separation (hE_closed n) (hC_closed.inter hF_closed) hdisj
    refine ⟨G, hG_open, hEG, fun x hxF hxcl => ?_⟩
    by_contra hnot
    have hxC : x ∈ C := by
      have : (⟨x, hxF⟩ : F) ∈ ((↑) : F → X) ⁻¹' C := by
        rw [hC_eq]
        exact hnot
      exact this
    have hxS : x ∈ S := hCS ⟨hxC, hxF⟩
    have hcl_sub : closure G ⊆ Sᶜ :=
      closure_minimal (Set.subset_compl_iff_disjoint_right.mpr hGS) hS_open.isClosed_compl
    exact hcl_sub hxcl hxS
  choose G hG_open hEG hG_cl using hsepF
  let K : Set X := ⋂ n, closure (G n)
  have hK_closed : IsClosed K := isClosed_iInter fun n => isClosed_closure
  have hKF : K ⊆ Fᶜ := by
    intro x hxK hxF
    have hxW : (⟨x, hxF⟩ : F) ∈ ⋂ n, closure (W n) := Set.mem_iInter.mpr fun n =>
      subset_closure (hG_cl n x hxF (Set.mem_iInter.mp hxK n))
    rw [hW_empty] at hxW
    exact hxW
  have hK_cp : CountablyParacompactSpace K := hcomp_cp K hK_closed hKF
  let EK : ℕ → Set K := fun n => ((↑) : K → X) ⁻¹' E n
  have hEK_closed : ∀ n, IsClosed (EK n) := fun n => (hE_closed n).preimage continuous_subtype_val
  have hEK_anti : Antitone EK := fun m n hmn x hx => hE_anti hmn hx
  have hEK_empty : (⋂ n, EK n) = ∅ := by
    rw [← Set.preimage_iInter, hE_empty, Set.preimage_empty]
  obtain ⟨H, hH_open, hEKH, hH_empty⟩ :=
    (L0053a.proof K).mp hK_cp EK hEK_closed hEK_anti hEK_empty
  have hsepK : ∀ n : ℕ, ∃ U : Set X, IsOpen U ∧ E n ⊆ U ∧
      ∀ x : X, (hxK : x ∈ K) → x ∈ closure U → (⟨x, hxK⟩ : K) ∈ H n := by
    intro n
    obtain ⟨D, hD_closed, hD_eq⟩ := isClosed_induced_iff.mp (hH_open n).isClosed_compl
    have hdisj : Disjoint (E n) (D ∩ K) := by
      rw [Set.disjoint_left]
      rintro x hxE ⟨hxD, hxK⟩
      have h1 : (⟨x, hxK⟩ : K) ∈ (H n)ᶜ := by
        rw [← hD_eq]
        exact hxD
      exact h1 (hEKH n hxE)
    obtain ⟨U, T, hU_open, hT_open, hEU, hDT, hUT⟩ :=
      normal_separation (hE_closed n) (hD_closed.inter hK_closed) hdisj
    refine ⟨U, hU_open, hEU, fun x hxK hxcl => ?_⟩
    by_contra hnot
    have hxD : x ∈ D := by
      have : (⟨x, hxK⟩ : K) ∈ ((↑) : K → X) ⁻¹' D := by
        rw [hD_eq]
        exact hnot
      exact this
    have hxT : x ∈ T := hDT ⟨hxD, hxK⟩
    have hcl_sub : closure U ⊆ Tᶜ :=
      closure_minimal (Set.subset_compl_iff_disjoint_right.mpr hUT) hT_open.isClosed_compl
    exact hcl_sub hxcl hxT
  choose U hU_open hEU hU_cl using hsepK
  refine ⟨fun n => G n ∩ U n, fun n => (hG_open n).inter (hU_open n),
    fun n x hx => ⟨hEG n hx, hEU n hx⟩, ?_⟩
  ext x
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hxK : x ∈ K := Set.mem_iInter.mpr fun n =>
    closure_mono Set.inter_subset_left (hx n)
  have hxH : (⟨x, hxK⟩ : K) ∈ ⋂ n, closure (H n) := Set.mem_iInter.mpr fun n =>
    subset_closure (hU_cl n x hxK (closure_mono Set.inter_subset_right (hx n)))
  rw [hH_empty] at hxH
  exact hxH

end dowker_space
