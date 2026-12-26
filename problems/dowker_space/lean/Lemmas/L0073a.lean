import dowker_space.Defs
import dowker_space.Statements.L0073a
import dowker_space.Lemmas.L0053a

namespace dowker_space

universe u

theorem L0073a.proof : L0073a.Stmt.{u} := by
  intro X _ A r hr_cont hr_ret
  constructor
  · intro hX
    refine ⟨fun s t hs ht hst => ?_⟩
    obtain ⟨u, v, hu, hv, hsu, htv, huv⟩ :=
      normal_separation (hs.preimage hr_cont) (ht.preimage hr_cont) (hst.preimage r)
    refine ⟨((↑) : A → X) ⁻¹' u, ((↑) : A → X) ⁻¹' v,
      hu.preimage continuous_subtype_val, hv.preimage continuous_subtype_val, ?_, ?_, ?_⟩
    · intro a ha
      have : r a.val ∈ s := by rw [hr_ret a]; exact ha
      exact hsu this
    · intro a ha
      have : r a.val ∈ t := by rw [hr_ret a]; exact ha
      exact htv this
    · exact huv.preimage ((↑) : A → X)
  · intro hcp
    rw [L0053a.proof A]
    intro F hF_closed hF_anti hF_empty
    have hpre_closed : ∀ n, IsClosed (r ⁻¹' F n) := fun n => (hF_closed n).preimage hr_cont
    have hpre_anti : Antitone (fun n => r ⁻¹' F n) := fun m n hmn x hx => hF_anti hmn hx
    have hpre_empty : (⋂ n, r ⁻¹' F n) = ∅ := by
      rw [← Set.preimage_iInter, hF_empty, Set.preimage_empty]
    obtain ⟨U, hU_open, hFU, hU_empty⟩ :=
      (L0053a.proof X).mp hcp (fun n => r ⁻¹' F n) hpre_closed hpre_anti hpre_empty
    refine ⟨fun n => ((↑) : A → X) ⁻¹' U n,
      fun n => (hU_open n).preimage continuous_subtype_val, ?_, ?_⟩
    · intro n a ha
      have : r a.val ∈ F n := by rw [hr_ret a]; exact ha
      exact hFU n this
    · ext a
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro ha
      have hmem : a.val ∈ ⋂ n, closure (U n) := Set.mem_iInter.mpr fun n =>
        closure_minimal (Set.preimage_mono subset_closure)
          (isClosed_closure.preimage continuous_subtype_val) (ha n)
      rw [hU_empty] at hmem
      exact hmem

end dowker_space
