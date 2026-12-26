import dowker_space.Defs
import dowker_space.Statements.L0071a

namespace dowker_space

universe u

theorem L0071a.proof : L0071a.Stmt.{u} := by
  intro X Y _ _ f hf_cont hf_closed hf_surj
  constructor
  · intro hX
    refine ⟨fun s t hs ht hst => ?_⟩
    obtain ⟨u, v, hu, hv, hsu, htv, huv⟩ :=
      normal_separation (hs.preimage hf_cont) (ht.preimage hf_cont) (hst.preimage f)
    refine ⟨(f '' uᶜ)ᶜ, (f '' vᶜ)ᶜ,
      (hf_closed uᶜ hu.isClosed_compl).isOpen_compl,
      (hf_closed vᶜ hv.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
    · intro y hy ⟨x, hxu, hfx⟩
      exact hxu (hsu (by rw [Set.mem_preimage, hfx]; exact hy))
    · intro y hy ⟨x, hxv, hfx⟩
      exact hxv (htv (by rw [Set.mem_preimage, hfx]; exact hy))
    · rw [Set.disjoint_left]
      intro y hyu hyv
      obtain ⟨x, rfl⟩ := hf_surj y
      have hxu : x ∈ u := by
        by_contra hnot
        exact hyu ⟨x, hnot, rfl⟩
      have hxv : x ∈ v := by
        by_contra hnot
        exact hyv ⟨x, hnot, rfl⟩
      exact Set.disjoint_left.mp huv hxu hxv
  · intro hX
    refine ⟨fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hf_surj y
    rw [← Set.image_singleton]
    exact hf_closed {x} isClosed_singleton

end dowker_space
