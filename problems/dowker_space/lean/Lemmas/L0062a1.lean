import dowker_space.Statements.L0062a1

namespace dowker_space

universe u

theorem L0062a1 : L0062a1.Stmt.{u} := by
  intro X Y _ _ _ _ f hf hclosed hsurj
  have hT1 : T1Space Y := ⟨fun y => by
    obtain ⟨x, rfl⟩ := hsurj y
    have h : IsClosed (f '' ({x} : Set X)) := hclosed {x} isClosed_singleton
    rw [Set.image_singleton] at h
    exact h⟩
  have hNorm : NormalSpace Y := ⟨fun A B hA hB hAB => by
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
      normal_separation (hA.preimage hf) (hB.preimage hf) (hAB.preimage f)
    have hU' : IsOpen (f '' Uᶜ)ᶜ := (hclosed Uᶜ hU.isClosed_compl).isOpen_compl
    have hV' : IsOpen (f '' Vᶜ)ᶜ := (hclosed Vᶜ hV.isClosed_compl).isOpen_compl
    have hAU' : A ⊆ (f '' Uᶜ)ᶜ := by
      intro y hy
      rintro ⟨x, hxU, rfl⟩
      exact hxU (hAU hy)
    have hBV' : B ⊆ (f '' Vᶜ)ᶜ := by
      intro y hy
      rintro ⟨x, hxV, rfl⟩
      exact hxV (hBV hy)
    have hU'V' : Disjoint (f '' Uᶜ)ᶜ (f '' Vᶜ)ᶜ := by
      rw [Set.disjoint_left]
      intro y hyU hyV
      obtain ⟨x, rfl⟩ := hsurj y
      have hxU : x ∈ U := by
        by_contra hx
        exact hyU ⟨x, hx, rfl⟩
      have hxV : x ∈ V := by
        by_contra hx
        exact hyV ⟨x, hx, rfl⟩
      exact Set.disjoint_left.mp hUV hxU hxV
    exact ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ, hU', hV', hAU', hBV', hU'V'⟩⟩
  exact ⟨hT1, hNorm⟩

end dowker_space
