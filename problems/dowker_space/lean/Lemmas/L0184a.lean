import dowker_space.Statements.L0184a

namespace dowker_space
universe u

theorem L0184a : L0184a.Stmt.{u} := by
  intro X _ D S hS_cnt hS_dense ⟨U, hU_open, hU_disj⟩
  have hne : ∀ d : D, (U d.1 ∩ S).Nonempty := by
    intro d
    exact hS_dense.inter_open_nonempty (U d.1) (hU_open d.1 d.2).1 ⟨d.1, (hU_open d.1 d.2).2⟩
  let f : D → X := fun d => Classical.choose (hne d)
  have hf_mem : ∀ d : D, f d ∈ U d.1 ∧ f d ∈ S := fun d => Classical.choose_spec (hne d)
  have hf_inj : Function.Injective f := by
    intro d₁ d₂ hEq
    by_contra hne_d
    have hval_ne : d₁.1 ≠ d₂.1 := fun h => hne_d (Subtype.ext h)
    have hdisj := hU_disj d₁.1 d₁.2 d₂.1 d₂.2 hval_ne
    have h1 : f d₁ ∈ U d₁.1 := (hf_mem d₁).1
    have h2 : f d₁ ∈ U d₂.1 := by
      rw [hEq]
      exact (hf_mem d₂).1
    exact Set.disjoint_left.mp hdisj h1 h2
  haveI : Countable S := hS_cnt.to_subtype
  let g : D → S := fun d => ⟨f d, (hf_mem d).2⟩
  have hg_inj : Function.Injective g := by
    intro d₁ d₂ hEq
    exact hf_inj (congrArg Subtype.val hEq)
  haveI : Countable D := Function.Injective.countable hg_inj
  exact Set.countable_coe_iff.mp inferInstance

end dowker_space
