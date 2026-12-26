import dowker_space.Statements.L0163a

namespace dowker_space
universe u

theorem L0163a : L0163a.Stmt.{u} := by
  intro X _ C hC_dense hC_cnt hcwh D hD_closed hD_disc
  rcases hcwh D hD_closed hD_disc with ⟨V, hV, hdisj⟩
  have hne : ∀ d : D, (V d.1 ∩ C).Nonempty := fun d =>
    hC_dense.inter_open_nonempty (V d.1) (hV d.1 d.2).1 ⟨d.1, (hV d.1 d.2).2⟩
  let f : D → C := fun d => ⟨(hne d).choose, (hne d).choose_spec.2⟩
  have hf_inj : Function.Injective f := by
    intro d₁ d₂ hfeq
    apply Subtype.ext
    by_contra hne_d
    have hd_disj : Disjoint (V d₁.1) (V d₂.1) := hdisj d₁.2 d₂.2 hne_d
    have h1 : (hne d₁).choose ∈ V d₁.1 := (hne d₁).choose_spec.1
    have h2 : (hne d₂).choose ∈ V d₂.1 := (hne d₂).choose_spec.1
    have hval : (hne d₁).choose = (hne d₂).choose := congrArg Subtype.val hfeq
    have h2' : (hne d₁).choose ∈ V d₂.1 := by
      rw [hval]
      exact h2
    exact Set.disjoint_left.mp hd_disj h1 h2'
  haveI : Countable C := hC_cnt.to_subtype
  exact Set.countable_coe_iff.mp hf_inj.countable

end dowker_space
