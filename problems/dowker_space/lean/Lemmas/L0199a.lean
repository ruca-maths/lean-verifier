import dowker_space.Statements.L0199a

namespace dowker_space
universe u

theorem L0199a : L0199a.Stmt.{u} := by
  intro I _ _ X S hanti hbdd A hA_cnt hdisj
  have hmiss : ∀ a : A, ∃ i : I, a.1 ∉ S i := by
    intro a
    by_contra hall
    push_neg at hall
    have haI : a.1 ∈ ⋂ i, S i := Set.mem_iInter.mpr hall
    exact Set.disjoint_left.mp hdisj a.2 haI
  let g : A → I := fun a => Classical.choose (hmiss a)
  have hg : ∀ a : A, a.1 ∉ S (g a) := fun a => Classical.choose_spec (hmiss a)
  haveI : Countable A := hA_cnt.to_subtype
  have hB_cnt : (Set.range g).Countable := Set.countable_range g
  rcases hbdd (Set.range g) hB_cnt with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  rw [Set.disjoint_left]
  intro a haA haSb
  have hle : g ⟨a, haA⟩ ≤ b := hb (g ⟨a, haA⟩) ⟨⟨a, haA⟩, rfl⟩
  exact hg ⟨a, haA⟩ (hanti (g ⟨a, haA⟩) b hle haSb)

end dowker_space
