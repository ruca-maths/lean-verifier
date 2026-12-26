import dowker_space.Statements.L0194a

namespace dowker_space
universe u

theorem L0194a : L0194a.Stmt.{u} := by
  intro X Y _ _ f T hf_closed F hF
  right
  intro hT
  have heq : f '' (F ∩ f ⁻¹' T) = (f '' F) ∩ T := Set.image_inter_preimage f F T
  rw [heq]
  exact (hf_closed F hF).inter hT

end dowker_space
