import dowker_space.Statements.L0023
import dowker_space.Lemmas.L0001

namespace dowker_space

universe u

theorem L0023 : L0023.Stmt.{u} := by
  intro X _ _ hgdelta
  refine (L0001.{u} X).1.mpr ?_
  intro F hF_closed hF_anti hF_inter
  let G : ℕ → ℕ → Set X := fun n => Classical.choose (hgdelta (F n) (hF_closed n))
  have hG_open : ∀ n k, IsOpen (G n k) := fun n =>
    (Classical.choose_spec (hgdelta (F n) (hF_closed n))).1
  have hG_eq : ∀ n, F n = ⋂ k, G n k := fun n =>
    (Classical.choose_spec (hgdelta (F n) (hF_closed n))).2
  let U : ℕ → Set X := fun n => ⋂ (i : Fin (n + 1)), ⋂ (k : Fin (n + 1)), G i.val k.val
  refine ⟨U, ?_, ?_, ?_⟩
  · intro n
    exact isOpen_iInter_of_finite fun (i : Fin (n + 1)) =>
      isOpen_iInter_of_finite fun (k : Fin (n + 1)) => hG_open i.val k.val
  · intro n x hx
    refine Set.mem_iInter.mpr fun (i : Fin (n + 1)) => ?_
    refine Set.mem_iInter.mpr fun (k : Fin (n + 1)) => ?_
    have hx_i : x ∈ F i.val := hF_anti (Nat.le_of_lt_succ i.isLt) hx
    rw [hG_eq i.val] at hx_i
    exact Set.mem_iInter.mp hx_i k.val
  · refine Set.eq_empty_of_subset_empty ?_
    rw [← hF_inter]
    intro x hx
    refine Set.mem_iInter.mpr fun m => ?_
    rw [hG_eq m]
    refine Set.mem_iInter.mpr fun k => ?_
    have hx_max : x ∈ ⋂ (i : Fin (max m k + 1)), ⋂ (j : Fin (max m k + 1)), G i.val j.val :=
      Set.mem_iInter.mp hx (max m k)
    have hx_i := Set.mem_iInter.mp hx_max ⟨m, Nat.lt_succ_of_le (le_max_left m k)⟩
    exact Set.mem_iInter.mp hx_i ⟨k, Nat.lt_succ_of_le (le_max_right m k)⟩

end dowker_space
