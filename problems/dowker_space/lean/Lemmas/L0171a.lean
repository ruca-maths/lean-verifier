import dowker_space.Statements.L0171a

namespace dowker_space
universe u

theorem L0171a : L0171a.Stmt.{u} := by
  intro X _ A hA
  let G : ℕ → ℕ → Set X := fun k => Classical.choose (hA k)
  have hG : ∀ k, (∀ n, IsOpen (G k n)) ∧ A k = ⋂ n, G k n := fun k => Classical.choose_spec (hA k)
  refine ⟨fun m => G (Nat.unpair m).1 (Nat.unpair m).2, fun m => (hG (Nat.unpair m).1).1 (Nat.unpair m).2, ?_⟩
  ext x
  simp only [Set.mem_iInter]
  constructor
  · intro hx m
    have hxk : x ∈ A (Nat.unpair m).1 := hx (Nat.unpair m).1
    rw [(hG (Nat.unpair m).1).2] at hxk
    exact Set.mem_iInter.mp hxk (Nat.unpair m).2
  · intro hx k
    rw [(hG k).2]
    refine Set.mem_iInter.mpr fun n => ?_
    have h := hx (Nat.pair k n)
    simpa [Nat.unpair_pair] using h

end dowker_space
