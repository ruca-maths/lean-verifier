import NimD.Defs

set_option autoImplicit false

namespace NimD

noncomputable def L0001a2.Stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∃ pk : ℕ,
      ∀ n1 n2 : ℕ,
        pk ≤ n1 →
        n1 < n2 →
        W k n1 = true →
        W k n2 = true →
        (∀ s : ℕ, n1 < s → s < n2 → W k s = false) →
        n2 - n1 ≤ k + 2) →
    T0 k ≤ (k + 2) * max 1 ((Finset.Ico (P0 k) (P0 k + T0 k)).filter (fun n : ℕ => W k n = true)).card

end NimD
