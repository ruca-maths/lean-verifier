import NimB.Defs

set_option autoImplicit false

namespace NimB

def L0004.Stmt : Prop :=
  ∀ i : ℕ, i < 55 → label 55 (288 + i) = label 55 (457 + i)

end NimB
