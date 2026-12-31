import NimB.Defs

set_option autoImplicit false

namespace NimB

def L0005.Stmt : Prop :=
  win 55 58 ≠ win 55 396 ∧ 396 = 58 + 2 * 169

end NimB
