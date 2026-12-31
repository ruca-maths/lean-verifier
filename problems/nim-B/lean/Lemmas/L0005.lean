import NimB.Defs
import NimB.Statements.L0005

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace NimB

private theorem labelRevHist_drop (k : ℕ) :
    ∀ (N n : ℕ), n ≤ N → (labelRevHist k N).drop (N - n) = labelRevHist k n
  | 0, n, hn => by
      have : n = 0 := by omega
      subst this
      rfl
  | N + 1, n, hn => by
      by_cases h : n = N + 1
      · subst h
        rw [Nat.sub_self]
        rfl
      · have hle : n ≤ N := by omega
        have hsub : N + 1 - n = (N - n) + 1 := by omega
        rw [hsub]
        exact labelRevHist_drop k N n hle

private def isTopHead (h : List Label) : Bool :=
  match h.head? with
  | some .top => true
  | none => true
  | _ => false

private theorem win_eq_isTopHead (k n : ℕ) :
    win k n = isTopHead (labelRevHist k n) := by
  unfold win label isTopHead
  cases labelRevHist k n with
  | nil => rfl
  | cons l ls =>
      cases l <;> rfl

private def checkL0005 (h : List Label) : Bool :=
  match (h.drop 338).head?, h.head? with
  | some .bot, some .top => true
  | _, _ => false

private theorem checkL0005_spec (h : List Label) (hok : checkL0005 h = true) :
    (h.drop 338).head? = some .bot ∧ h.head? = some .top := by
  unfold checkL0005 at hok
  cases h1 : (h.drop 338).head? with
  | none => simp [h1] at hok
  | some l1 =>
      cases h2 : h.head? with
      | none => simp [h1, h2] at hok
      | some l2 =>
          cases l1 <;> cases l2 <;> simp [h1, h2] at hok
          exact ⟨rfl, rfl⟩

private theorem l0005_ok : checkL0005 (labelRevHist 55 396) = true := rfl

theorem L0005 : L0005.Stmt := by
  have ⟨h58_head, h396_head⟩ := checkL0005_spec (labelRevHist 55 396) l0005_ok
  have hdrop : (labelRevHist 55 396).drop 338 = labelRevHist 55 58 :=
    labelRevHist_drop 55 396 58 (by omega)
  rw [hdrop] at h58_head
  have hwin58 : win 55 58 = false := by
    rw [win_eq_isTopHead]
    unfold isTopHead
    simp [h58_head]
  have hwin396 : win 55 396 = true := by
    rw [win_eq_isTopHead]
    unfold isTopHead
    simp [h396_head]
  refine ⟨?_, rfl⟩
  rw [hwin58, hwin396]
  decide

end NimB
