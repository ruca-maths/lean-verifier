import NimB.Defs
import NimB.Statements.L0004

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

private theorem list_drop_drop {α : Type} :
    ∀ (a b : ℕ) (l : List α), (l.drop a).drop b = l.drop (a + b)
  | 0, b, l => by
    rw [Nat.zero_add]
    rfl
  | a + 1, b, [] => by
    have hnil : ∀ m : ℕ, ([] : List α).drop m = [] := by
      intro m; cases m <;> rfl
    rw [hnil (a + 1), hnil b, hnil ((a + 1) + b)]
  | a + 1, b, _ :: xs => by
    have hadd : (a + 1) + b = (a + b) + 1 := by omega
    rw [hadd]
    exact list_drop_drop a b xs

private theorem drop_head?_eq_of_take_eq {α : Type} :
    ∀ (m : ℕ) (l₁ l₂ : List α) (d : ℕ),
      d < m → l₁.take m = l₂.take m → (l₁.drop d).head? = (l₂.drop d).head?
  | 0, _, _, d, hd, _ => by
    omega
  | m + 1, l₁, l₂, d, hd, htake => by
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ =>
        cases htake
    | cons x xs =>
      cases l₂ with
      | nil =>
        cases htake
      | cons y ys =>
        injection htake with hxy htl
        cases d with
        | zero =>
          exact congrArg some hxy
        | succ d' =>
          have hd' : d' < m := by omega
          exact drop_head?_eq_of_take_eq m xs ys d' hd' htl

private theorem label_eq_of_revHist_head?_eq {k n₁ n₂ : ℕ}
    (h : (labelRevHist k n₁).head? = (labelRevHist k n₂).head?) :
    label k n₁ = label k n₂ := by
  unfold label
  cases h₁ : labelRevHist k n₁ with
  | nil =>
    cases h₂ : labelRevHist k n₂ with
    | nil => rfl
    | cons _ _ =>
      rw [h₁, h₂] at h
      cases h
  | cons a as =>
    cases h₂ : labelRevHist k n₂ with
    | nil =>
      rw [h₁, h₂] at h
      cases h
    | cons b bs =>
      rw [h₁, h₂] at h
      exact Option.some.inj h

private def checkWin55 (h : List Label) : Bool :=
  decide ((h.drop 169).take 55 = h.take 55)

private theorem checkWin55_spec (h : List Label) (hok : checkWin55 h = true) :
    (h.drop 169).take 55 = h.take 55 :=
  of_decide_eq_true hok

private theorem win55_ok : checkWin55 (labelRevHist 55 511) = true := rfl

private theorem win55_take_eq :
    ((labelRevHist 55 511).drop 169).take 55 = (labelRevHist 55 511).take 55 :=
  checkWin55_spec (labelRevHist 55 511) win55_ok

theorem L0004 : L0004.Stmt := by
  intro i hi
  let d : ℕ := 54 - i
  have hd : d < 55 := by omega
  have hdrop_eq :
      (((labelRevHist 55 511).drop 169).drop d).head? =
        ((labelRevHist 55 511).drop d).head? :=
    drop_head?_eq_of_take_eq 55 ((labelRevHist 55 511).drop 169) (labelRevHist 55 511) d hd
      win55_take_eq
  rw [list_drop_drop] at hdrop_eq
  have hidx1 : 169 + d = 511 - (288 + i) := by omega
  have hidx2 : d = 511 - (457 + i) := by omega
  rw [hidx1, hidx2] at hdrop_eq
  have hle1 : 288 + i ≤ 511 := by omega
  have hle2 : 457 + i ≤ 511 := by omega
  rw [labelRevHist_drop 55 511 (288 + i) hle1] at hdrop_eq
  rw [labelRevHist_drop 55 511 (457 + i) hle2] at hdrop_eq
  exact label_eq_of_revHist_head?_eq hdrop_eq

end NimB
