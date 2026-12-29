import NimB.Statements.L0002

set_option autoImplicit false

namespace NimB

private theorem take_labelRevHist_eq_of_eq (k : ℕ) :
    ∀ (r a b : ℕ),
      r ≤ a + 1 →
      r ≤ b + 1 →
      (∀ j : ℕ, j < r → label k (a - j) = label k (b - j)) →
      (labelRevHist k a).take r = (labelRevHist k b).take r := by
  intro r
  induction r with
  | zero =>
      intro a b _ _ _
      rfl
  | succ r ih =>
      intro a b ha hb h
      have h0 : label k a = label k b := h 0 (by omega)
      cases a with
      | zero =>
          cases b with
          | zero =>
              rfl
          | succ b' =>
              have hr : r = 0 := by omega
              subst hr
              change [label k 0] = [label k (b' + 1)]
              rw [h0]
      | succ a' =>
          cases b with
          | zero =>
              have hr : r = 0 := by omega
              subst hr
              change [label k (a' + 1)] = [label k 0]
              rw [h0]
          | succ b' =>
              change label k (a' + 1) :: (labelRevHist k a').take r =
                label k (b' + 1) :: (labelRevHist k b').take r
              rw [h0]
              have htail : (labelRevHist k a').take r = (labelRevHist k b').take r :=
                ih a' b' (by omega) (by omega) (fun j hj => by
                  have hstep := h (j + 1) (by omega)
                  have ha_eq : a' + 1 - (j + 1) = a' - j := by omega
                  have hb_eq : b' + 1 - (j + 1) = b' - j := by omega
                  rw [ha_eq, hb_eq] at hstep
                  exact hstep)
              rw [htail]

theorem L0002 : L0002.Stmt := by
  intro k N0 T0 hk hN0 _hT0 hwin
  have hbase : ∀ j : ℕ, j < k → label k (N0 - k + j + T0) = label k (N0 - k + j) :=
    hwin
  have hprefix :
      ∀ (m j : ℕ), j < k + m →
        label k (N0 - k + j + T0) = label k (N0 - k + j) := by
    intro m
    induction m with
    | zero =>
        intro j hj
        exact hbase j (by omega)
    | succ m ih =>
        intro j hj
        by_cases hlt : j < k + m
        · exact ih j hlt
        · have hj_eq : j = k + m := by omega
          subst hj_eq
          let a : ℕ := N0 + m - 1 + T0
          let b : ℕ := N0 + m - 1
          have ha_succ : a + 1 = N0 - k + (k + m) + T0 := by omega
          have hb_succ : b + 1 = N0 - k + (k + m) := by omega
          have htake : (labelRevHist k a).take k = (labelRevHist k b).take k :=
            take_labelRevHist_eq_of_eq k k a b (by omega) (by omega) (fun r hr => by
              have hstep := ih (k + m - 1 - r) (by omega)
              have ha_idx : a - r = N0 - k + (k + m - 1 - r) + T0 := by omega
              have hb_idx : b - r = N0 - k + (k + m - 1 - r) := by omega
              rw [ha_idx, hb_idx]
              exact hstep)
          rw [← ha_succ, ← hb_succ]
          change nextLabelAux ((labelRevHist k a).take k) 1 none =
            nextLabelAux ((labelRevHist k b).take k) 1 none
          rw [htake]
  have hlabel : ∀ n : ℕ, N0 - k ≤ n → label k (n + T0) = label k n := by
    intro n hn
    have h := hprefix (n - (N0 - k) + 1) (n - (N0 - k)) (by omega)
    have hidx : N0 - k + (n - (N0 - k)) = n := by omega
    rw [hidx] at h
    exact h
  have hwin_all : ∀ n : ℕ, N0 - k ≤ n → win k (n + T0) = win k n := by
    intro n hn
    unfold win
    rw [hlabel n hn]
  exact ⟨hlabel, hwin_all⟩

end NimB
