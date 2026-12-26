import dowker_space.Statements.L0219a

namespace dowker_space
universe u

theorem L0219a : L0219a.Stmt.{u} := by
  intro X _ hP1 S W hS hS_unc hW hSW
  have hdisj : Disjoint S Wᶜ := Set.disjoint_compl_right_iff_subset.mpr hSW
  rcases hP1 S Wᶜ hS hW.isClosed_compl hdisj with hSc | hWc
  · exact False.elim (hS_unc hSc)
  · exact hWc

end dowker_space
