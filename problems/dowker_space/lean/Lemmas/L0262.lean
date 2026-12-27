import dowker_space.Statements.L0262
import dowker_space.Lemmas.L0001
import dowker_space.Lemmas.L0002

namespace dowker_space

universe u

theorem L0262 : L0262.Stmt.{u} := by
  intro Y _ hD hP1
  rcases hD with ⟨hT4, hNCP⟩
  haveI : T4Space Y := hT4
  -- 補題 B（S1〜S21）: 可算開近傍をもたない点 p があれば Y は Lindelöf
  have hLindelof_of_uncount_pt :
      ∀ p : Y, (∀ U : Set Y, IsOpen U → p ∈ U → ¬ U.Countable) →
        ∀ 𝒰 : Set (Set Y), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
          ∃ 𝒰' : Set (Set Y), 𝒰' ⊆ 𝒰 ∧ 𝒰'.Countable ∧ ⋃₀ 𝒰' = Set.univ := by
    intro p hp 𝒰 hopen hcover
    have hp_mem : p ∈ ⋃₀ 𝒰 := by
      rw [hcover]
      exact Set.mem_univ p
    rcases Set.mem_sUnion.mp hp_mem with ⟨Up, hUp_mem, hp_Up⟩
    have hUp_open : IsOpen Up := hopen Up hUp_mem
    let F : Set Y := Upᶜ
    have hF_closed : IsClosed F := hUp_open.isClosed_compl
    have hp_closed : IsClosed ({p} : Set Y) := isClosed_singleton
    have hdisj_pF : Disjoint ({p} : Set Y) F := by
      rw [Set.disjoint_left]
      intro x hx hxF
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hxF hp_Up
    obtain ⟨V, W, hV_open, hW_open, hp_V, hF_W, hdisj_VW⟩ :=
      normal_separation hp_closed hF_closed hdisj_pF
    have hp_mem_V : p ∈ V := hp_V (Set.mem_singleton p)
    have hclV_sub_Wc : closure V ⊆ Wᶜ :=
      closure_minimal hdisj_VW.subset_compl_right hW_open.isClosed_compl
    have hdisj_clVF : Disjoint (closure V) F := by
      rw [Set.disjoint_left]
      intro x hxcl hxF
      exact hclV_sub_Wc hxcl (hF_W hxF)
    have hV_uncount : ¬ V.Countable := hp V hV_open hp_mem_V
    have hclV_uncount : ¬ (closure V).Countable :=
      fun h => hV_uncount (h.mono subset_closure)
    have hF_count : F.Countable :=
      (hP1 (closure V) F isClosed_closure hF_closed hdisj_clVF).resolve_left hclV_uncount
    have hcov_x : ∀ x : F, ∃ U : Set Y, U ∈ 𝒰 ∧ x.1 ∈ U := fun x =>
      Set.mem_sUnion.mp (by rw [hcover]; exact Set.mem_univ x.1)
    choose Ux hUx_mem hx_Ux using hcov_x
    haveI : Countable F := hF_count.to_subtype
    refine ⟨{Up} ∪ Ux '' Set.univ, ?_, ?_, ?_⟩
    · intro U hU
      rcases hU with hU | ⟨x, _, rfl⟩
      · rw [Set.mem_singleton_iff] at hU
        rwa [hU]
      · exact hUx_mem x
    · exact (Set.countable_singleton Up).union (Set.countable_univ.image Ux)
    · apply Set.eq_univ_of_forall
      intro y
      by_cases hy : y ∈ Up
      · exact Set.mem_sUnion.mpr ⟨Up, Or.inl (Set.mem_singleton Up), hy⟩
      · have hyF : y ∈ F := hy
        exact Set.mem_sUnion.mpr
          ⟨Ux ⟨y, hyF⟩, Or.inr ⟨⟨y, hyF⟩, Set.mem_univ _, rfl⟩, hx_Ux ⟨y, hyF⟩⟩
  -- 補題 C（S22〜S45）: Y が T4 かつ Lindelöf ならば CountablyParacompactSpace Y
  have hCP_of_lindelof :
      (∀ 𝒰 : Set (Set Y), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∃ 𝒰' : Set (Set Y), 𝒰' ⊆ 𝒰 ∧ 𝒰'.Countable ∧ ⋃₀ 𝒰' = Set.univ) →
      CountablyParacompactSpace Y := by
    intro hLindelof
    refine (L0001.{u} Y).1.mpr ?_
    intro F hF_closed hF_anti hF_empty
    by_cases hY : Nonempty Y
    · have hnot_mem : ∀ x : Y, ∃ n : ℕ, x ∉ F n := by
        intro x
        by_contra hall
        push_neg at hall
        have hx : x ∈ ⋂ n, F n := Set.mem_iInter.mpr hall
        rw [hF_empty] at hx
        exact hx
      choose nx hnx using hnot_mem
      have hsep : ∀ x : Y, ∃ O W : Set Y,
          IsOpen O ∧ IsOpen W ∧ ({x} : Set Y) ⊆ O ∧ F (nx x) ⊆ W ∧ Disjoint O W := by
        intro x
        apply normal_separation isClosed_singleton (hF_closed (nx x))
        rw [Set.disjoint_left]
        intro y hy hyF
        rw [Set.mem_singleton_iff] at hy
        rw [hy] at hyF
        exact hnx x hyF
      choose O W hO_open hW_open hx_O hF_W hdisj_OW using hsep
      have h𝒰_open : ∀ U ∈ Set.range O, IsOpen U := by
        rintro U ⟨x, rfl⟩
        exact hO_open x
      have h𝒰_cover : ⋃₀ Set.range O = Set.univ := by
        apply Set.eq_univ_of_forall
        intro y
        exact Set.mem_sUnion.mpr ⟨O y, ⟨y, rfl⟩, hx_O y (Set.mem_singleton y)⟩
      obtain ⟨𝒰', h𝒰'_sub, h𝒰'_count, h𝒰'_cover⟩ :=
        hLindelof (Set.range O) h𝒰_open h𝒰_cover
      have h𝒰'_ne : 𝒰'.Nonempty := by
        let y0 : Y := hY.some
        have hy0 : y0 ∈ ⋃₀ 𝒰' := by
          rw [h𝒰'_cover]
          exact Set.mem_univ y0
        rcases Set.mem_sUnion.mp hy0 with ⟨U, hU, _⟩
        exact ⟨U, hU⟩
      obtain ⟨g, hg⟩ := h𝒰'_count.exists_eq_range h𝒰'_ne
      have hg_in_O : ∀ k : ℕ, ∃ x : Y, O x = g k :=
        fun k => h𝒰'_sub (by rw [hg]; exact Set.mem_range_self k)
      choose xseq hxseq using hg_in_O
      let J : ℕ → Finset ℕ := fun m => (Finset.range (m + 1)).filter (fun k => nx (xseq k) ≤ m)
      let C : ℕ → Set Y := fun m => ⋃ k ∈ J m, closure (O (xseq k))
      let U : ℕ → Set Y := fun m => (C m)ᶜ
      refine ⟨U, ?_, ?_, ?_⟩
      · intro m
        have hC_closed : IsClosed (C m) :=
          isClosed_biUnion_finset (fun k _ => isClosed_closure)
        exact hC_closed.isOpen_compl
      · intro m y hyF hyC
        rcases Set.mem_iUnion₂.mp hyC with ⟨k, hkJ, hycl⟩
        have hnx_le : nx (xseq k) ≤ m := (Finset.mem_filter.mp hkJ).2
        have hsub : F m ⊆ F (nx (xseq k)) := hF_anti hnx_le
        have hcl_sub : closure (O (xseq k)) ⊆ (W (xseq k))ᶜ :=
          closure_minimal (hdisj_OW (xseq k)).subset_compl_right (hW_open (xseq k)).isClosed_compl
        exact hcl_sub hycl (hF_W (xseq k) (hsub hyF))
      · ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hy
        have hy_cov : y ∈ ⋃₀ 𝒰' := by
          rw [h𝒰'_cover]
          exact Set.mem_univ y
        rcases Set.mem_sUnion.mp hy_cov with ⟨V, hV_mem, hyV⟩
        rw [hg] at hV_mem
        rcases hV_mem with ⟨k, rfl⟩
        rw [← hxseq k] at hyV
        let m : ℕ := max k (nx (xseq k))
        have hkJ : k ∈ J m :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left k (nx (xseq k)))),
              le_max_right k (nx (xseq k))⟩
        have hyC : y ∈ C m := Set.mem_iUnion₂.mpr ⟨k, hkJ, subset_closure hyV⟩
        exact (Set.mem_iInter.mp hy m) hyC
    · refine ⟨fun _ => ∅, fun _ => isOpen_empty, ?_, by ext y; exact False.elim (hY ⟨y⟩)⟩
      intro n y _
      exact False.elim (hY ⟨y⟩)
  -- 主結論 第 1 部（S46〜S48）: Y の局所可算性
  have hloc : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ U.Countable := by
    intro y
    by_contra h
    push_neg at h
    exact hNCP (hCP_of_lindelof (hLindelof_of_uncount_pt y h))
  -- 主結論 第 2 部（S49〜S53）: Z = Set.univ
  refine ⟨hloc, ?_⟩
  let Z : Set Y := Set.univ
  let toY : Z → Y := Subtype.val
  let ofY : Y → Z := fun y => ⟨y, trivial⟩
  have hofY_cont : Continuous ofY := continuous_id.subtype_mk (fun _ => trivial)
  have hT4Z : T4Space Z := (L0002.{u} Y Z isClosed_univ).2.2 hT4
  haveI : T4Space Z := hT4Z
  have hNCPZ : ¬ CountablyParacompactSpace Z := by
    intro hCPZ
    apply hNCP
    refine (L0001.{u} Y).1.mpr ?_
    intro F hF_closed hF_anti hF_empty
    have hZ_char := (L0001.{u} Z).1.mp hCPZ
    let F' : ℕ → Set Z := fun n => toY ⁻¹' (F n)
    have hF'_closed : ∀ n, IsClosed (F' n) :=
      fun n => (hF_closed n).preimage continuous_subtype_val
    have hF'_anti : Antitone F' :=
      fun _ _ hmn _ hz => hF_anti hmn hz
    have hF'_empty : (⋂ n, F' n) = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      have hzY : toY z ∈ ⋂ n, F n :=
        Set.mem_iInter.mpr (fun n => Set.mem_iInter.mp hz n)
      rw [hF_empty] at hzY
      exact hzY
    obtain ⟨U', hU'_open, hF'_sub, hU'_empty⟩ := hZ_char F' hF'_closed hF'_anti hF'_empty
    refine ⟨fun n => ofY ⁻¹' (U' n),
      fun n => (hU'_open n).preimage hofY_cont,
      fun n y hy => hF'_sub n hy, ?_⟩
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    have hyZ : ofY y ∈ ⋂ n, U' n :=
      Set.mem_iInter.mpr (fun n => Set.mem_iInter.mp hy n)
    rw [hU'_empty] at hyZ
    exact hyZ
  have hlocZ : ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧ U.Countable := by
    intro z
    obtain ⟨V, hV_open, hzV, hV_count⟩ := hloc z.1
    haveI : Countable V := hV_count.to_subtype
    haveI : Countable ↥(toY ⁻¹' V) :=
      Function.Injective.countable (f := fun w : ↥(toY ⁻¹' V) => (⟨w.1.1, w.2⟩ : V)) (by
        rintro ⟨⟨a, _⟩, ha⟩ ⟨⟨b, _⟩, hb⟩ h
        cases h
        rfl)
    exact ⟨toY ⁻¹' V, hV_open.preimage continuous_subtype_val, hzV,
      Set.to_countable (toY ⁻¹' V)⟩
  exact ⟨isClosed_univ, ⟨hT4Z, hNCPZ⟩, hlocZ⟩

end dowker_space
