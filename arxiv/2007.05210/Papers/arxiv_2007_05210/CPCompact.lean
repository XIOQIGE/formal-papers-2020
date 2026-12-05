module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Kumar Acharyya, Rakesh Bharati, Atasi
   Deb Ray, "Intrinsic characterizations of $C$-realcompact spaces", arXiv:2007.05210,
   https://arxiv.org/abs/2007.05210v1, DOI: https://doi.org/10.4995/agt.2021.13696. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2007_05210.Permanence
public import PaperLib.Topology.Compactness.FinallyCompact
public import PaperLib.Topology.Compactification.Realcompact

/-!
# $c_{\mathcal{P}}$-Compact Spaces and Final $\theta$-Compactness

This module formalizes Section 3 of Acharyya, Bharati, and Deb Ray (*Intrinsic characterizations
of $C$-realcompact spaces*, `arXiv:2007.05210v1`):

- `theorem_3_1`: for a zero-dimensional $T_0$ space $X$ and a closed-set ideal $\mathcal{P}$,
  $X$ is $c_{\mathcal{P}}$-compact if and only if $X = \upsilon_0^{\mathcal{P}}(X)$ (i.e.,
  `Set.range (banaschewskiUnit X) = upsilon0P X P`);
- `isCPCompact_mono`, `IsCPCompact.isCCRealcompact`, `IsCPCompact.isCRealcompact`: monotonicity
  of $c_{\mathcal{P}}$-compactness in $\mathcal{P}$ and implication of $c_c$-realcompactness and
  $c$-realcompactness;
- `theorem_3_3`: on any non-compact zero-dimensional $T_0$ space $X$, if $X$ is
  $c_{\mathcal{P}}$-compact, then there exists a strictly smaller closed-set ideal
  $\mathcal{R} < \mathcal{P}$ such that $X$ is $c_{\mathcal{R}}$-compact (answering Question 3.2
  in the negative with respect to set inclusion);
- `theorem_3_4`: closed-family intersection characterization of finally $\theta$-compact spaces;
- `theorem_3_5` and `corollary_3_5_lindelof`: a zero-dimensional $T_0$ $c$-realcompact space
  $X$ is finally $\theta$-compact (respectively, Lindelöf) if and only if $X$ is
  $c_{\mathcal{P}_\theta}$-compact (respectively, $c_{\alpha}$-compact);
- `not_isCRealcompact_firstUncountableOrdinal` and `isFinallyCompact_firstUncountableOrdinal`:
  the space $[0, \omega_1)$ is finally $\omega_2$-compact without being $c$-realcompact.
-/

public section

namespace Papers.arxiv_2007_05210

open Cardinal Filter Set Topology TopologicalSpace PaperLib.TopologicalSpace ContinuousMap

universe u

section Theorem31

variable {X : Type*} [TopologicalSpace X] [T0Space X] [ZeroDimensionalSpace X]

omit [T0Space X] [ZeroDimensionalSpace X] in
lemma range_banaschewskiUnit_subset_upsilon0P (P : ClosedSetIdeal X) :
    Set.range (banaschewskiUnit X) ⊆ upsilon0P X P := by
  rintro _ ⟨x, rfl⟩
  rw [mem_upsilon0P_iff]
  intro f _
  rw [banaschewskiOnePointExtend_banaschewskiUnit]
  exact OnePoint.coe_ne_infty (f x)

omit [T0Space X] in
/-- **Theorem 3.1**: For a zero-dimensional $T_0$ space $X$ and a closed-set ideal $\mathcal{P}$,
$X$ is $c_{\mathcal{P}}$-compact if and only if $X = \upsilon_0^{\mathcal{P}}(X)$. -/
theorem theorem_3_1 (P : ClosedSetIdeal X) :
    IsCPCompact X P ↔ Set.range (banaschewskiUnit X) = upsilon0P X P := by
  rw [isCPCompact_iff]
  constructor
  · intro hcp
    refine Subset.antisymm (range_banaschewskiUnit_subset_upsilon0P P) fun p hp ↦ ?_
    by_contra hp_not_range
    have hnot_fix : ¬ IsFixedIdeal (banaschewskiMaximalIdeal p) := by
      rw [isFixedIdeal_iff, isFixedIdeal_banaschewskiMaximalIdeal_iff]
      exact hp_not_range
    let ℱ : Set (Set X) :=
      {Z : Set X | ∃ f ∈ banaschewskiMaximalIdeal p, (f : C(X, ℝ)).zeroSet = Z}
    have hℱ_closed : ∀ F ∈ ℱ, IsClosed F := by
      rintro _ ⟨f, _, rfl⟩
      exact (f : C(X, ℝ)).isClosed_zeroSet
    have hℱ_fip : HasFiniteInterProp X ℱ := by
      rw [hasFiniteInterProp_iff]
      intro s hs
      classical
      choose f hfM hfz using fun F (hF : F ∈ s) ↦ hs hF
      let g : countableRangeSubring X :=
        ∑ F ∈ s.attach, f F.1 F.2 * f F.1 F.2
      have hgM : g ∈ banaschewskiMaximalIdeal p :=
        (banaschewskiMaximalIdeal p).sum_mem fun F _ ↦
          (banaschewskiMaximalIdeal p).mul_mem_left _ (hfM F.1 F.2)
      obtain ⟨x, hxg⟩ := countableRange_zeroSet_nonempty_of_mem_ideal
        (banaschewskiMaximalIdeal_isMaximal p).ne_top hgM
      refine ⟨x, Set.mem_iInter₂.mpr fun F hFs ↦ ?_⟩
      rw [← hfz F hFs]
      change (f F hFs : C(X, ℝ)) x = 0
      have hsum0 : ∑ G ∈ s.attach, ((f G.1 G.2 : C(X, ℝ)) x) ^ 2 = 0 := by
        have : (g : C(X, ℝ)) x = 0 := hxg
        simpa [g, sq] using this
      have hle : ((f F hFs : C(X, ℝ)) x) ^ 2 ≤
          ∑ G ∈ s.attach, ((f G.1 G.2 : C(X, ℝ)) x) ^ 2 :=
        Finset.single_le_sum (fun (G : {F : Set X // F ∈ s}) _ ↦
          sq_nonneg (((f G.1 G.2 : C(X, ℝ)) x))) (Finset.mem_attach s ⟨F, hFs⟩)
      exact sq_eq_zero_iff.mp (le_antisymm (hsum0 ▸ hle) (sq_nonneg _))
    have hℱ_empty : ⋂₀ ℱ = ∅ := by
      ext x
      simp only [Set.mem_sInter, Set.mem_empty_iff_false, iff_false, not_forall]
      by_contra hall
      push Not at hall
      refine hnot_fix ?_
      rw [isFixedIdeal_iff]
      refine ⟨x, fun f hfM ↦ ?_⟩
      exact hall (f : C(X, ℝ)).zeroSet ⟨f, hfM, rfl⟩
    have hℱ_stable : IsCPStable X P ℱ := by
      rw [isCPStable_iff]
      intro g hgP
      have hne_inf : banaschewskiOnePointExtend g p ≠ OnePoint.infty :=
        (mem_upsilon0P_iff (X := X)).mp hp g hgP
      obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.mp hne_inf
      let f : countableRangeSubring X :=
        intCastCountableRange X g - (n : countableRangeSubring X)
      have hfM : f ∈ banaschewskiMaximalIdeal p := by
        rw [mem_banaschewskiMaximalIdeal_iff, mem_closure_iff]
        intro V hVo hpV
        let U : Set (Banaschewski X) :=
          (banaschewskiOnePointExtend g) ⁻¹' (OnePoint.some '' {n})
        have hUo : IsOpen U := by
          dsimp only [U]
          exact (OnePoint.isOpen_image_coe.mpr (isOpen_discrete {n})).preimage
            (banaschewskiOnePointExtend g).continuous
        have hpU : p ∈ U := by
          change banaschewskiOnePointExtend g p ∈ OnePoint.some '' {n}
          exact ⟨n, rfl, hn⟩
        obtain ⟨_, ⟨⟨hxV, hxU⟩, ⟨x, rfl⟩⟩⟩ :=
          mem_closure_iff.mp (denseRange_banaschewskiUnit p) (V ∩ U) (hVo.inter hUo) ⟨hpV, hpU⟩
        have hgx : g x = n := by
          obtain ⟨m, hmn, hmx⟩ := hxU
          rw [Set.mem_singleton_iff] at hmn
          subst hmn
          rw [banaschewskiOnePointExtend_banaschewskiUnit] at hmx
          exact OnePoint.coe_injective hmx.symm
        refine ⟨banaschewskiUnit X x, hxV, ⟨x, ?_, rfl⟩⟩
        change (f : C(X, ℝ)) x = 0
        simp [f, hgx]
      refine ⟨(f : C(X, ℝ)).zeroSet, ⟨f, hfM, rfl⟩, ?_⟩
      refine (Set.finite_singleton (n : ℝ)).isBounded.subset ?_
      rintro _ ⟨x, hxf, rfl⟩
      have hx0 : (f : C(X, ℝ)) x = 0 := hxf
      have hgx : (g x : ℝ) = (n : ℝ) := by
        have : (g x : ℝ) - (n : ℝ) = 0 := by simpa [f] using hx0
        linarith
      exact Set.mem_singleton_iff.mpr hgx
    obtain ⟨x, hx⟩ := hcp ℱ hℱ_closed hℱ_stable hℱ_fip
    rw [hℱ_empty] at hx
    exact hx
  · intro heq ℱ hℱ_closed hℱ_stable hℱ_fip
    rw [isCPStable_iff] at hℱ_stable
    rw [hasFiniteInterProp_iff] at hℱ_fip
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨p, hp⟩ := IsCompact.inter_iInter_nonempty (s := Set.univ) isCompact_univ
      (fun (F : {F : Set X // F ∈ ℱ}) ↦ closure (banaschewskiUnit X '' F.1))
      (fun _ ↦ isClosed_closure)
      fun s ↦ by
        classical
        obtain ⟨x, hx⟩ := hℱ_fip (s.image Subtype.val)
          (by simp only [Finset.coe_image]; rintro _ ⟨a, _, rfl⟩; exact a.2)
        refine ⟨banaschewskiUnit X x, Set.mem_univ _, Set.mem_iInter₂.mpr fun a ha ↦ ?_⟩
        refine subset_closure ⟨x, ?_, rfl⟩
        exact Set.mem_iInter₂.mp hx a.1 (Finset.mem_image_of_mem _ ha)
    have hp_not_range : p ∉ Set.range (banaschewskiUnit X) := by
      rintro ⟨x, rfl⟩
      have hx_all : x ∈ ⋂₀ ℱ := by
        rw [Set.mem_sInter]
        intro F hF
        have hx_mem : x ∈ banaschewskiUnit X ⁻¹' closure (banaschewskiUnit X '' F) :=
          Set.mem_iInter.mp hp.2 ⟨F, hF⟩
        rw [← (isInducing_banaschewskiUnit (X := X)).closure_eq_preimage_closure_image,
          (hℱ_closed F hF).closure_eq] at hx_mem
        exact hx_mem
      rw [hemp] at hx_all
      exact hx_all
    rw [heq] at hp_not_range
    simp only [mem_upsilon0P_iff, not_forall, not_not] at hp_not_range
    obtain ⟨f, hfP, hfp⟩ := hp_not_range
    obtain ⟨F, hF, hbnd⟩ := hℱ_stable f hfP
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hbnd
    obtain ⟨N, hN⟩ := exists_nat_gt R
    let S : Set ℤ := ↑(Finset.Icc (-(N : ℤ)) (N : ℤ))
    have hS_sub : f '' F ⊆ S := by
      rintro _ ⟨x, hxF, rfl⟩
      have hball := Metric.mem_closedBall.mp (hR ⟨x, hxF, rfl⟩)
      rw [dist_zero_right, Real.norm_eq_abs, abs_le] at hball
      have h1 : -(N : ℝ) ≤ (f x : ℝ) := by linarith [hball.1, hN]
      have h2 : (f x : ℝ) ≤ (N : ℝ) := by linarith [hball.2, hN]
      simp only [S, Finset.coe_Icc, Set.mem_Icc]
      refine ⟨?_, ?_⟩
      · exact Int.cast_le.mp (by exact_mod_cast h1)
      · exact Int.cast_le.mp (by exact_mod_cast h2)
    let K : Set (OnePoint ℤ) := ((↑) : ℤ → OnePoint ℤ) '' S
    have hKcl : IsClosed K :=
      OnePoint.isClosed_image_coe.mpr ⟨isClosed_discrete S, Finset.finite_toSet _ |>.isCompact⟩
    have hsubK : banaschewskiUnit X '' F ⊆ (banaschewskiOnePointExtend f) ⁻¹' K := by
      rintro _ ⟨x, hxF, rfl⟩
      simp only [Set.mem_preimage, banaschewskiOnePointExtend_banaschewskiUnit]
      exact ⟨f x, hS_sub ⟨x, hxF, rfl⟩, rfl⟩
    have hpK : p ∈ (banaschewskiOnePointExtend f) ⁻¹' K :=
      closure_minimal hsubK (hKcl.preimage (banaschewskiOnePointExtend f).continuous)
        (Set.mem_iInter.mp hp.2 ⟨F, hF⟩)
    rw [Set.mem_preimage, hfp] at hpK
    obtain ⟨k, _, hk⟩ := hpK
    exact OnePoint.coe_ne_infty k hk

omit [T0Space X] [ZeroDimensionalSpace X] in
/-- Monotonicity of $c_{\mathcal{P}}$-compactness in the closed-set ideal $\mathcal{P}$. -/
theorem isCPCompact_mono {P Q : ClosedSetIdeal X} (hPQ : P ≤ Q) (hP : IsCPCompact X P) :
    IsCPCompact X Q := by
  rw [isCPCompact_iff] at hP ⊢
  intro ℱ hℱ_cl hℱ_Q hℱ_fip
  refine hP ℱ hℱ_cl ?_ hℱ_fip
  rw [isCPStable_iff]
  intro f hfP
  exact (isCPStable_iff (X := X)).mp hℱ_Q f (supportIdeal_mono hPQ hfP)

omit [T0Space X] [ZeroDimensionalSpace X] in
/-- Every $c_{\mathcal{P}}$-compact space is $c_c$-realcompact. -/
theorem IsCPCompact.isCCRealcompact {P : ClosedSetIdeal X} (hP : IsCPCompact X P) :
    IsCCRealcompact X :=
  (isCPCompact_top_iff X).mp (isCPCompact_mono le_top hP)

omit [T0Space X] in
/-- Every zero-dimensional $c_{\mathcal{P}}$-compact space is $c$-realcompact. -/
theorem IsCPCompact.isCRealcompact {P : ClosedSetIdeal X} (hP : IsCPCompact X P) :
    IsCRealcompact X :=
  (theorem_2_3).mp hP.isCCRealcompact

end Theorem31

section Theorem33

/-- **Theorem 3.3** (negative answer to Question 3.2 for set-inclusion minimality): if $X$ is a
non-compact zero-dimensional $T_0$ space and $\mathcal{P}$ is an ideal of closed subsets of $X$
such that $X$ is $c_{\mathcal{P}}$-compact, then there exists a strictly smaller closed-set ideal
$\mathcal{R} < \mathcal{P}$ such that $X$ is $c_{\mathcal{R}}$-compact. -/
theorem theorem_3_3 {X : Type*} [TopologicalSpace X] [T0Space X] [ZeroDimensionalSpace X]
    (hnot_comp : ¬ CompactSpace X) (P : ClosedSetIdeal X) (hP : IsCPCompact X P) :
    ∃ R : ClosedSetIdeal X, R < P ∧ IsCPCompact X R := by
  have heqP : Set.range (banaschewskiUnit X) = upsilon0P X P := (theorem_3_1 P).mp hP
  have hnot_surj : ¬ Function.Surjective (banaschewskiUnit X) := by
    intro hsurj
    have heq_univ : Set.range (banaschewskiUnit X) = Set.univ := hsurj.range_eq
    let e : X ≃ₜ Banaschewski X :=
      ((isDenseEmbedding_banaschewskiUnit.isEmbedding.toHomeomorph).trans
        (Homeomorph.setCongr heq_univ)).trans (Homeomorph.Set.univ (Banaschewski X))
    exact hnot_comp e.symm.compactSpace
  rw [Function.Surjective, not_forall] at hnot_surj
  obtain ⟨p, hp_not_range⟩ := hnot_surj
  have hp_not_u : p ∉ upsilon0P X P := by
    rw [← heqP]; rintro ⟨x, rfl⟩; exact hp_not_range ⟨x, rfl⟩
  simp only [mem_upsilon0P_iff, not_forall, not_not] at hp_not_u
  obtain ⟨f, hfP, hfp⟩ := hp_not_u
  have hex_x : ∃ x : X, f x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hf0 : f = 0 := by ext x; exact hall x
    have hext0 : banaschewskiOnePointExtend f =
        ContinuousMap.const (Banaschewski X) ((0 : ℤ) : OnePoint ℤ) :=
      (banaschewskiOnePointExtend_unique f
        (g := ContinuousMap.const (Banaschewski X) ((0 : ℤ) : OnePoint ℤ))
        fun x ↦ by simp [hf0]).symm
    rw [hext0, ContinuousMap.const_apply] at hfp
    exact OnePoint.coe_ne_infty 0 hfp
  obtain ⟨x, hfx⟩ := hex_x
  let R : ClosedSetIdeal X :=
    { carrier := {D : Set X | D ∈ P ∧ x ∉ D}
      isClosed_of_mem' := fun _ hD ↦ P.isClosed_of_mem hD.1
      empty_mem' := ⟨P.empty_mem, Set.notMem_empty x⟩
      union_mem' := fun _ _ hA hB ↦
        ⟨P.union_mem hA.1 hB.1, not_or.mpr ⟨hA.2, hB.2⟩⟩
      subset_mem' := fun _ _ hA hB hBA ↦
        ⟨P.subset_mem hA.1 hB hBA, fun hxB ↦ hA.2 (hBA hxB)⟩ }
  have hRP_le : R ≤ P := fun _ hD ↦ hD.1
  have hRP_lt : R < P := by
    refine lt_of_le_of_ne hRP_le fun heq ↦ ?_
    let S_f : Set X := closure ((intToRealMap X f).zeroSet)ᶜ
    have hSfP : S_f ∈ P := hfP
    have hSfR : S_f ∈ R := heq ▸ hSfP
    have hx_not_zero : x ∈ ((intToRealMap X f).zeroSet)ᶜ := by
      simp [mem_zeroSet_iff, hfx]
    exact hSfR.2 (subset_closure hx_not_zero)
  refine ⟨R, hRP_lt, (theorem_3_1 R).mpr ?_⟩
  refine Subset.antisymm (range_banaschewskiUnit_subset_upsilon0P R) fun q hqR ↦ ?_
  by_contra hq_not_range
  have hq_not_P : q ∉ upsilon0P X P := by rw [← heqP]; exact hq_not_range
  simp only [mem_upsilon0P_iff, not_forall, not_not] at hq_not_P
  obtain ⟨g, hgP, hgq⟩ := hq_not_P
  have hne : q ≠ banaschewskiUnit X x := fun hqx ↦ hq_not_range ⟨x, hqx.symm⟩
  obtain ⟨W, hWcl, hqW, hxW⟩ := exists_isClopen_mem_of_isOpen
    (isClosed_singleton.isOpen_compl) hne
  let C : Set X := banaschewskiUnit X ⁻¹' W
  have hC : IsClopen C := hWcl.preimage continuous_banaschewskiUnit
  have hxC : x ∉ C := fun hx ↦ hxW hx rfl
  let ψ : C(X, ℤ) := by
    classical
    exact ⟨fun y ↦ if y ∈ C then 1 else 0, by
      have heq : (fun y : X ↦ if y ∈ C then (1 : ℤ) else 0) =
          (fun b : Bool ↦ if b then (1 : ℤ) else 0) ∘ C.boolIndicator := by
        ext y; by_cases hy : y ∈ C <;> simp [Set.boolIndicator, hy]
      rw [heq]
      exact continuous_of_discreteTopology.comp ((continuous_boolIndicator_iff_isClopen C).mpr hC)⟩
  let l : C(X, ℤ) :=
    ⟨fun y ↦ g y * ψ y,
      (continuous_of_discreteTopology (f := fun p : ℤ × ℤ ↦ p.1 * p.2)).comp
        (g.continuous.prodMk ψ.continuous)⟩
  have hl_real_eq : intToRealMap X l = intToRealMap X g * intToRealMap X ψ := by
    ext y
    simp only [intToRealMap_apply, l, ContinuousMap.coe_mk, ContinuousMap.mul_apply, Int.cast_mul]
  have hlP : intToRealMap X l ∈ supportIdeal P := by
    rw [hl_real_eq]
    exact (supportIdeal P).mul_mem_right _ hgP
  have hlR : intToRealMap X l ∈ supportIdeal R := by
    refine ⟨hlP, fun hx_cl ↦ hxC ?_⟩
    have hsubC : ((intToRealMap X l).zeroSet)ᶜ ⊆ C := by
      intro y hy
      by_contra hyC
      have hψ0 : ψ y = 0 := by simp [ψ, hyC]
      have hl0 : (intToRealMap X l) y = 0 := by simp [l, ψ, hyC]
      exact hy hl0
    exact closure_minimal hsubC hC.isClosed hx_cl
  have hagree : Set.EqOn (banaschewskiOnePointExtend l) (banaschewskiOnePointExtend g) W := by
    have hdense_W : W ⊆ closure (W ∩ Set.range (banaschewskiUnit X)) := by
      intro z hzW
      rw [mem_closure_iff_nhds]
      intro V hV
      obtain ⟨w, ⟨y, hyw⟩, ⟨hwV, hwW⟩⟩ := denseRange_banaschewskiUnit.inter_nhds_nonempty
        (Filter.inter_mem hV (hWcl.isOpen.mem_nhds hzW))
      subst hyw
      exact ⟨banaschewskiUnit X y, hwV, hwW, y, rfl⟩
    have hsub_eq : W ∩ Set.range (banaschewskiUnit X) ⊆
        {z : Banaschewski X | banaschewskiOnePointExtend l z = banaschewskiOnePointExtend g z} := by
      rintro _ ⟨hzW, y, rfl⟩
      have hyC : y ∈ C := hzW
      have hψ1 : ψ y = 1 := by simp [ψ, hyC]
      have hly : l y = g y := by simp [l, hψ1]
      simp [banaschewskiOnePointExtend_banaschewskiUnit, hly]
    have hcl_eq : IsClosed
        {z : Banaschewski X | banaschewskiOnePointExtend l z = banaschewskiOnePointExtend g z} :=
      isClosed_eq (banaschewskiOnePointExtend l).continuous
        (banaschewskiOnePointExtend g).continuous
    exact fun z hzW ↦ closure_minimal hsub_eq hcl_eq (hdense_W hzW)
  have hlq : banaschewskiOnePointExtend l q = OnePoint.infty :=
    (hagree hqW).trans hgq
  exact (mem_upsilon0P_iff (X := X)).mp hqR l hlR hlq

end Theorem33

section Theorem34And35

/-- **Theorem 3.4**: For an infinite cardinal $\theta$ and a topological space $X$, $X$ is finally
$\theta$-compact if and only if every family $\mathcal{B}$ of closed subsets of $X$ such that
every subfamily $\mathcal{B}_0 \subseteq \mathcal{B}$ with $|\mathcal{B}_0| < \theta$ has
nonempty intersection satisfies $\bigcap \mathcal{B} \ne \emptyset$. -/
theorem theorem_3_4 {θ : Cardinal.{u}} (_hθ : Cardinal.aleph0 ≤ θ)
    (X : Type u) [TopologicalSpace X] :
    IsFinallyCompact θ X ↔
      ∀ ℬ : Set (Set X), (∀ B ∈ ℬ, IsClosed B) →
        (∀ ℬ₀ : Set (Set X), ℬ₀ ⊆ ℬ → #ℬ₀ < θ → (⋂₀ ℬ₀).Nonempty) →
        (⋂₀ ℬ).Nonempty :=
  isFinallyCompact_iff_forall_isClosed_sInter_nonempty

/-- **Theorem 3.5**: Let $X$ be a zero-dimensional $c$-realcompact space and $\theta$ an
infinite cardinal, and let $\mathcal{P}_\theta$ be the ideal of all closed finally
$\theta$-compact subsets of $X$. Then $X$ is finally $\theta$-compact if and only if $X$ is
$c_{\mathcal{P}_\theta}$-compact. -/
theorem theorem_3_5 {θ : Cardinal.{u}} (hθ : Cardinal.aleph0 ≤ θ)
    (X : Type u) [TopologicalSpace X] [ZeroDimensionalSpace X]
    (hc : IsCRealcompact X) :
    IsFinallyCompact θ X ↔ IsCPCompact X (ClosedSetIdeal.finallyCompact θ hθ X) := by
  constructor
  · intro hfin
    have htop : ClosedSetIdeal.finallyCompact θ hθ X = ⊤ := by
      refine ClosedSetIdeal.ext (Set.ext fun A ↦ ?_)
      change A ∈ ClosedSetIdeal.finallyCompact θ hθ X ↔ A ∈ (⊤ : ClosedSetIdeal X)
      rw [ClosedSetIdeal.mem_finallyCompact_iff]
      exact ⟨fun h ↦ h.1, fun hA ↦ ⟨hA, hfin.isClosed_subtype hA⟩⟩
    rw [htop, isCPCompact_top_iff]
    exact (theorem_2_3).mpr hc
  · intro hcp
    rw [isCPCompact_iff] at hcp
    by_contra hnot_fin
    rw [theorem_3_4 hθ] at hnot_fin
    push Not at hnot_fin
    obtain ⟨ℬ, hℬ_cl, hℬ_sub, hℬ_empty⟩ := hnot_fin
    let 𝒟 : Set (Set X) :=
      {D : Set X | ∃ ℬ₀ : Set (Set X), ℬ₀ ⊆ ℬ ∧ #ℬ₀ < θ ∧ ⋂₀ ℬ₀ = D}
    have h𝒟_cl : ∀ D ∈ 𝒟, IsClosed D := by
      rintro _ ⟨ℬ₀, hℬ₀, _, rfl⟩
      exact isClosed_sInter fun B hB ↦ hℬ_cl B (hℬ₀ hB)
    have h𝒟_empty : ⋂₀ 𝒟 = ∅ := by
      ext x
      simp only [Set.mem_sInter, Set.mem_empty_iff_false, iff_false, not_forall]
      have hx_not : x ∉ ⋂₀ ℬ := by rw [hℬ_empty]; simp
      simp only [Set.mem_sInter, not_forall] at hx_not
      obtain ⟨B, hBℬ, hxB⟩ := hx_not
      refine ⟨B, ⟨{B}, Set.singleton_subset_iff.mpr hBℬ, ?_, Set.sInter_singleton B⟩, hxB⟩
      simpa using lt_of_lt_of_le one_lt_aleph0 hθ
    have h𝒟_fip : HasFiniteInterProp X 𝒟 := by
      rw [hasFiniteInterProp_iff]
      intro s hs
      classical
      choose ℬ₀ hℬ₀_sub hℬ₀_card hℬ₀_eq using fun D (hD : D ∈ s) ↦ hs hD
      let ℬ₀' : Set X → Set (Set X) := fun D ↦ if hD : D ∈ s then ℬ₀ D hD else ∅
      let ℬ_all : Set (Set X) := ⋃ D ∈ s, ℬ₀' D
      have hℬ_all_sub : ℬ_all ⊆ ℬ := by
        intro B hB
        simp only [ℬ_all, Set.mem_iUnion, exists_prop] at hB
        obtain ⟨D, hDs, hBD⟩ := hB
        simp only [ℬ₀', hDs, ↓reduceDIte] at hBD
        exact hℬ₀_sub D hDs hBD
      have hℬ_all_card : #ℬ_all < θ := by
        have hfin_lt : ∀ t : Finset (Set X),
            (∀ D ∈ t, #(ℬ₀' D) < θ) → #(⋃ D ∈ t, ℬ₀' D) < θ := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            intro _
            have hemp : (⋃ D ∈ (∅ : Finset (Set X)), ℬ₀' D) = ∅ := by simp
            rw [hemp]
            simpa using lt_of_lt_of_le aleph0_pos hθ
          | @insert a t' _ ih =>
            intro hlt
            have hunion : (⋃ D ∈ insert a t', ℬ₀' D) = ℬ₀' a ∪ ⋃ D ∈ t', ℬ₀' D := by
              ext B; simp [or_comm]
            rw [hunion]
            exact lt_of_le_of_lt (mk_union_le _ _)
              (add_lt_of_lt hθ (hlt a (Finset.mem_insert_self a t'))
                (ih fun D hDt' ↦ hlt D (Finset.mem_insert_of_mem hDt')))
        refine hfin_lt s fun D hDs ↦ ?_
        simp only [ℬ₀', hDs, ↓reduceDIte]
        exact hℬ₀_card D hDs
      obtain ⟨x, hx⟩ := hℬ_sub ℬ_all hℬ_all_sub hℬ_all_card
      refine ⟨x, Set.mem_iInter₂.mpr fun D hDs ↦ ?_⟩
      rw [← hℬ₀_eq D hDs]
      refine Set.mem_sInter.mpr fun B hBD ↦ ?_
      apply hx B
      simp only [ℬ_all, Set.mem_iUnion, exists_prop]
      refine ⟨D, hDs, ?_⟩
      simp only [ℬ₀', hDs, ↓reduceDIte]
      exact hBD
    have h𝒟_stable : IsCPStable X (ClosedSetIdeal.finallyCompact θ hθ X) 𝒟 := by
      rw [isCPStable_iff]
      intro f hfP
      let K : Set X := closure ((intToRealMap X f).zeroSet)ᶜ
      have hK_fin : IsFinallyCompact θ ↥K :=
        ((ClosedSetIdeal.mem_finallyCompact_iff (θ := θ) (hθ := hθ) (X := X)).mp hfP).2
      rw [isFinallyCompact_subtype_iff] at hK_fin
      let 𝒰 : Set (Set X) := compl '' ℬ
      have hK_cov : K ⊆ ⋃₀ 𝒰 := by
        intro x _
        have hx_not : x ∉ ⋂₀ ℬ := by rw [hℬ_empty]; simp
        simp only [Set.mem_sInter, not_forall] at hx_not
        obtain ⟨B, hBℬ, hxB⟩ := hx_not
        exact Set.mem_sUnion.mpr ⟨Bᶜ, ⟨B, hBℬ, rfl⟩, hxB⟩
      obtain ⟨𝒱, h𝒱𝒰, h𝒱_card, hK_sub⟩ := hK_fin 𝒰
        (by rintro _ ⟨B, hBℬ, rfl⟩; exact (hℬ_cl B hBℬ).isOpen_compl) hK_cov
      choose g hgℬ hgeq using fun U (hU : U ∈ 𝒱) ↦ h𝒱𝒰 hU
      let ℬ₀ : Set (Set X) := Set.range fun U : 𝒱 ↦ g U.1 U.2
      have hℬ₀_sub : ℬ₀ ⊆ ℬ := by rintro _ ⟨U, rfl⟩; exact hgℬ U.1 U.2
      have hℬ₀_card : #ℬ₀ < θ := lt_of_le_of_lt mk_range_le h𝒱_card
      let D₀ : Set X := ⋂₀ ℬ₀
      refine ⟨D₀, ⟨ℬ₀, hℬ₀_sub, hℬ₀_card, rfl⟩, ?_⟩
      have hD₀_zero : D₀ ⊆ (intToRealMap X f).zeroSet := by
        intro x hxD₀
        by_contra hx_not_zero
        have hxK : x ∈ K := subset_closure hx_not_zero
        obtain ⟨U, hU𝒱, hxU⟩ := Set.mem_sUnion.mp (hK_sub hxK)
        have hxgU : x ∈ g U hU𝒱 := hxD₀ (g U hU𝒱) ⟨⟨U, hU𝒱⟩, rfl⟩
        rw [← hgeq U hU𝒱] at hxU
        exact hxU hxgU
      refine (Set.finite_singleton (0 : ℝ)).isBounded.subset ?_
      rintro _ ⟨x, hxD₀, rfl⟩
      have hfx0 : (intToRealMap X f) x = 0 := hD₀_zero hxD₀
      rw [intToRealMap_apply] at hfx0
      exact Set.mem_singleton_iff.mpr hfx0
    obtain ⟨x, hx⟩ := hcp 𝒟 h𝒟_cl h𝒟_stable h𝒟_fip
    rw [h𝒟_empty] at hx
    exact hx

/-- **Corollary to Theorem 3.5** (Lindelöf case $\theta = \aleph_1$): a zero-dimensional
$c$-realcompact space $X$ is Lindelöf if and only if $X$ is $c_{\alpha}$-compact, where $\alpha$
is the ideal of all closed Lindelöf subsets of $X$. -/
theorem corollary_3_5_lindelof (X : Type u) [TopologicalSpace X]
    [ZeroDimensionalSpace X] (hc : IsCRealcompact X) :
    LindelofSpace X ↔ IsCPCompact X (ClosedSetIdeal.lindelof X) := by
  rw [← isFinallyCompact_aleph1_iff_lindelofSpace,
    ← ClosedSetIdeal.finallyCompact_aleph1_eq_lindelof]
  exact theorem_3_5 (Order.le_succ Cardinal.aleph0) X hc

end Theorem34And35

section Examples

/-- The space $[0, \omega_1)$ (`FirstUncountableOrdinal`) is not $c_c$-realcompact (and hence not
$c$-realcompact). -/
theorem not_isCCRealcompact_firstUncountableOrdinal :
    ¬ IsCCRealcompact FirstUncountableOrdinal := by
  intro hcc
  have hcc_sp : CountablyCompactSpace FirstUncountableOrdinal :=
    countablyCompactSpace_firstUncountableOrdinal
  have hps : IsPseudocompact FirstUncountableOrdinal :=
    IsPseudocompact.of_countablyCompactSpace
  exact not_compactSpace_firstUncountableOrdinal (theorem_2_4_2 FirstUncountableOrdinal hps hcc)

/-- The space $[0, \omega_1)$ (`FirstUncountableOrdinal`) is zero-dimensional. -/
theorem zeroDimensionalSpace_firstUncountableOrdinal :
    ZeroDimensionalSpace FirstUncountableOrdinal := by
  refine ZeroDimensionalSpace.of_hasBasis fun x ↦ ?_
  refine ⟨{s : Set FirstUncountableOrdinal // IsClopen s ∧ x ∈ s},
    fun _ ↦ True, fun s ↦ s.1, fun s _ ↦ s.2.1, Filter.hasBasis_iff.mpr fun U ↦ ?_⟩
  refine ⟨fun hU ↦ ?_, fun ⟨s, _, hsU⟩ ↦ Filter.mem_of_superset (s.2.1.isOpen.mem_nhds s.2.2) hsU⟩
  have h0_lt : (0 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    exact Ordinal.omega_pos 1
  have h1_lt : (1 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_one]
    exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans (by simp)
  let x₀ : FirstUncountableOrdinal := ⟨0, h0_lt⟩
  let x₁ : FirstUncountableOrdinal := ⟨1, h1_lt⟩
  rcases eq_or_ne x x₀ with rfl | hne
  · refine ⟨⟨Set.Iic x₀, ⟨isClosed_Iic, ?_⟩, Set.mem_Iic.mpr le_rfl⟩, trivial, fun y hy ↦ ?_⟩
    · have heq : Set.Iic x₀ = Set.Iio x₁ := by
        ext y
        simp only [Set.mem_Iic, Set.mem_Iio]
        rw [← Subtype.coe_le_coe, ← Subtype.coe_lt_coe]
        change y.1 ≤ (0 : Ordinal.{0}) ↔ y.1 < (1 : Ordinal.{0})
        constructor
        · intro hy0
          have heq0 : y.1 = 0 := nonpos_iff_eq_zero.mp hy0
          rw [heq0]
          exact zero_lt_one
        · intro hy1
          by_contra hy_pos
          push Not at hy_pos
          exact not_lt_of_ge (Order.one_le_iff_pos.mpr hy_pos) hy1
      rw [heq]
      exact isOpen_Iio
    · have hy0 : y = x₀ :=
        le_antisymm hy (Subtype.coe_le_coe.mp (zero_le : (0 : Ordinal.{0}) ≤ y.1))
      exact hy0 ▸ mem_of_mem_nhds hU
  · have hlt_x : x₀ < x :=
      lt_of_le_of_ne (Subtype.coe_le_coe.mp (zero_le : (0 : Ordinal.{0}) ≤ x.1)) hne.symm
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    have hex_Ioc : ∀ W : Set FirstUncountableOrdinal, IsOpen W → x ∈ W →
        ∃ a < x, Set.Ioc a x ⊆ W := by
      intro W hWo hxW
      rw [isOpen_iff_generate_intervals] at hWo
      induction hWo with
      | basic S hS =>
        rcases hS with ⟨c, rfl | rfl⟩
        · exact ⟨c, hxW, fun _ hy ↦ hy.1⟩
        · exact ⟨x₀, hlt_x, fun _ hy ↦ lt_of_le_of_lt hy.2 hxW⟩
      | univ => exact ⟨x₀, hlt_x, fun _ _ ↦ trivial⟩
      | inter S₁ S₂ _ _ ih1 ih2 =>
        obtain ⟨a₁, ha₁, hsub₁⟩ := ih1 hxW.1
        obtain ⟨a₂, ha₂, hsub₂⟩ := ih2 hxW.2
        refine ⟨max a₁ a₂, max_lt ha₁ ha₂, fun y hy ↦ ⟨hsub₁ ⟨?_, hy.2⟩, hsub₂ ⟨?_, hy.2⟩⟩⟩
        · exact lt_of_le_of_lt (le_max_left a₁ a₂) hy.1
        · exact lt_of_le_of_lt (le_max_right a₁ a₂) hy.1
      | sUnion 𝒮 _ ih =>
        obtain ⟨S, hS𝒮, hxS⟩ := Set.mem_sUnion.mp hxW
        obtain ⟨a, ha, hsub⟩ := ih S hS𝒮 hxS
        exact ⟨a, ha, fun y hy ↦ Set.mem_sUnion.mpr ⟨S, hS𝒮, hsub hy⟩⟩
    obtain ⟨a, hax, haV⟩ := hex_Ioc V hVo hxV
    let succOrd : FirstUncountableOrdinal → FirstUncountableOrdinal := fun y ↦
      ⟨Order.succ y.1, by
        rw [Set.mem_Iio, Cardinal.lt_ord, Order.succ_eq_add_one, Ordinal.card_add, Ordinal.card_one]
        exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) (Cardinal.lt_ord.mp y.2)
          ((Cardinal.natCast_lt_aleph0 (n := 1)).trans (by simp))⟩
    refine ⟨⟨Set.Ioc a x, ⟨?_, ?_⟩, ⟨hax, le_rfl⟩⟩, trivial, fun y hy ↦ hVU (haV hy)⟩
    · have heq : Set.Ioc a x = Set.Icc (succOrd a) x := by
        ext y
        simp only [Set.mem_Ioc, Set.mem_Icc]
        rw [← Subtype.coe_lt_coe, ← Subtype.coe_le_coe]
        exact and_congr_left' Order.succ_le_iff.symm
      rw [heq]
      exact isClosed_Icc
    · have heq : Set.Ioc a x = Set.Ioo a (succOrd x) := by
        ext y
        simp only [Set.mem_Ioc, Set.mem_Ioo]
        rw [← Subtype.coe_le_coe, ← Subtype.coe_lt_coe]
        exact and_congr_right' Order.lt_succ_iff.symm
      rw [heq]
      exact isOpen_Ioo

/-- The space $[0, \omega_1)$ (`FirstUncountableOrdinal`) is not $c$-realcompact. -/
theorem not_isCRealcompact_firstUncountableOrdinal :
    ¬ IsCRealcompact FirstUncountableOrdinal := by
  have : ZeroDimensionalSpace FirstUncountableOrdinal :=
    zeroDimensionalSpace_firstUncountableOrdinal
  intro hc
  exact not_isCCRealcompact_firstUncountableOrdinal ((theorem_2_3).mpr hc)

/-- The space $[0, \omega_1)$ (`FirstUncountableOrdinal`) is finally $\omega_2$-compact. -/
theorem isFinallyCompact_firstUncountableOrdinal :
    IsFinallyCompact (Cardinal.aleph 2) FirstUncountableOrdinal := by
  intro 𝒰 h𝒰
  classical
  have hex : ∀ x : FirstUncountableOrdinal, ∃ U ∈ 𝒰, x ∈ U := by
    intro x
    have hx : x ∈ ⋃₀ 𝒰 := by rw [h𝒰.sUnion_eq_univ]; trivial
    exact Set.mem_sUnion.mp hx
  choose U hU𝒰 hxU using hex
  refine ⟨Set.range U, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact hU𝒰 x
  · have hcard_le : #(Set.range U) ≤ #FirstUncountableOrdinal := mk_range_le
    have hcard_lt : #FirstUncountableOrdinal < Cardinal.aleph 2 := by
      rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_aleph, Ordinal.lift_one]
      exact Cardinal.aleph_lt_aleph.mpr one_lt_two
    exact lt_of_le_of_lt hcard_le hcard_lt
  · ext x
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    exact ⟨x, hxU x⟩

end Examples

end Papers.arxiv_2007_05210
