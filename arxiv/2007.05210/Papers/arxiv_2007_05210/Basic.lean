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

public import PaperLib.Topology.Compactification.Banaschewski
public import PaperLib.Topology.ContinuousMap.CountableRange
public import PaperLib.Topology.ContinuousMap.SupportIdeal

/-!
# Basic Definitions and Intrinsic Characterization of $c$-Realcompact Spaces

This module formalizes the foundational definitions and Theorems 2.1, 2.2, and 2.3 of
Acharyya, Bharati, and Deb Ray (*Intrinsic characterizations of $C$-realcompact spaces*,
`arXiv:2007.05210v1`):

- $c$-stable families of subsets (`IsCStable`) and $c_c$-realcompact spaces (`IsCCRealcompact`);
- $c_{\mathcal{P}}$-stable families (`IsCPStable`), $c_{\mathcal{P}}$-compact spaces
  (`IsCPCompact`), and the subspaces $\upsilon_0^{\mathcal{P}}(X)$ (`upsilon0P`) and
  $\upsilon_0(X)$ (`upsilon0`) of the Banaschewski compactification $\beta_0 X$;
- Theorem 2.1 (`theorem_2_1`): Karamzadeh--Keshtkar characterization of infinitely large residue
  classes $|M(f)|$ in $C_c(X)/M$;
- Theorem 2.2 (`theorem_2_2`): equivalence between realness of $M_c^p$, non-attainability of
  $\omega$ by $f^*(p)$ for $f \in C(X, \mathbb{Z})$, and non-infinitely-largeness of $|M_c^p(f)|$;
- Theorem 2.3 (`theorem_2_3`): equivalence of $c_c$-realcompactness and $c$-realcompactness for
  zero-dimensional $T_0$ spaces.
-/

public section

namespace Papers.arxiv_2007_05210

open Filter Set Topology TopologicalSpace ContinuousMap

section Definitions

variable (X : Type*) [TopologicalSpace X]

/-- Cast a continuous integer-valued function $f \in C(X, \mathbb{Z})$ to $C(X, \mathbb{R})$. -/
def intToRealMap (f : C(X, ℤ)) : C(X, ℝ) :=
  ⟨fun x ↦ (f x : ℝ), continuous_of_discreteTopology.comp f.continuous⟩

@[simp]
theorem intToRealMap_apply (f : C(X, ℤ)) (x : X) :
    intToRealMap X f x = (f x : ℝ) := by
  unfold intToRealMap
  rfl

/-- A family $\mathcal{F}$ of subsets of $X$ is *$c$-stable* if for every $f \in C(X, \mathbb{Z})$
there exists $F \in \mathcal{F}$ on which $f$ is bounded. -/
def IsCStable (ℱ : Set (Set X)) : Prop :=
  ∀ f : C(X, ℤ), ∃ F ∈ ℱ, Bornology.IsBounded ((fun x ↦ (f x : ℝ)) '' F)

@[simp, grind =]
theorem isCStable_iff {ℱ : Set (Set X)} :
    IsCStable X ℱ ↔ ∀ f : C(X, ℤ), ∃ F ∈ ℱ, Bornology.IsBounded ((fun x ↦ (f x : ℝ)) '' F) :=
  Iff.rfl

/-- A family $\mathcal{F}$ of subsets of $X$ has the finite intersection property. -/
def HasFiniteInterProp (ℱ : Set (Set X)) : Prop :=
  ∀ s : Finset (Set X), (↑s : Set (Set X)) ⊆ ℱ → (⋂ F ∈ s, F).Nonempty

omit [TopologicalSpace X] in
@[simp, grind =]
theorem hasFiniteInterProp_iff {ℱ : Set (Set X)} :
    HasFiniteInterProp X ℱ ↔
      ∀ s : Finset (Set X), (↑s : Set (Set X)) ⊆ ℱ → (⋂ F ∈ s, F).Nonempty :=
  Iff.rfl

/-- A topological space $X$ is *$c_c$-realcompact* if every $c$-stable family of closed subsets
of $X$ with the finite intersection property has nonempty intersection. -/
def IsCCRealcompact : Prop :=
  ∀ ℱ : Set (Set X), (∀ F ∈ ℱ, IsClosed F) → IsCStable X ℱ → HasFiniteInterProp X ℱ →
    (⋂₀ ℱ).Nonempty

@[simp, grind =]
theorem isCCRealcompact_iff :
    IsCCRealcompact X ↔
      ∀ ℱ : Set (Set X), (∀ F ∈ ℱ, IsClosed F) → IsCStable X ℱ → HasFiniteInterProp X ℱ →
        (⋂₀ ℱ).Nonempty :=
  Iff.rfl

/-- For an ideal of closed sets $\mathcal{P}$ on $X$, a family $\mathcal{F}$ of subsets of $X$
is *$c_{\mathcal{P}}$-stable* if for every $f \in C(X, \mathbb{Z}) \cap C_{\mathcal{P}}(X)$ there
exists $F \in \mathcal{F}$ on which $f$ is bounded. -/
def IsCPStable (P : ClosedSetIdeal X) (ℱ : Set (Set X)) : Prop :=
  ∀ f : C(X, ℤ), intToRealMap X f ∈ supportIdeal P →
    ∃ F ∈ ℱ, Bornology.IsBounded ((fun x ↦ (f x : ℝ)) '' F)

@[simp, grind =]
theorem isCPStable_iff {P : ClosedSetIdeal X} {ℱ : Set (Set X)} :
    IsCPStable X P ℱ ↔
      ∀ f : C(X, ℤ), intToRealMap X f ∈ supportIdeal P →
        ∃ F ∈ ℱ, Bornology.IsBounded ((fun x ↦ (f x : ℝ)) '' F) :=
  Iff.rfl

/-- A topological space $X$ is *$c_{\mathcal{P}}$-compact* if every $c_{\mathcal{P}}$-stable
family of closed subsets of $X$ with the finite intersection property has nonempty intersection. -/
def IsCPCompact (P : ClosedSetIdeal X) : Prop :=
  ∀ ℱ : Set (Set X), (∀ F ∈ ℱ, IsClosed F) → IsCPStable X P ℱ → HasFiniteInterProp X ℱ →
    (⋂₀ ℱ).Nonempty

@[simp, grind =]
theorem isCPCompact_iff {P : ClosedSetIdeal X} :
    IsCPCompact X P ↔
      ∀ ℱ : Set (Set X), (∀ F ∈ ℱ, IsClosed F) → IsCPStable X P ℱ → HasFiniteInterProp X ℱ →
        (⋂₀ ℱ).Nonempty :=
  Iff.rfl

/-- The subspace $\upsilon_0^{\mathcal{P}}(X) = \{p \in \beta_0 X : \forall f \in C(X, \mathbb{Z})
\cap C_{\mathcal{P}}(X),\, f^*(p) \ne \omega\}$. -/
def upsilon0P (P : ClosedSetIdeal X) : Set (Banaschewski X) :=
  {p : Banaschewski X | ∀ f : C(X, ℤ), intToRealMap X f ∈ supportIdeal P →
    banaschewskiOnePointExtend f p ≠ OnePoint.infty}

@[simp, grind =]
theorem mem_upsilon0P_iff {P : ClosedSetIdeal X} {p : Banaschewski X} :
    p ∈ upsilon0P X P ↔
      ∀ f : C(X, ℤ), intToRealMap X f ∈ supportIdeal P →
        banaschewskiOnePointExtend f p ≠ OnePoint.infty :=
  Iff.rfl

/-- The subspace $\upsilon_0(X) = \{p \in \beta_0 X : \forall f \in C(X, \mathbb{Z}),\,
f^*(p) \ne \omega\}$. -/
def upsilon0 : Set (Banaschewski X) :=
  {p : Banaschewski X | ∀ f : C(X, ℤ), banaschewskiOnePointExtend f p ≠ OnePoint.infty}

@[simp, grind =]
theorem mem_upsilon0_iff {p : Banaschewski X} :
    p ∈ upsilon0 X ↔ ∀ f : C(X, ℤ), banaschewskiOnePointExtend f p ≠ OnePoint.infty :=
  Iff.rfl

/-- When $\mathcal{P} = \top$ is the ideal of all closed sets, $\upsilon_0^{\top}(X) =
\upsilon_0(X)$. -/
theorem upsilon0P_top_eq_upsilon0 : upsilon0P X ⊤ = upsilon0 X := by
  ext p
  simp only [upsilon0P, upsilon0, supportIdeal_top, Submodule.mem_top, forall_true_left,
    Set.mem_ofPred_eq]

/-- When $\mathcal{P} = \top$, $c_{\top}$-stability coincides with $c$-stability. -/
theorem isCPStable_top_iff (ℱ : Set (Set X)) : IsCPStable X ⊤ ℱ ↔ IsCStable X ℱ := by
  simp only [IsCPStable, IsCStable, supportIdeal_top, Submodule.mem_top, forall_true_left]

/-- When $\mathcal{P} = \top$, $c_{\top}$-compactness coincides with $c_c$-realcompactness. -/
theorem isCPCompact_top_iff : IsCPCompact X ⊤ ↔ IsCCRealcompact X := by
  simp only [IsCPCompact, IsCCRealcompact, isCPStable_top_iff]

end Definitions

section Section2Theorems

/-- **Theorem 2.1** (Karamzadeh--Keshtkar Proposition 2.3): for a maximal ideal $M$ of $C_c(X)$
and $f \in C_c(X)$, $|M(f)|$ is infinitely large in $C_c(X)/M$ if and only if $f$ is unbounded
on $Z(g)$ for every $g \in M$. -/
theorem theorem_2_1 {X : Type*} [TopologicalSpace X]
    {M : Ideal (countableRangeSubring X)} (hM : M.IsMaximal) (f : countableRangeSubring X) :
    IsInfinitelyLargeQuotient M (quotientAbs M (Ideal.Quotient.mk M f)) ↔
      ∀ g ∈ M, ¬ Bornology.IsBounded ((f : X → ℝ) '' (g : C(X, ℝ)).zeroSet) :=
  isInfinitelyLarge_quotientAbs_iff_forall_zeroSet_unbounded hM f

/-- **Theorem 2.2**: for a zero-dimensional $T_0$ space $X$ and $p \in \beta_0 X$, the following
are equivalent:
1. the maximal ideal $M_c^p$ of $C_c(X)$ is real ($C_c(X)/M_c^p \simeq+* \mathbb{R}$);
2. $f^*(p) \ne \omega$ in $\mathbb{Z}^*$ for every $f \in C(X, \mathbb{Z})$;
3. $|M_c^p(f)|$ is not infinitely large in $C_c(X)/M_c^p$ for every $f \in C(X, \mathbb{Z})$. -/
theorem theorem_2_2 {X : Type*} [TopologicalSpace X]
    (p : Banaschewski X) :
    List.TFAE [
      Nonempty ((countableRangeSubring X ⧸ banaschewskiMaximalIdeal p) ≃+* ℝ),
      ∀ f : C(X, ℤ), banaschewskiOnePointExtend f p ≠ OnePoint.infty,
      ∀ f : C(X, ℤ), ¬ IsInfinitelyLargeQuotient (banaschewskiMaximalIdeal p)
        (quotientAbs (banaschewskiMaximalIdeal p)
          (Ideal.Quotient.mk (banaschewskiMaximalIdeal p) (intCastCountableRange X f)))
    ] :=
  isRealMaximalIdeal_banaschewskiMaximalIdeal_tfae p

/-- **Theorem 2.3**: a zero-dimensional space $X$ is $c_c$-realcompact if and only if it is
$c$-realcompact. -/
theorem theorem_2_3 {X : Type*} [TopologicalSpace X] [ZeroDimensionalSpace X] :
    IsCCRealcompact X ↔ IsCRealcompact X := by
  constructor
  · intro hcc
    by_contra hnot_c
    rw [isCRealcompact_iff] at hnot_c
    push Not at hnot_c
    obtain ⟨M, hM, hreal, hnot_fix⟩ := hnot_c
    obtain ⟨p, rfl, _⟩ := existsUnique_banaschewskiMaximalIdeal_eq hM
    rw [isFixedIdeal_iff] at hnot_fix
    have hp_not_range : p ∉ Set.range (banaschewskiUnit X) := by
      rw [← isFixedIdeal_banaschewskiMaximalIdeal_iff]
      exact hnot_fix
    let ℱ : Set (Set X) :=
      {Z : Set X | ∃ f ∈ banaschewskiMaximalIdeal p, (f : C(X, ℝ)).zeroSet = Z}
    have hℱ_closed : ∀ F ∈ ℱ, IsClosed F := by
      rintro _ ⟨f, _, rfl⟩
      exact (f : C(X, ℝ)).isClosed_zeroSet
    have hℱ_fip : HasFiniteInterProp X ℱ := by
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
      refine hnot_fix ⟨x, fun f hfM ↦ ?_⟩
      exact hall (f : C(X, ℝ)).zeroSet ⟨f, hfM, rfl⟩
    have hℱ_stable : IsCStable X ℱ := by
      intro g
      have h13 := (theorem_2_2 p).out 1 3
      have hnot_inf := h13.mp hreal g
      have hex_bdd : ∃ f ∈ banaschewskiMaximalIdeal p,
          Bornology.IsBounded
            ((intCastCountableRange X g : X → ℝ) '' (f : C(X, ℝ)).zeroSet) := by
        by_contra hall
        push Not at hall
        exact hnot_inf ((theorem_2_1 (banaschewskiMaximalIdeal_isMaximal p)
          (intCastCountableRange X g)).mpr hall)
      obtain ⟨f, hfM, hbnd⟩ := hex_bdd
      refine ⟨(f : C(X, ℝ)).zeroSet, ⟨f, hfM, rfl⟩, ?_⟩
      simpa only [coe_intCastCountableRange_apply] using hbnd
    obtain ⟨x, hx⟩ := hcc ℱ hℱ_closed hℱ_stable hℱ_fip
    rw [hℱ_empty] at hx
    exact hx
  · intro hc ℱ hℱ_closed hℱ_stable hℱ_fip
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨p, hp⟩ := IsCompact.inter_iInter_nonempty (s := Set.univ) isCompact_univ
      (fun (F : {F : Set X // F ∈ ℱ}) ↦ closure (banaschewskiUnit X '' F.1))
      (fun _ ↦ isClosed_closure)
      fun s ↦ by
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
    have hnot_fix : ¬ IsFixedIdeal (banaschewskiMaximalIdeal p) := by
      rw [isFixedIdeal_iff, isFixedIdeal_banaschewskiMaximalIdeal_iff]
      exact hp_not_range
    have hnot_real : ¬ Nonempty ((countableRangeSubring X ⧸ banaschewskiMaximalIdeal p) ≃+* ℝ) := by
      rw [isCRealcompact_iff] at hc
      exact fun hreal ↦ hnot_fix (hc (banaschewskiMaximalIdeal p)
        (banaschewskiMaximalIdeal_isMaximal p) hreal)
    have hnot_all_fin : ¬ ∀ f : C(X, ℤ), banaschewskiOnePointExtend f p ≠ OnePoint.infty := by
      have h21 := (theorem_2_2 p).out 2 1
      exact fun hfin ↦ hnot_real (h21.mp hfin)
    push Not at hnot_all_fin
    obtain ⟨f, hfp⟩ := hnot_all_fin
    obtain ⟨F, hF, hbnd⟩ := hℱ_stable f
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

end Section2Theorems

end Papers.arxiv_2007_05210
