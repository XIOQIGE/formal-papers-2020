module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Huber, "Generating from the Strauss
   Process using stitching", arXiv:2012.08665 (v1), https://arxiv.org/abs/2012.08665. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08665.StraussModel
public import Papers.arxiv_2012_08665.BaseStitching
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Strauss and Ising Base Stitching Algorithms (`arXiv:2012.08665`, Section 3 & Section 4)

This module formalizes the two concrete domain instantiations of `AR-stitch-base` in Section 3 of
Mark Huber, *"Generating from the Strauss Process using stitching"* (`arXiv:2012.08665v1`,
lines 386–443), together with the boundary strip-filtering optimization in Section 4
(lines 508–559):

1. **Strauss process (`Strauss-AR-stitch-base`, Section 3.1, lines 390–413)**:
   - Cross-region close-pair count `straussCrossClosePairCount` and stitching penalty
     `straussCrossDensity` ($h_{S_1, S_2}(X_1, X_2) = \gamma^c$ where $c$ counts pairs within
     distance $r$ across $S_1 \times S_2$).
   - Disjoint-region union `straussCombine` (`PointConfig.spliceFin ![S₁, S₂] ![ω₁, ω₂]`),
     measure preservation `map_straussCombine_straussRefMeasure_prod`, and exact density
     factorization `straussDensity_straussCombine`.
   - Leaf stopping threshold bound `exp_neg_five_le_integral_straussDensity`
     ($\lambda \cdot \mathrm{Leb}(S) \le 5 \implies Z_h \ge e^{-5} > 0$).
   - Strip-filtering boundary lemmas `straussCrossClosePairCount_eq_zero_of_dist_gt` and
     `straussCrossClosePairCount_eq_strip` (lines 546–549).
   - Spatial partition tree `StraussRegionTree`, translation `StraussRegionTree.toStitchBaseTree`,
     exact Gibbs specification theorem `map_straussStitchBaseOutput_eq_gibbsSpecMeasure`, and a
     concrete depth-6 bisection witness on $[0, 1]^2$ for $\lambda = 200$.
2. **Ferromagnetic Ising / Potts model (`Ising-AR-stitch-base`, Section 3.2, lines 414–443)**:
   - Uniform reference measure `isingColoringMeasure` over vertex colorings $U \to C$,
     internal disagreement count `isingDisagreementCount`, and unnormalized density
     `isingDensity` ($f(x) = \exp(-2\beta c(x))$).
   - Graph cut combination `isingCombine`, cut-crossing disagreement count
     `isingCutDisagreementCount`, stitching penalty `isingCutDensity`, and exact factorization
     `isingDensity_isingCombine`.
   - Recursive vertex cut tree `IsingCutTree`, translation `IsingCutTree.toStitchBaseTree`,
     exact target distribution theorem `map_isingStitchBaseOutput_eq_rejectionTargetMeasure`,
     and a concrete 4-cycle $C_4$ witness.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_08665

/-! ### 1. Section 3.1: `Strauss-AR-stitch-base(λ, r, γ, S)` -/

section StraussStitchBase

/-- Extended-nonnegative count of cross-boundary close pairs $(x_1, x_2) \in (\omega_1 \cap S_1)
\times (\omega_2 \cap S_2)$ with $\mathrm{dist}(x_1, x_2) \le r$ (Section 3.1, line 406). -/
def straussCrossClosePairCount {d : ℕ} (r : ℝ)
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  boundaryPairEnergy (straussPairPotential r) S₁ ω₁ (ω₂.window S₂)

theorem straussCrossClosePairCount_def {d : ℕ} (r : ℝ)
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussCrossClosePairCount r S₁ S₂ ω₁ ω₂ =
      boundaryPairEnergy (straussPairPotential r) S₁ ω₁ (ω₂.window S₂) := rfl

/-- Cross-boundary stitching penalty $h_{S_1, S_2}(X_1, X_2) = \gamma^c \in [0, 1]$
(Section 3.1, lines 394 & 408). -/
def straussCrossDensity {d : ℕ} (γ r : ℝ)
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (@ite ℝ≥0∞ (0 < γ) (Classical.propDecidable _)
    (expNegENNReal (ENNReal.ofReal (-Real.log γ) * straussCrossClosePairCount r S₁ S₂ ω₁ ω₂))
    (@ite ℝ≥0∞ (straussCrossClosePairCount r S₁ S₂ ω₁ ω₂ = 0)
      (Classical.propDecidable _) 1 0)).toReal

theorem straussCrossDensity_nonneg {d : ℕ} (γ r : ℝ)
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    0 ≤ straussCrossDensity γ r S₁ S₂ ω₁ ω₂ :=
  ENNReal.toReal_nonneg

theorem straussCrossDensity_le_one {d : ℕ} (γ r : ℝ)
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussCrossDensity γ r S₁ S₂ ω₁ ω₂ ≤ 1 := by
  classical
  rw [straussCrossDensity, ← ENNReal.toReal_one]
  refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
  split_ifs
  · exact expNegENNReal_le_one _
  · exact le_rfl
  · exact zero_le_one

@[fun_prop]
theorem measurable_straussCrossClosePairCount {d : ℕ} (r : ℝ)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) :
    Measurable (Function.uncurry (straussCrossClosePairCount (d := d) r S₁ S₂)) := by
  change Measurable ((fun p : PointConfig (EuclideanSpace ℝ (Fin d)) ×
      PointConfig (EuclideanSpace ℝ (Fin d)) ↦
    boundaryPairEnergy (straussPairPotential r) S₁ p.1 p.2) ∘
      fun a : PointConfig (EuclideanSpace ℝ (Fin d)) ×
        PointConfig (EuclideanSpace ℝ (Fin d)) ↦ (a.1, (PointConfig.window S₂ ∘ Prod.snd) a))
  exact (measurable_boundaryPairEnergy (measurable_straussPairPotential r) hS₁).comp
    (measurable_fst.prodMk ((measurable_window_of_measurableSet hS₂).comp measurable_snd))

@[fun_prop]
theorem measurable_straussCrossDensity {d : ℕ} (γ r : ℝ)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) :
    Measurable (Function.uncurry (straussCrossDensity (d := d) γ r S₁ S₂)) := by
  classical
  refine Measurable.ennreal_toReal ?_
  change Measurable fun p : PointConfig (EuclideanSpace ℝ (Fin d)) ×
      PointConfig (EuclideanSpace ℝ (Fin d)) ↦
    @ite ℝ≥0∞ (0 < γ) (Classical.propDecidable _)
      (expNegENNReal (ENNReal.ofReal (-Real.log γ) * straussCrossClosePairCount r S₁ S₂ p.1 p.2))
      (@ite ℝ≥0∞ (straussCrossClosePairCount r S₁ S₂ p.1 p.2 = 0)
        (Classical.propDecidable _) 1 0)
  by_cases hγ : 0 < γ
  · simp only [hγ, ↓reduceIte]
    exact measurable_expNegENNReal.comp
      (measurable_const.mul (measurable_straussCrossClosePairCount r hS₁ hS₂))
  · simp only [hγ, ↓reduceIte]
    exact measurable_const.ite
      ((measurable_straussCrossClosePairCount r hS₁ hS₂) (measurableSet_singleton 0))
      measurable_const

/-- Combine independent point configurations on disjoint subregions `S₁` and `S₂`. -/
def straussCombine {d : ℕ} (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    PointConfig (EuclideanSpace ℝ (Fin d)) :=
  PointConfig.spliceFin ![S₁, S₂] ![ω₁, ω₂]

theorem measurable_straussCombine {d : ℕ}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hdisj : Disjoint S₁ S₂) :
    Measurable (Function.uncurry (straussCombine (d := d) S₁ S₂)) := by
  have hW : ∀ i : Fin 2, MeasurableSet (![S₁, S₂] i) := fun i ↦ by fin_cases i <;> assumption
  have hd : Pairwise (Disjoint on (![S₁, S₂] : Fin 2 → Set (EuclideanSpace ℝ (Fin d)))) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij
  have hev : Measurable (fun q : PointConfig (EuclideanSpace ℝ (Fin d)) ×
      PointConfig (EuclideanSpace ℝ (Fin d)) ↦ (![q.1, q.2] : Fin 2 → _)) :=
    Measurable.of_eval fun i ↦ by fin_cases i <;> [exact measurable_fst; exact measurable_snd]
  exact (measurable_spliceFin hW hd).comp hev

private lemma nontrivial_euclideanSpace_of_ne_zero {d : ℕ} (hd : d ≠ 0) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨0, WithLp.toLp 2 fun _ ↦ 1, fun h ↦ by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, Nat.pos_of_ne_zero hd⟩) h⟩⟩

/-- Reconstructing `straussRefMeasure d rate (S₁ ∪ S₂)` from the product of independent
Poisson processes on disjoint measurable subregions `S₁` and `S₂`. -/
theorem map_straussCombine_straussRefMeasure_prod {d : ℕ} (rate : ℝ≥0)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hdisj : Disjoint S₁ S₂) :
    ((straussRefMeasure d rate S₁).prod (straussRefMeasure d rate S₂)).map
        (Function.uncurry (straussCombine S₁ S₂)) =
      straussRefMeasure d rate (S₁ ∪ S₂) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hempty : S₁ = ∅ ∨ S₂ = ∅ := by
      by_cases h1 : S₁ = ∅
      · exact Or.inl h1
      · obtain ⟨x, hx1⟩ := Set.nonempty_iff_ne_empty.mpr h1
        refine Or.inr (Set.eq_empty_of_forall_notMem fun y hy2 ↦ ?_)
        have hxy : x = y := Subsingleton.elim x y
        exact Set.disjoint_left.mp hdisj hx1 (hxy ▸ hy2)
    rcases hempty with rfl | rfl
    · have hempty_law : straussRefMeasure 0 rate ∅ = Measure.dirac PointConfig.empty := by
        rw [straussRefMeasure_def, windowPoissonConfigMeasure_empty]
      rw [hempty_law, empty_union, Measure.dirac_prod,
        Measure.map_map (measurable_straussCombine hS₁ hS₂ hdisj) measurable_prodMk_left]
      have hfn : Function.uncurry (straussCombine (d := 0) ∅ S₂) ∘
          (fun ω₂ ↦ (PointConfig.empty, ω₂)) = PointConfig.window S₂ := by
        ext ω₂ x
        simp [straussCombine, PointConfig.pts_spliceFin, PointConfig.pts_window, Fin.exists_fin_two]
      rw [hfn, straussRefMeasure_def, windowPoissonConfigMeasure_of_measurableSet rate volume hS₂,
        Measure.map_map (measurable_window_of_measurableSet hS₂)
          (measurable_window_of_measurableSet hS₂),
        show PointConfig.window S₂ ∘ PointConfig.window S₂ = PointConfig.window S₂ from
          funext fun ω ↦ by simp [PointConfig.window_window]]
    · have hempty_law : straussRefMeasure 0 rate ∅ = Measure.dirac PointConfig.empty := by
        rw [straussRefMeasure_def, windowPoissonConfigMeasure_empty]
      rw [hempty_law, union_empty, Measure.prod_dirac,
        Measure.map_map (measurable_straussCombine hS₁ hS₂ hdisj) measurable_prodMk_right]
      have hfn : Function.uncurry (straussCombine (d := 0) S₁ ∅) ∘
          (fun ω₁ ↦ (ω₁, PointConfig.empty)) = PointConfig.window S₁ := by
        ext ω₁ x
        simp [straussCombine, PointConfig.pts_spliceFin, PointConfig.pts_window, Fin.exists_fin_two]
      rw [hfn, straussRefMeasure_def, windowPoissonConfigMeasure_of_measurableSet rate volume hS₁,
        Measure.map_map (measurable_window_of_measurableSet hS₁)
          (measurable_window_of_measurableSet hS₁),
        show PointConfig.window S₁ ∘ PointConfig.window S₁ = PointConfig.window S₁ from
          funext fun ω ↦ by simp [PointConfig.window_window]]
  · have := nontrivial_euclideanSpace_of_ne_zero hd0
    have hW : ∀ i : Fin 2, MeasurableSet (![S₁, S₂] i) := fun i ↦ by fin_cases i <;> assumption
    have hd : Pairwise (Disjoint on (![S₁, S₂] : Fin 2 → Set (EuclideanSpace ℝ (Fin d)))) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hij
    have hUnion : (⋃ i : Fin 2, ![S₁, S₂] i) = S₁ ∪ S₂ := by
      ext x; simp [Fin.exists_fin_two]
    let pairToFin : PointConfig (EuclideanSpace ℝ (Fin d)) ×
        PointConfig (EuclideanSpace ℝ (Fin d)) →
        Fin 2 → PointConfig (EuclideanSpace ℝ (Fin d)) :=
      fun q ↦ ![q.1, q.2]
    have hpair_meas : Measurable pairToFin :=
      Measurable.of_eval fun i ↦ by fin_cases i <;> [exact measurable_fst; exact measurable_snd]
    have hpi_eq : ((straussRefMeasure d rate S₁).prod (straussRefMeasure d rate S₂)).map
        pairToFin = Measure.pi (fun i : Fin 2 ↦ straussRefMeasure d rate (![S₁, S₂] i)) := by
      refine (Measure.pi_eq fun E hE ↦ ?_).symm
      rw [Measure.map_apply hpair_meas (MeasurableSet.univ_pi hE)]
      have hpre : pairToFin ⁻¹' (Set.univ.pi E) = E 0 ×ˢ E 1 := by
        ext q
        simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, Fin.forall_fin_two,
          mem_prod, pairToFin, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hpre, Measure.prod_prod, Fin.prod_univ_two]
      rfl
    have hcomp : Function.uncurry (straussCombine (d := d) S₁ S₂) =
        PointConfig.spliceFin ![S₁, S₂] ∘ pairToFin := rfl
    rw [hcomp, ← Measure.map_map (measurable_spliceFin hW hd) hpair_meas, hpi_eq,
      straussRefMeasure_def]
    simp_rw [straussRefMeasure_def]
    rw [map_spliceFin_pi_windowPoissonConfigMeasure rate volume hW hd, hUnion]

/-- Additive decomposition of the close-pair count across disjoint subregions `S₁` and `S₂`. -/
theorem straussClosePairCount_straussCombine_of_disjoint {d : ℕ} (r : ℝ)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))} (hdisj : Disjoint S₁ S₂)
    (ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussClosePairCount r (S₁ ∪ S₂) (straussCombine S₁ S₂ ω₁ ω₂) =
      straussClosePairCount r S₁ ω₁ + straussClosePairCount r S₂ ω₂ +
        straussCrossClosePairCount r S₁ S₂ ω₁ ω₂ := by
  have hpts : (straussCombine S₁ S₂ ω₁ ω₂).pts ∩ (S₁ ∪ S₂) =
      (PointConfig.concat S₁ ω₁ (ω₂.window S₂)).pts ∩ (S₁ ∪ S₂) := by
    ext x
    simp only [straussCombine, PointConfig.pts_spliceFin, PointConfig.pts_concat,
      PointConfig.pts_window, mem_inter_iff, mem_iUnion, Fin.exists_fin_two, mem_union,
      mem_compl_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1 | h2, _⟩
      · exact ⟨Or.inl h1, Or.inl h1.2⟩
      · exact ⟨Or.inr ⟨h2, Set.disjoint_right.mp hdisj h2.2⟩, Or.inr h2.2⟩
    · rintro ⟨h1 | h2, _⟩
      · exact ⟨Or.inl h1, Or.inl h1.2⟩
      · exact ⟨Or.inr h2.1, Or.inr h2.1.2⟩
  have hdiff : (S₁ ∪ S₂) \ S₁ = S₂ := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_union]
    exact ⟨fun ⟨h12, h1⟩ ↦ h12.resolve_left h1,
      fun h2 ↦ ⟨Or.inr h2, Set.disjoint_right.mp hdisj h2⟩⟩
  have hham := windowPairHamiltonian_concat_of_subset
    (isSymmetricPairPotential_straussPairPotential (d := d) r)
    (Set.subset_union_left : S₁ ⊆ S₁ ∪ S₂) ω₁ (ω₂.window S₂) PointConfig.empty
  simp only [windowPairHamiltonian_def, boundaryPairEnergy_empty_right, add_zero, hdiff] at hham
  have hbd_eq : boundaryPairEnergy (straussPairPotential r) S₁ ω₁
      (PointConfig.concat (S₁ ∪ S₂) (ω₂.window S₂) PointConfig.empty) =
      straussCrossClosePairCount r S₁ S₂ ω₁ ω₂ := by
    rw [straussCrossClosePairCount_def, boundaryPairEnergy_def, boundaryPairEnergy_def]
    refine tsum_congr fun x ↦ ?_
    have hset : (PointConfig.concat (S₁ ∪ S₂) (ω₂.window S₂) PointConfig.empty).pts ∩ S₁ᶜ =
        (ω₂.window S₂).pts ∩ S₁ᶜ := by
      ext y
      simp only [PointConfig.pts_concat, PointConfig.pts_window, PointConfig.pts_empty,
        mem_inter_iff, mem_union, mem_compl_iff, mem_empty_iff_false]
      tauto
    have hcongr : (∑' y : ↑((PointConfig.concat (S₁ ∪ S₂) (ω₂.window S₂) PointConfig.empty).pts ∩
          S₁ᶜ), straussPairPotential r x.1 y.1) =
        ∑' y : ↑((ω₂.window S₂).pts ∩ S₁ᶜ), straussPairPotential r x.1 y.1 := by
      rw [tsum_subtype, tsum_subtype, hset]
    exact hcongr
  have hbd0 : boundaryPairEnergy (straussPairPotential r) S₂ (PointConfig.window S₂ ω₂)
      (PointConfig.window (S₁ ∪ S₂)ᶜ PointConfig.empty) = 0 := by
    simp [boundaryPairEnergy_def]
  have hdt : distinctTuples 2 ((straussCombine S₁ S₂ ω₁ ω₂).pts ∩ (S₁ ∪ S₂)) =
      distinctTuples 2 ((PointConfig.concat S₁ ω₁ (ω₂.window S₂)).pts ∩ (S₁ ∪ S₂)) :=
    congrArg (distinctTuples 2) hpts
  rw [straussClosePairCount_def, internalPairEnergy_def,
    show (∑' p : distinctTuples 2 ((straussCombine S₁ S₂ ω₁ ω₂).pts ∩ (S₁ ∪ S₂)),
      straussPairPotential r (p.1 0) (p.1 1)) =
    ∑' p : distinctTuples 2 ((PointConfig.concat S₁ ω₁ (ω₂.window S₂)).pts ∩ (S₁ ∪ S₂)),
      straussPairPotential r (p.1 0) (p.1 1) by
      rw [tsum_subtype (distinctTuples 2 ((straussCombine S₁ S₂ ω₁ ω₂).pts ∩ (S₁ ∪ S₂)))
          (fun p ↦ straussPairPotential r (p 0) (p 1)),
        tsum_subtype (distinctTuples 2 ((PointConfig.concat S₁ ω₁ (ω₂.window S₂)).pts ∩ (S₁ ∪ S₂)))
          (fun p ↦ straussPairPotential r (p 0) (p 1)), hdt],
    ← internalPairEnergy_def, hham, hbd_eq, hbd0, add_zero]
  simp only [straussClosePairCount_def, internalPairEnergy_window]
  ac_rfl

/-- Exact factorization $h_{S_1 \cup S_2}(X_1 \cup X_2) = h_{S_1}(X_1) h_{S_2}(X_2)
h_{S_1, S_2}(X_1, X_2)$ for disjoint regions $S_1, S_2$ (Section 3.1, lines 394 & 408). -/
theorem straussDensity_straussCombine {d : ℕ} (γ r : ℝ)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))} (hdisj : Disjoint S₁ S₂)
    (ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussDensity γ r (S₁ ∪ S₂) (straussCombine S₁ S₂ ω₁ ω₂) =
      straussDensity γ r S₁ ω₁ * straussDensity γ r S₂ ω₂ *
        straussCrossDensity γ r S₁ S₂ ω₁ ω₂ := by
  classical
  have hc := straussClosePairCount_straussCombine_of_disjoint r hdisj ω₁ ω₂
  rw [straussDensity_def, straussDensity_def, straussDensity_def, straussCrossDensity,
    straussWeightENN_def, straussWeightENN_def, straussWeightENN_def, hc]
  by_cases hγ : 0 < γ
  · simp only [hγ, ↓reduceIte, mul_add, expNegENNReal_add, ENNReal.toReal_mul]
  · simp only [hγ, ↓reduceIte, add_eq_zero]
    by_cases h1 : straussClosePairCount r S₁ ω₁ = 0 <;>
      by_cases h2 : straussClosePairCount r S₂ ω₂ = 0 <;>
      by_cases h12 : straussCrossClosePairCount r S₁ S₂ ω₁ ω₂ = 0 <;>
      simp [h1, h2, h12]

/-- Leaf threshold guarantee (Section 3.1, line 398): whenever $\lambda \cdot \mathrm{Leb}(S)
\le 5$, the Strauss normalizing constant satisfies $Z_h \ge e^{-5} > 0$, so `AR` takes expected
draws at most $e^5$. -/
theorem exp_neg_five_le_integral_straussDensity {d : ℕ} (rate : ℝ≥0) {γ r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤)
    (hsmall : (rate : ℝ) * volume.real S ≤ 5) :
    Real.exp (-5) ≤ ∫ ω, straussDensity γ r S ω ∂straussRefMeasure d rate S :=
  (Real.exp_le_exp.mpr (by linarith)).trans
    (exp_neg_mul_volume_le_integral_straussDensity rate γ r hS hS_top)

/-- Strip-filtering optimization (Section 4, lines 546–549): when every point of $\omega_1 \cap
S_1$ is at distance $> r$ from every point of $\omega_2 \cap S_2$, the cross-boundary close-pair
count vanishes and $h_{S_1, S_2}(\omega_1, \omega_2) = 1$. -/
theorem straussCrossClosePairCount_eq_zero_of_dist_gt {d : ℕ} (r : ℝ)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    {ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))}
    (hfar : ∀ x ∈ ω₁.pts ∩ S₁, ∀ y ∈ ω₂.pts ∩ S₂, r < dist x y) :
    straussCrossClosePairCount r S₁ S₂ ω₁ ω₂ = 0 := by
  rw [straussCrossClosePairCount_def, boundaryPairEnergy_def]
  refine tsum_eq_zero_iff.mpr fun x ↦ tsum_eq_zero_iff.mpr fun y ↦ ?_
  have hy : y.1 ∈ ω₂.pts ∩ S₂ := by
    have := y.2.1
    simpa [PointConfig.pts_window] using this
  exact straussPairPotential_of_lt_dist (hfar x.1 x.2 y.1 hy)

theorem straussCrossDensity_eq_one_of_dist_gt {d : ℕ} (γ r : ℝ)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    {ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))}
    (hfar : ∀ x ∈ ω₁.pts ∩ S₁, ∀ y ∈ ω₂.pts ∩ S₂, r < dist x y) :
    straussCrossDensity γ r S₁ S₂ ω₁ ω₂ = 1 := by
  classical
  have hc := straussCrossClosePairCount_eq_zero_of_dist_gt r hfar
  rw [straussCrossDensity, hc]
  by_cases hγ : 0 < γ <;> simp [hγ]

/-- Strip-filtering equivalence (Section 4, lines 546–549): restricting `ω₁` and `ω₂` to the
strips within distance $r$ of the opposite subregion leaves `straussCrossClosePairCount`
unchanged. -/
theorem straussCrossClosePairCount_eq_strip {d : ℕ} (r : ℝ)
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussCrossClosePairCount r S₁ S₂ ω₁ ω₂ =
      straussCrossClosePairCount r
        {x ∈ S₁ | ∃ y ∈ S₂, dist x y ≤ r}
        {y ∈ S₂ | ∃ x ∈ S₁, dist x y ≤ r}
        ω₁ ω₂ := by
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ S₁ | ∃ y ∈ S₂, dist x y ≤ r}
  let B₂ : Set (EuclideanSpace ℝ (Fin d)) := {y ∈ S₂ | ∃ x ∈ S₁, dist x y ≤ r}
  rw [straussCrossClosePairCount_def, straussCrossClosePairCount_def,
    boundaryPairEnergy_def, boundaryPairEnergy_def]
  have h1 : ∀ x : ↑(ω₁.pts ∩ S₁),
      (∑' y : ↑((ω₂.window S₂).pts ∩ S₁ᶜ), straussPairPotential r x.1 y.1) =
        ∑' y : ↑((ω₂.window B₂).pts ∩ B₁ᶜ), straussPairPotential r x.1 y.1 := by
    intro x
    rw [tsum_subtype ((ω₂.window S₂).pts ∩ S₁ᶜ) (fun y ↦ straussPairPotential r x.1 y),
      tsum_subtype ((ω₂.window B₂).pts ∩ B₁ᶜ) (fun y ↦ straussPairPotential r x.1 y)]
    refine tsum_congr fun y ↦ ?_
    by_cases hy2 : y ∈ (ω₂.window S₂).pts ∩ S₁ᶜ
    · have hyS₂ : y ∈ ω₂.pts ∩ S₂ := by simpa [PointConfig.pts_window] using hy2.1
      by_cases hdist : dist x.1 y ≤ r
      · have hyB₂ : y ∈ (ω₂.window B₂).pts ∩ B₁ᶜ := by
          simp only [PointConfig.pts_window, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, B₁, B₂]
          exact ⟨⟨hyS₂.1, hyS₂.2, x.1, x.2.2, hdist⟩, fun hxB₁ ↦ hy2.2 hxB₁.1⟩
        rw [Set.indicator_of_mem hy2, Set.indicator_of_mem hyB₂]
      · have hgt : r < dist x.1 y := lt_of_not_ge hdist
        rw [Set.indicator_of_mem hy2, straussPairPotential_of_lt_dist hgt]
        by_cases hyB₂ : y ∈ (ω₂.window B₂).pts ∩ B₁ᶜ
        · rw [Set.indicator_of_mem hyB₂, straussPairPotential_of_lt_dist hgt]
        · rw [Set.indicator_of_notMem hyB₂]
    · have hyB₂ : y ∉ (ω₂.window B₂).pts ∩ B₁ᶜ := by
        intro hmem
        apply hy2
        simp only [PointConfig.pts_window, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, B₁, B₂]
          at hmem ⊢
        have hdist_aux : 0 ≤ r := by
          obtain ⟨z, _, hxz⟩ := hmem.1.2.2
          exact dist_nonneg.trans hxz
        refine ⟨⟨hmem.1.1, hmem.1.2.1⟩, fun hyS₁ ↦ hmem.2 ⟨hyS₁, y, hmem.1.2.1, ?_⟩⟩
        rw [dist_self]
        exact hdist_aux
      rw [Set.indicator_of_notMem hy2, Set.indicator_of_notMem hyB₂]
  rw [tsum_subtype (ω₁.pts ∩ S₁)
      (fun x ↦ ∑' y : ↑((ω₂.window S₂).pts ∩ S₁ᶜ), straussPairPotential r x y.1),
    tsum_subtype (ω₁.pts ∩ B₁)
      (fun x ↦ ∑' y : ↑((ω₂.window B₂).pts ∩ B₁ᶜ), straussPairPotential r x y.1)]
  refine tsum_congr fun x ↦ ?_
  by_cases hx1 : x ∈ ω₁.pts ∩ S₁
  · by_cases hxB₁ : x ∈ ω₁.pts ∩ B₁
    · simp only [Set.indicator_of_mem hx1, Set.indicator_of_mem hxB₁]
      exact h1 ⟨x, hx1⟩
    · simp only [Set.indicator_of_mem hx1, Set.indicator_of_notMem hxB₁]
      refine tsum_eq_zero_iff.mpr fun y ↦ ?_
      have hy : y.1 ∈ ω₂.pts ∩ S₂ := by
        have := y.2.1
        simpa [PointConfig.pts_window] using this
      have hgt : r < dist x y.1 := by
        by_contra hle
        exact hxB₁ ⟨hx1.1, hx1.2, y.1, hy.2, not_lt.mp hle⟩
      exact straussPairPotential_of_lt_dist hgt
  · have hxB₁ : x ∉ ω₁.pts ∩ B₁ := fun h ↦ hx1 ⟨h.1, h.2.1⟩
    rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hxB₁]

/-- Binary spatial partition tree for `Strauss-AR-stitch-base(λ, r, γ, S)` (Section 3.1,
lines 396–412). -/
inductive StraussRegionTree (d : ℕ) : Type
  | leaf (S : Set (EuclideanSpace ℝ (Fin d))) : StraussRegionTree d
  | split (left right : StraussRegionTree d) : StraussRegionTree d

/-- Underlying Euclidean window $S \subseteq \mathbb{R}^d$ covered by a `StraussRegionTree`. -/
def StraussRegionTree.region {d : ℕ} : StraussRegionTree d → Set (EuclideanSpace ℝ (Fin d))
  | .leaf S => S
  | .split left right => left.region ∪ right.region

/-- Measurability, finite-volume, and disjoint-split validity of a `StraussRegionTree`. -/
inductive StraussRegionTree.Valid {d : ℕ} : StraussRegionTree d → Prop
  | leaf {S : Set (EuclideanSpace ℝ (Fin d))}
      (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤) :
      StraussRegionTree.Valid (.leaf S)
  | split {left right : StraussRegionTree d}
      (hleft : left.Valid) (hright : right.Valid)
      (hdisj : Disjoint left.region right.region) :
      StraussRegionTree.Valid (.split left right)

theorem StraussRegionTree.Valid.measurableSet_region {d : ℕ}
    {T : StraussRegionTree d} (hv : T.Valid) : MeasurableSet T.region := by
  induction hv with
  | leaf hS _ => exact hS
  | split _ _ _ ihL ihR => exact ihL.union ihR

theorem StraussRegionTree.Valid.volume_region_ne_top {d : ℕ}
    {T : StraussRegionTree d} (hv : T.Valid) : volume T.region ≠ ⊤ := by
  induction hv with
  | leaf _ hS_top => exact hS_top
  | split _ _ _ ihL ihR =>
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ihL, ihR⟩) (measure_union_le _ _)

/-- Compile a `StraussRegionTree d` into a `StitchBaseTree (PointConfig (ℝ^d))`, stopping
recursion and calling `AR` whenever $\lambda \cdot \mathrm{Leb}(S) \le 5$ (Line 1, line 398). -/
def StraussRegionTree.toStitchBaseTree {d : ℕ} (rate : ℝ≥0) (γ r : ℝ) :
    StraussRegionTree d → StitchBaseTree (PointConfig (EuclideanSpace ℝ (Fin d)))
  | .leaf S =>
      .leaf inferInstance PointConfig.empty (straussRefMeasure d rate S) (straussDensity γ r S)
  | .split left right =>
      let S := left.region ∪ right.region
      if (rate : ℝ) * volume.real S ≤ 5 then
        .leaf inferInstance PointConfig.empty (straussRefMeasure d rate S) (straussDensity γ r S)
      else
        .split inferInstance PointConfig.empty (straussRefMeasure d rate S) (straussDensity γ r S)
          (left.toStitchBaseTree rate γ r) (right.toStitchBaseTree rate γ r)
          (straussCombine left.region right.region)
          (straussCrossDensity γ r left.region right.region)

theorem StraussRegionTree.toStitchBaseTree_measSpace {d : ℕ} (rate : ℝ≥0) (γ r : ℝ)
    (T : StraussRegionTree d) :
    (T.toStitchBaseTree rate γ r).measSpace =
      instMeasurableSpacePointConfig (EuclideanSpace ℝ (Fin d)) := by
  cases T with
  | leaf => rfl
  | split left right =>
    dsimp only [StraussRegionTree.toStitchBaseTree]
    split_ifs <;> rfl

private lemma heq_refMeasure_of_eq {α : Type*} {t₁ t₂ : StitchBaseTree α} (h : t₁ = t₂) :
    t₁.refMeasure ≍ t₂.refMeasure := by
  subst h; exact HEq.rfl

theorem StraussRegionTree.toStitchBaseTree_refMeasure {d : ℕ} (rate : ℝ≥0) (γ r : ℝ)
    (T : StraussRegionTree d) :
    (T.toStitchBaseTree rate γ r).refMeasure ≍ straussRefMeasure d rate T.region := by
  cases T with
  | leaf => rfl
  | split left right =>
    dsimp only [StraussRegionTree.toStitchBaseTree, StraussRegionTree.region]
    by_cases hif : (rate : ℝ) * volume.real (left.region ∪ right.region) ≤ 5
    · have h1 : (if (rate : ℝ) * volume.real (left.region ∪ right.region) ≤ 5 then
          StitchBaseTree.leaf inferInstance PointConfig.empty
            (straussRefMeasure d rate (left.region ∪ right.region))
            (straussDensity γ r (left.region ∪ right.region))
        else
          StitchBaseTree.split inferInstance PointConfig.empty
            (straussRefMeasure d rate (left.region ∪ right.region))
            (straussDensity γ r (left.region ∪ right.region))
            (left.toStitchBaseTree rate γ r) (right.toStitchBaseTree rate γ r)
            (straussCombine left.region right.region)
            (straussCrossDensity γ r left.region right.region)) =
        StitchBaseTree.leaf inferInstance PointConfig.empty
          (straussRefMeasure d rate (left.region ∪ right.region))
          (straussDensity γ r (left.region ∪ right.region)) :=
        ite_eq_left_of_eq_true _ _ (eq_true hif)
      exact heq_refMeasure_of_eq h1
    · have h1 : (if (rate : ℝ) * volume.real (left.region ∪ right.region) ≤ 5 then
          StitchBaseTree.leaf inferInstance PointConfig.empty
            (straussRefMeasure d rate (left.region ∪ right.region))
            (straussDensity γ r (left.region ∪ right.region))
        else
          StitchBaseTree.split inferInstance PointConfig.empty
            (straussRefMeasure d rate (left.region ∪ right.region))
            (straussDensity γ r (left.region ∪ right.region))
            (left.toStitchBaseTree rate γ r) (right.toStitchBaseTree rate γ r)
            (straussCombine left.region right.region)
            (straussCrossDensity γ r left.region right.region)) =
        StitchBaseTree.split inferInstance PointConfig.empty
          (straussRefMeasure d rate (left.region ∪ right.region))
          (straussDensity γ r (left.region ∪ right.region))
          (left.toStitchBaseTree rate γ r) (right.toStitchBaseTree rate γ r)
          (straussCombine left.region right.region)
          (straussCrossDensity γ r left.region right.region) :=
        ite_eq_right_of_eq_false _ _ (eq_false hif)
      exact heq_refMeasure_of_eq h1

theorem StraussRegionTree.toStitchBaseTree_density {d : ℕ} (rate : ℝ≥0) (γ r : ℝ)
    (T : StraussRegionTree d) :
    (T.toStitchBaseTree rate γ r).density = straussDensity γ r T.region := by
  cases T with
  | leaf => rfl
  | split left right =>
    dsimp only [StraussRegionTree.toStitchBaseTree, StraussRegionTree.region]
    split_ifs <;> rfl

theorem StraussRegionTree.Valid.toStitchBaseTree {d : ℕ} (rate : ℝ≥0) (γ r : ℝ)
    {T : StraussRegionTree d} (hv : T.Valid) :
    (T.toStitchBaseTree rate γ r).Valid := by
  induction hv with
  | leaf hS _ =>
    exact .leaf inferInstance PointConfig.empty (straussRefMeasure d rate _)
      (straussDensity γ r _) (measurable_straussDensity γ r hS)
      (straussDensity_nonneg γ r _) (straussDensity_le_one γ r _)
  | split hleft hright hdisj ihL ihR =>
    rename_i left right
    have hSL := hleft.measurableSet_region
    have hSR := hright.measurableSet_region
    have hSU := hSL.union hSR
    dsimp only [StraussRegionTree.toStitchBaseTree]
    split_ifs
    · exact .leaf inferInstance PointConfig.empty (straussRefMeasure d rate _)
        (straussDensity γ r _) (measurable_straussDensity γ r hSU)
        (straussDensity_nonneg γ r _) (straussDensity_le_one γ r _)
    · have hmL := StraussRegionTree.toStitchBaseTree_measSpace rate γ r left
      have hmR := StraussRegionTree.toStitchBaseTree_measSpace rate γ r right
      have hrL := StraussRegionTree.toStitchBaseTree_refMeasure rate γ r left
      have hrR := StraussRegionTree.toStitchBaseTree_refMeasure rate γ r right
      have hdL := StraussRegionTree.toStitchBaseTree_density rate γ r left
      have hdR := StraussRegionTree.toStitchBaseTree_density rate γ r right
      have hcomb' : @Measurable _ (PointConfig (EuclideanSpace ℝ (Fin d)))
          (@Prod.instMeasurableSpace _ _ (left.toStitchBaseTree rate γ r).measSpace
            (right.toStitchBaseTree rate γ r).measSpace)
          inferInstance (Function.uncurry (straussCombine left.region right.region)) := by
        convert measurable_straussCombine hSL hSR hdisj using 2
      have hmap' : @Measure.map _ (PointConfig (EuclideanSpace ℝ (Fin d)))
          (@Prod.instMeasurableSpace _ _ (left.toStitchBaseTree rate γ r).measSpace
            (right.toStitchBaseTree rate γ r).measSpace) inferInstance
          (Function.uncurry (straussCombine left.region right.region))
          (@Measure.prod _ _ (left.toStitchBaseTree rate γ r).measSpace
            (right.toStitchBaseTree rate γ r).measSpace
            (left.toStitchBaseTree rate γ r).refMeasure
            (right.toStitchBaseTree rate γ r).refMeasure) =
          straussRefMeasure d rate (left.region ∪ right.region) := by
        convert map_straussCombine_straussRefMeasure_prod rate hSL hSR hdisj using 2
        · rw [hmL, hmR]
        · congr 1
      have hh₁₂' : @Measurable _ ℝ
          (@Prod.instMeasurableSpace _ _ (left.toStitchBaseTree rate γ r).measSpace
            (right.toStitchBaseTree rate γ r).measSpace)
          _ (Function.uncurry (straussCrossDensity γ r left.region right.region)) := by
        convert measurable_straussCrossDensity γ r hSL hSR using 2
      exact .split inferInstance PointConfig.empty (straussRefMeasure d rate _)
        (straussDensity γ r _) (measurable_straussDensity γ r hSU)
        (straussDensity_nonneg γ r _) (straussDensity_le_one γ r _)
        (left.toStitchBaseTree rate γ r) (right.toStitchBaseTree rate γ r)
        ihL ihR (straussCombine left.region right.region) hcomb' hmap'
        (straussCrossDensity γ r left.region right.region) hh₁₂'
        (straussCrossDensity_nonneg γ r _ _) (straussCrossDensity_le_one γ r _ _)
        (fun x₁ x₂ ↦ by
          rw [hdL, hdR]
          exact straussDensity_straussCombine γ r hdisj x₁ x₂)

/-- Exactness of `Strauss-AR-stitch-base(λ, r, γ, S)` (Section 3.1, lines 396–412): for any
valid spatial partition tree `T`, `Strauss-AR-stitch-base` terminates a.s. and generates
configurations distributed according to the exact Strauss Gibbs specification measure
`gibbsSpecMeasure volume (straussGibbsPotential γ r) rate (straussGibbsBeta γ) T.region
PointConfig.empty`. -/
theorem map_straussStitchBaseOutput_eq_gibbsSpecMeasure {d : ℕ} (rate : ℝ≥0) {γ r : ℝ}
    {T : StraussRegionTree d} (hv : T.Valid) :
    let t := T.toStitchBaseTree rate γ r
    (∀ᵐ s ∂t.streamMeasure, ∃ k : ℕ, s k ∈ t.stepAccept) ∧
      @Measure.map (ℕ → t.StepType) (PointConfig (EuclideanSpace ℝ (Fin d)))
        _ (instMeasurableSpacePointConfig _) t.output t.streamMeasure =
        gibbsSpecMeasure volume (straussGibbsPotential γ r) rate (straussGibbsBeta γ)
          T.region PointConfig.empty := by
  intro t
  have hvt : t.Valid := hv.toStitchBaseTree rate γ r
  have hZ_strauss : 0 < ∫ ω, straussDensity γ r T.region ω ∂straussRefMeasure d rate T.region :=
    integral_straussDensity_pos rate γ r hv.measurableSet_region hv.volume_region_ne_top
  have hpart : t.partitionIntegral =
      ∫ ω, straussDensity γ r T.region ω ∂straussRefMeasure d rate T.region := by
    rw [StitchBaseTree.partitionIntegral_def]
    have _ := T.toStitchBaseTree_measSpace rate γ r
    have _ := T.toStitchBaseTree_refMeasure rate γ r
    have _ := T.toStitchBaseTree_density rate γ r
    congr 1
  have hZ : 0 < t.partitionIntegral := by rw [hpart]; exact hZ_strauss
  have hm : t.measSpace = instMeasurableSpacePointConfig _ :=
    T.toStitchBaseTree_measSpace rate γ r
  have htarg : t.targetMeasure ≍
      gibbsSpecMeasure volume (straussGibbsPotential γ r) rate (straussGibbsBeta γ)
        T.region PointConfig.empty := by
    rw [← rejectionTargetMeasure_straussRefMeasure_eq_gibbsSpecMeasure rate γ r
      hv.measurableSet_region, StitchBaseTree.targetMeasure_def]
    have _ := T.toStitchBaseTree_refMeasure rate γ r
    have _ := T.toStitchBaseTree_density rate γ r
    congr 1
  refine ⟨ae_terminates_arStitchBase hvt hZ, ?_⟩
  have h_eq : @Measure.map (ℕ → t.StepType) (PointConfig (EuclideanSpace ℝ (Fin d)))
      _ (instMeasurableSpacePointConfig _) t.output t.streamMeasure ≍
      @Measure.map (ℕ → t.StepType) (PointConfig (EuclideanSpace ℝ (Fin d)))
      _ t.measSpace t.output t.streamMeasure := by
    congr 1; exact hm.symm
  exact eq_of_heq (h_eq.trans
    ((heq_of_eq (map_arStitchBaseOutput_eq_rejectionTargetMeasure hvt hZ)).trans htarg))

end StraussStitchBase

/-! ### 2. Section 3.2: `Ising-AR-stitch-base(β, E, V)` -/

section IsingStitchBase

variable {V : Type*} [DecidableEq V]

/-- Uniform probability measure over all colorings `U → C` of a finite vertex subset `U`. -/
def isingColoringMeasure (U : Finset V) (C : Type*) [Fintype C] :
    @Measure (U → C) ⊤ :=
  (Fintype.card (U → C) : ℝ≥0∞)⁻¹ • @Measure.count (U → C) ⊤

instance instIsProbabilityMeasureIsingColoringMeasure (U : Finset V) (C : Type*)
    [Fintype C] [Nonempty C] :
    @IsProbabilityMeasure (U → C) ⊤ (isingColoringMeasure U C) where
  measure_univ := by
    simp only [isingColoringMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)

/-- Number of internal edges $\{i, j\}$ in `G` with both endpoints in `U` and $x(i) \ne x(j)$. -/
def isingDisagreementCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {C : Type*} [DecidableEq C] (x : U → C) : ℕ := by
  classical
  exact ((U.powersetCard 2).filter fun e ↦
    ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ G.Adj u v ∧
      ∀ (hu : u ∈ U) (hv : v ∈ U), x ⟨u, hu⟩ ≠ x ⟨v, hv⟩).card

/-- Unnormalized ferromagnetic Ising/Potts density
$f(x) = \prod_{\{i, j\} \in E} [\exp(-2\beta)\mathbb{I}(x(i) \ne x(j)) + \mathbb{I}(x(i) = x(j))]
= \exp(-2\beta c(x))$ (Section 3.2, Eq. 420). -/
def isingDensity (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ)
    (U : Finset V) {C : Type*} [DecidableEq C] (x : U → C) : ℝ :=
  Real.exp (-2 * β * (isingDisagreementCount G U x : ℝ))

theorem isingDensity_pos (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ)
    (U : Finset V) {C : Type*} [DecidableEq C] (x : U → C) :
    0 < isingDensity G β U x :=
  Real.exp_pos _

theorem isingDensity_le_one (G : SimpleGraph V) [DecidableRel G.Adj] {β : ℝ} (hβ : 0 ≤ β)
    (U : Finset V) {C : Type*} [DecidableEq C] (x : U → C) :
    isingDensity G β U x ≤ 1 := by
  rw [isingDensity, Real.exp_le_one_iff]
  have hc : (0 : ℝ) ≤ (isingDisagreementCount G U x : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- On a singleton vertex set `{v}`, there are no internal edges so $f_{\{v\}}(x) = 1$
(Section 3.2, Line 1, line 428). -/
@[simp]
theorem isingDisagreementCount_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {C : Type*} [DecidableEq C] (x : ({v} : Finset V) → C) :
    isingDisagreementCount G {v} x = 0 := by
  classical
  simp [isingDisagreementCount]

@[simp]
theorem isingDensity_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ)
    (v : V) {C : Type*} [DecidableEq C] (x : ({v} : Finset V) → C) :
    isingDensity G β {v} x = 1 := by
  simp [isingDensity]

theorem integral_isingDensity_pos (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ)
    (U : Finset V) (C : Type*) [Fintype C] [Nonempty C] [DecidableEq C] :
    0 < ∫ x, isingDensity G β U (C := C) x ∂isingColoringMeasure U C := by
  have hpos : ∀ x : U → C, 0 < isingDensity G β U (C := C) x :=
    fun x ↦ isingDensity_pos G β U (C := C) x
  have hsupp : Function.support (isingDensity G β U (C := C)) = univ := by
    ext x; simp [(hpos x).ne']
  have hm_top : @Measurable (U → C) ℝ ⊤ _ (isingDensity G β U (C := C)) :=
    fun _ _ ↦ trivial
  have hint := @Integrable.of_mem_Icc (U → C) ⊤ (isingColoringMeasure U C) _
    0 (Real.exp (2 * |β| * ((U.powersetCard 2).card : ℝ))) (isingDensity G β U (C := C))
    hm_top.aemeasurable (Filter.Eventually.of_forall fun x ↦ ⟨(hpos x).le, by
      rw [isingDensity, Real.exp_le_exp]
      have hc_le : (isingDisagreementCount G U x : ℝ) ≤ ((U.powersetCard 2).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_filter_le _ _)
      have hc_nonneg : (0 : ℝ) ≤ (isingDisagreementCount G U x : ℝ) := Nat.cast_nonneg _
      calc -2 * β * (isingDisagreementCount G U x : ℝ)
          ≤ |-2 * β * (isingDisagreementCount G U x : ℝ)| := le_abs_self _
        _ = 2 * |β| * (isingDisagreementCount G U x : ℝ) := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg hc_nonneg]
        _ ≤ 2 * |β| * ((U.powersetCard 2).card : ℝ) := by gcongr⟩)
  rw [@integral_pos_iff_support_of_nonneg (U → C) ⊤ _
    (isingDensity G β U (C := C)) (fun x ↦ (hpos x).le) hint,
    hsupp, measure_univ]
  exact zero_lt_one

/-- Number of cut-crossing edges $(i, j) \in U_1 \times U_2$ in `G` with $x_1(i) \ne x_2(j)$
(Section 3.2, line 436). -/
def isingCutDisagreementCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (U₁ U₂ : Finset V) {C : Type*} [DecidableEq C]
    (x₁ : U₁ → C) (x₂ : U₂ → C) : ℕ := by
  classical
  exact ((U₁ ×ˢ U₂).filter fun p ↦
    G.Adj p.1 p.2 ∧ ∀ (h1 : p.1 ∈ U₁) (h2 : p.2 ∈ U₂), x₁ ⟨p.1, h1⟩ ≠ x₂ ⟨p.2, h2⟩).card

/-- Cut-crossing stitching penalty $h_{U_1, U_2}(x_1, x_2) = \exp(-2\beta c) \in (0, 1]$
(Section 3.2, line 438). -/
def isingCutDensity (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ)
    (U₁ U₂ : Finset V) {C : Type*} [DecidableEq C]
    (x₁ : U₁ → C) (x₂ : U₂ → C) : ℝ :=
  Real.exp (-2 * β * (isingCutDisagreementCount G U₁ U₂ x₁ x₂ : ℝ))

theorem isingCutDensity_pos (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ)
    (U₁ U₂ : Finset V) {C : Type*} [DecidableEq C]
    (x₁ : U₁ → C) (x₂ : U₂ → C) :
    0 < isingCutDensity G β U₁ U₂ x₁ x₂ :=
  Real.exp_pos _

theorem isingCutDensity_le_one (G : SimpleGraph V) [DecidableRel G.Adj] {β : ℝ} (hβ : 0 ≤ β)
    (U₁ U₂ : Finset V) {C : Type*} [DecidableEq C]
    (x₁ : U₁ → C) (x₂ : U₂ → C) :
    isingCutDensity G β U₁ U₂ x₁ x₂ ≤ 1 := by
  rw [isingCutDensity, Real.exp_le_one_iff]
  have hc : (0 : ℝ) ≤ (isingCutDisagreementCount G U₁ U₂ x₁ x₂ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Glue colorings $x_1 : U_1 \to C$ and $x_2 : U_2 \to C$ on a cut $U = U_1 \cup U_2$. -/
def isingCombine {U₁ U₂ U : Finset V} (hU : U₁ ∪ U₂ = U) {C : Type*}
    (x₁ : U₁ → C) (x₂ : U₂ → C) : U → C :=
  fun u ↦ if hu : u.1 ∈ U₁ then x₁ ⟨u.1, hu⟩
    else x₂ ⟨u.1, (Finset.mem_union.mp (hU ▸ u.2)).resolve_left hu⟩

/-- Bijection $(U_1 \to C) \times (U_2 \to C) \simeq (U \to C)$ for a disjoint cut $U = U_1 \sqcup
U_2$. -/
def isingCombineEquiv {U₁ U₂ U : Finset V} (hdisj : Disjoint U₁ U₂) (hU : U₁ ∪ U₂ = U)
    (C : Type*) : ((U₁ → C) × (U₂ → C)) ≃ (U → C) where
  toFun q := isingCombine hU q.1 q.2
  invFun x :=
    (fun u₁ ↦ x ⟨u₁.1, hU ▸ Finset.mem_union_left _ u₁.2⟩,
     fun u₂ ↦ x ⟨u₂.1, hU ▸ Finset.mem_union_right _ u₂.2⟩)
  left_inv q := by
    ext ⟨u, hu⟩
    · simp [isingCombine, hu]
    · have hnot : u ∉ U₁ := Finset.disjoint_right.mp hdisj hu
      simp [isingCombine, hnot]
  right_inv x := by
    ext ⟨u, hu⟩
    dsimp only [isingCombine]
    split_ifs <;> rfl

private lemma measurable_top_prod {α β γ : Type*} [Finite α] [Finite β]
    [mγ : MeasurableSpace γ] (f : α × β → γ) :
    @Measurable (α × β) γ (@Prod.instMeasurableSpace α β ⊤ ⊤) mγ f := by
  classical
  let fα : Fintype α := Fintype.ofFinite α
  let fβ : Fintype β := Fintype.ofFinite β
  intro s _
  have hpre : f ⁻¹' s = ⋃ q ∈ (@Finset.univ (α × β) (@instFintypeProd α β fα fβ)).filter
      (fun q : α × β ↦ f q ∈ s), ({q.1} ×ˢ {q.2} : Set (α × β)) := by
    ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun q _ ↦ @MeasurableSet.prod α β ⊤ ⊤ _ _ trivial trivial

/-- Pushing forward the product of uniform coloring measures along `isingCombine` yields the
uniform coloring measure on $U_1 \sqcup U_2$. -/
theorem map_isingCombine_prod {U₁ U₂ U : Finset V} (hdisj : Disjoint U₁ U₂) (hU : U₁ ∪ U₂ = U)
    (C : Type*) [Fintype C] [Nonempty C] :
    @Measure.map ((U₁ → C) × (U₂ → C)) (U → C)
        (@Prod.instMeasurableSpace _ _ ⊤ ⊤) ⊤
        (Function.uncurry (isingCombine hU))
        (@Measure.prod _ _ ⊤ ⊤ (isingColoringMeasure U₁ C) (isingColoringMeasure U₂ C)) =
      isingColoringMeasure U C := by
  classical
  refine @Measure.ext _ ⊤ _ _ fun s _ ↦ ?_
  let e := isingCombineEquiv hdisj hU C
  have hfun : Function.uncurry (isingCombine hU) = e := rfl
  have hmeas_e : @Measurable ((U₁ → C) × (U₂ → C)) (U → C)
      (@Prod.instMeasurableSpace _ _ ⊤ ⊤) ⊤ e :=
    measurable_top_prod (mγ := ⊤) e
  rw [hfun, Measure.map_apply hmeas_e trivial]
  have hpre : e ⁻¹' s = (Finset.univ.filter (fun q ↦ e q ∈ s) : Finset ((U₁ → C) × (U₂ → C))) := by
    ext q; simp
  rw [hpre]
  have hprod_eval : ∀ q : (U₁ → C) × (U₂ → C),
      (@Measure.prod _ _ ⊤ ⊤ (isingColoringMeasure U₁ C) (isingColoringMeasure U₂ C)) {q} =
        (Fintype.card (U → C) : ℝ≥0∞)⁻¹ := by
    intro q
    rw [← Set.singleton_prod_singleton, @Measure.prod_prod _ _ ⊤ ⊤,
      isingColoringMeasure, isingColoringMeasure,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      @Measure.count_singleton _ ⊤, @Measure.count_singleton _ ⊤,
      mul_one, mul_one,
      ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)),
      ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e]
  have hsum : (@Measure.prod _ _ ⊤ ⊤ (isingColoringMeasure U₁ C) (isingColoringMeasure U₂ C))
      (Finset.univ.filter (fun q ↦ e q ∈ s) : Finset ((U₁ → C) × (U₂ → C))) =
      ∑ q ∈ Finset.univ.filter (fun q ↦ e q ∈ s),
        (@Measure.prod _ _ ⊤ ⊤ (isingColoringMeasure U₁ C) (isingColoringMeasure U₂ C)) {q} := by
    rw [← MeasureTheory.sum_measure_singleton]
  rw [hsum]
  simp_rw [hprod_eval]
  have hs_coe :
      s = ((Finset.univ.filter (fun y : U → C ↦ y ∈ s) : Finset (U → C)) : Set (U → C)) := by
    ext y; simp
  rw [Finset.sum_const, nsmul_eq_mul, isingColoringMeasure, smul_apply, smul_eq_mul,
    @Measure.count_apply _ ⊤ _ trivial, hs_coe, Set.encard_coe_eq_coe_finsetCard, mul_comm]
  congr 1
  norm_cast
  refine Finset.card_bij (fun q _ ↦ e q) (fun _ hq ↦ (Finset.mem_filter.mp hq).2)
    (fun _ _ _ _ h ↦ e.injective h) (fun y hy ↦ ⟨e.symm y,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩,
      e.apply_symm_apply y⟩)

/-- Decomposition of internal edge disagreements across a disjoint cut $U = U_1 \sqcup U_2$
(Section 3.2, line 424). -/
theorem isingDisagreementCount_isingCombine (G : SimpleGraph V) [DecidableRel G.Adj]
    {U₁ U₂ U : Finset V} (hdisj : Disjoint U₁ U₂) (hU : U₁ ∪ U₂ = U)
    {C : Type*} [DecidableEq C] (x₁ : U₁ → C) (x₂ : U₂ → C) :
    isingDisagreementCount G U (isingCombine hU x₁ x₂) =
      isingDisagreementCount G U₁ x₁ + isingDisagreementCount G U₂ x₂ +
        isingCutDisagreementCount G U₁ U₂ x₁ x₂ := by
  classical
  subst hU
  let P (e : Finset V) : Prop :=
    ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ G.Adj u v ∧
      ∀ (hu : u ∈ U₁ ∪ U₂) (hv : v ∈ U₁ ∪ U₂),
        isingCombine rfl x₁ x₂ ⟨u, hu⟩ ≠ isingCombine rfl x₁ x₂ ⟨v, hv⟩
  let A₁ := (U₁.powersetCard 2).filter P
  let A₂ := (U₂.powersetCard 2).filter P
  let A₁₂ := ((U₁ ×ˢ U₂).filter fun p ↦
    G.Adj p.1 p.2 ∧ ∀ (h1 : p.1 ∈ U₁) (h2 : p.2 ∈ U₂), x₁ ⟨p.1, h1⟩ ≠ x₂ ⟨p.2, h2⟩).image
    (fun p : V × V ↦ ({p.1, p.2} : Finset V))
  have hA₁_eq : A₁.card = isingDisagreementCount G U₁ x₁ := by
    rw [isingDisagreementCount]
    congr 1; ext e
    simp only [A₁, P, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨heU, hec⟩, u, hue, v, hve, huv, hadj, hx⟩ ↦
      ⟨⟨heU, hec⟩, u, hue, v, hve, huv, hadj, fun hu1 hv1 ↦ by
        have h1 := hx (Finset.mem_union_left _ hu1) (Finset.mem_union_left _ hv1)
        simpa [isingCombine, hu1, hv1] using h1⟩,
      fun ⟨⟨heU, hec⟩, u, hue, v, hve, huv, hadj, hx⟩ ↦
      ⟨⟨heU, hec⟩, u, hue, v, hve, huv, hadj, fun hu hv ↦ by
        have hu1 := heU hue; have hv1 := heU hve
        simpa [isingCombine, hu1, hv1] using hx hu1 hv1⟩⟩
  have hA₂_eq : A₂.card = isingDisagreementCount G U₂ x₂ := by
    rw [isingDisagreementCount]
    congr 1; ext e
    simp only [A₂, P, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨heU, hec⟩, u, hue, v, hve, huv, hadj, hx⟩ ↦
      ⟨⟨heU, hec⟩, u, hue, v, hve, huv, hadj, fun hu2 hv2 ↦ by
        have hu1 : u ∉ U₁ := Finset.disjoint_right.mp hdisj hu2
        have hv1 : v ∉ U₁ := Finset.disjoint_right.mp hdisj hv2
        have h1 := hx (Finset.mem_union_right _ hu2) (Finset.mem_union_right _ hv2)
        simpa [isingCombine, hu1, hv1] using h1⟩,
      fun ⟨⟨heU, hec⟩, u, hue, v, hve, huv, hadj, hx⟩ ↦
      ⟨⟨heU, hec⟩, u, hue, v, hve, huv, hadj, fun hu hv ↦ by
        have hu2 := heU hue; have hv2 := heU hve
        have hu1 : u ∉ U₁ := Finset.disjoint_right.mp hdisj hu2
        have hv1 : v ∉ U₁ := Finset.disjoint_right.mp hdisj hv2
        simpa [isingCombine, hu1, hv1] using hx hu2 hv2⟩⟩
  have hA₁₂_eq : A₁₂.card = isingCutDisagreementCount G U₁ U₂ x₁ x₂ := by
    rw [isingCutDisagreementCount]
    refine Finset.card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset V) := by
      have hmem : p₁.1 ∈ ({p₁.1, p₁.2} : Finset V) := by simp
      rwa [heq] at hmem
    have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset V) := by
      have hmem : p₁.2 ∈ ({p₁.1, p₁.2} : Finset V) := by simp
      rwa [heq] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have h1' : p₁.1 = p₂.1 := h1.resolve_right fun h ↦
      Finset.disjoint_left.mp hdisj hp₁.1.1 (h ▸ hp₂.1.2)
    have h2' : p₁.2 = p₂.2 := h2.resolve_left fun h ↦
      Finset.disjoint_left.mp hdisj (h ▸ hp₂.1.1) hp₁.1.2
    exact Prod.ext h1' h2'
  have hunion : ((U₁ ∪ U₂).powersetCard 2).filter P = A₁ ∪ A₂ ∪ A₁₂ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union, A₁, A₂, A₁₂,
      Finset.mem_image, Finset.mem_product]
    dsimp only [P]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨heU, hec⟩, u, hue, v, hve, huv, hadj, hx⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hec
      have haU := heU (by simp : a ∈ ({a, b} : Finset V))
      have hbU := heU (by simp : b ∈ ({a, b} : Finset V))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hue hve
      have hadj_ab : G.Adj a b := by
        rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
        · exact absurd rfl huv
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl huv
      have hx_ab : ∀ (ha : a ∈ U₁ ∪ U₂) (hb : b ∈ U₁ ∪ U₂),
          isingCombine rfl x₁ x₂ ⟨a, ha⟩ ≠ isingCombine rfl x₁ x₂ ⟨b, hb⟩ := by
        intro ha hb
        rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
        · exact absurd rfl huv
        · exact hx ha hb
        · exact (hx hb ha).symm
        · exact absurd rfl huv
      rcases Finset.mem_union.mp haU with ha1 | ha2 <;>
        rcases Finset.mem_union.mp hbU with hb1 | hb2
      · left; left
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨ha1, Finset.singleton_subset_iff.mpr hb1⟩,
          Finset.card_pair hab⟩, a, by simp, b, by simp, hab, hadj_ab, hx_ab⟩
      · right
        refine ⟨(a, b), ⟨⟨ha1, hb2⟩, hadj_ab, fun ha1' hb2' ↦ ?_⟩, rfl⟩
        have hb1 : b ∉ U₁ := Finset.disjoint_right.mp hdisj hb2'
        simpa [isingCombine, ha1', hb1] using
          hx_ab (Finset.mem_union_left _ ha1') (Finset.mem_union_right _ hb2')
      · right
        refine ⟨(b, a), ⟨⟨hb1, ha2⟩, hadj_ab.symm, fun hb1' ha2' ↦ ?_⟩, Finset.pair_comm b a⟩
        have ha1' : a ∉ U₁ := Finset.disjoint_right.mp hdisj ha2'
        simpa [isingCombine, hb1', ha1'] using
          (hx_ab (Finset.mem_union_right _ ha2') (Finset.mem_union_left _ hb1')).symm
      · left; right
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨ha2, Finset.singleton_subset_iff.mpr hb2⟩,
          Finset.card_pair hab⟩, a, by simp, b, by simp, hab, hadj_ab, hx_ab⟩
    · rintro ((h1 | h2) | ⟨⟨u, v⟩, ⟨⟨hu1, hv2⟩, hadj, hx⟩, rfl⟩)
      · exact ⟨⟨h1.1.1.trans Finset.subset_union_left, h1.1.2⟩, h1.2⟩
      · exact ⟨⟨h2.1.1.trans Finset.subset_union_right, h2.1.2⟩, h2.2⟩
      · have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj hu1 (h ▸ hv2)
        have hv1 : v ∉ U₁ := Finset.disjoint_right.mp hdisj hv2
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hu1,
          Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hv2)⟩,
          Finset.card_pair huv⟩, u, by simp, v, by simp, huv, hadj, fun hu hv ↦ ?_⟩
        simpa [isingCombine, hu1, hv1] using hx hu1 hv2
  have hd12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hsub1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he1).1).1
    have hsub2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he2).1).1
    have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he1).1).2
    obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hc
    exact Finset.disjoint_left.mp hdisj
      (hsub1 (by simp : a ∈ ({a, b} : Finset V))) (hsub2 (by simp : a ∈ ({a, b} : Finset V)))
  have hd12_12 : Disjoint (A₁ ∪ A₂) A₁₂ := by
    rw [Finset.disjoint_left]
    intro e he12 hecross
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hecross
    obtain ⟨hp_mem, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu1, hv2⟩ := Finset.mem_product.mp hp_mem
    rcases Finset.mem_union.mp he12 with he1 | he2
    · have hsub1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he1).1).1
      exact Finset.disjoint_left.mp hdisj (hsub1 (by simp : v ∈ ({u, v} : Finset V))) hv2
    · have hsub2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he2).1).1
      exact Finset.disjoint_left.mp hdisj hu1 (hsub2 (by simp : u ∈ ({u, v} : Finset V)))
  rw [isingDisagreementCount, hunion, Finset.card_union_of_disjoint hd12_12,
    Finset.card_union_of_disjoint hd12, hA₁_eq, hA₂_eq, hA₁₂_eq]

/-- Exact factorization $f_{U_1 \sqcup U_2}(\mathrm{isingCombine}(x_1, x_2)) = f_{U_1}(x_1)
f_{U_2}(x_2) h_{U_1, U_2}(x_1, x_2)$ (Section 3.2, lines 424 & 438). -/
theorem isingDensity_isingCombine (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ)
    {U₁ U₂ U : Finset V} (hdisj : Disjoint U₁ U₂) (hU : U₁ ∪ U₂ = U)
    {C : Type*} [DecidableEq C] (x₁ : U₁ → C) (x₂ : U₂ → C) :
    isingDensity G β U (isingCombine hU x₁ x₂) =
      isingDensity G β U₁ x₁ * isingDensity G β U₂ x₂ *
        isingCutDensity G β U₁ U₂ x₁ x₂ := by
  rw [isingDensity, isingDensity, isingDensity, isingCutDensity,
    isingDisagreementCount_isingCombine G hdisj hU x₁ x₂]
  push_cast
  rw [show -2 * β * ((isingDisagreementCount G U₁ x₁ : ℝ) +
      (isingDisagreementCount G U₂ x₂ : ℝ) +
      (isingCutDisagreementCount G U₁ U₂ x₁ x₂ : ℝ)) =
    (-2 * β * (isingDisagreementCount G U₁ x₁ : ℝ) +
     -2 * β * (isingDisagreementCount G U₂ x₂ : ℝ)) +
    -2 * β * (isingCutDisagreementCount G U₁ U₂ x₁ x₂ : ℝ) by ring,
    Real.exp_add, Real.exp_add]

/-- Recursive vertex-cut tree for `Ising-AR-stitch-base(β, E, V)` (Section 3.2, lines 426–442). -/
inductive IsingCutTree (V : Type*) : Type _
  | singleton (v : V) : IsingCutTree V
  | cut (left right : IsingCutTree V) : IsingCutTree V

/-- Vertex subset $U \subseteq V$ covered by an `IsingCutTree`. -/
def IsingCutTree.verts : IsingCutTree V → Finset V
  | .singleton v => {v}
  | .cut left right => left.verts ∪ right.verts

/-- Disjoint-cut validity of an `IsingCutTree`. -/
inductive IsingCutTree.Valid : IsingCutTree V → Prop
  | singleton (v : V) : IsingCutTree.Valid (.singleton v)
  | cut {left right : IsingCutTree V}
      (hleft : left.Valid) (hright : right.Valid)
      (hdisj : Disjoint left.verts right.verts) :
      IsingCutTree.Valid (.cut left right)

/-- Compile an `IsingCutTree V` into a `StitchBaseTree (T.verts → C)` (Section 3.2,
lines 426–442). -/
def IsingCutTree.toStitchBaseTree (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ)
    (C : Type*) [Fintype C] [Nonempty C] [DecidableEq C] :
    (T : IsingCutTree V) → StitchBaseTree (T.verts → C)
  | .singleton v =>
      .leaf ⊤ (fun _ ↦ Classical.arbitrary C)
        (isingColoringMeasure {v} C) (isingDensity G β {v})
  | .cut left right =>
      .split ⊤ (fun _ ↦ Classical.arbitrary C)
        (isingColoringMeasure (left.verts ∪ right.verts) C)
        (isingDensity G β (left.verts ∪ right.verts))
        (left.toStitchBaseTree G β C) (right.toStitchBaseTree G β C)
        (isingCombine rfl) (isingCutDensity G β left.verts right.verts)

theorem IsingCutTree.toStitchBaseTree_measSpace (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ)
    (C : Type*) [Fintype C] [Nonempty C] [DecidableEq C] (T : IsingCutTree V) :
    (T.toStitchBaseTree G β C).measSpace = ⊤ := by
  cases T <;> rfl

theorem IsingCutTree.toStitchBaseTree_refMeasure (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ)
    (C : Type*) [Fintype C] [Nonempty C] [DecidableEq C] (T : IsingCutTree V) :
    (T.toStitchBaseTree G β C).refMeasure ≍ isingColoringMeasure T.verts C := by
  cases T <;> rfl

theorem IsingCutTree.toStitchBaseTree_density (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ)
    (C : Type*) [Fintype C] [Nonempty C] [DecidableEq C] (T : IsingCutTree V) :
    (T.toStitchBaseTree G β C).density = isingDensity G β T.verts := by
  cases T <;> rfl

theorem IsingCutTree.Valid.toStitchBaseTree (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) (C : Type*) [Fintype C] [Nonempty C] [DecidableEq C]
    {T : IsingCutTree V} (hv : T.Valid) :
    (T.toStitchBaseTree G β C).Valid := by
  induction hv with
  | singleton v =>
    exact .leaf ⊤ (fun _ ↦ Classical.arbitrary C) (isingColoringMeasure {v} C)
      (isingDensity G β {v}) (fun {_} _ ↦ trivial)
      (fun x ↦ (isingDensity_pos G β {v} x).le) (isingDensity_le_one G hβ {v})
  | cut hleft hright hdisj ihL ihR =>
    rename_i left right
    have hmL := IsingCutTree.toStitchBaseTree_measSpace G β C left
    have hmR := IsingCutTree.toStitchBaseTree_measSpace G β C right
    have hrL := IsingCutTree.toStitchBaseTree_refMeasure G β C left
    have hrR := IsingCutTree.toStitchBaseTree_refMeasure G β C right
    have hdL := IsingCutTree.toStitchBaseTree_density G β C left
    have hdR := IsingCutTree.toStitchBaseTree_density G β C right
    have hcomb' : @Measurable _ ((left.verts ∪ right.verts : Finset V) → C)
        (@Prod.instMeasurableSpace _ _ (left.toStitchBaseTree G β C).measSpace
          (right.toStitchBaseTree G β C).measSpace)
        ⊤ (Function.uncurry (isingCombine rfl)) := by
      rw [hmL, hmR]
      exact measurable_top_prod (mγ := ⊤) (Function.uncurry (isingCombine rfl))
    have hmap' : @Measure.map _ ((left.verts ∪ right.verts : Finset V) → C)
        (@Prod.instMeasurableSpace _ _ (left.toStitchBaseTree G β C).measSpace
          (right.toStitchBaseTree G β C).measSpace) ⊤
        (Function.uncurry (isingCombine rfl))
        (@Measure.prod _ _ (left.toStitchBaseTree G β C).measSpace
          (right.toStitchBaseTree G β C).measSpace
          (left.toStitchBaseTree G β C).refMeasure
          (right.toStitchBaseTree G β C).refMeasure) =
        isingColoringMeasure (left.verts ∪ right.verts) C := by
      convert map_isingCombine_prod hdisj rfl C using 2
      · rw [hmL, hmR]
      · congr 1
    have hh₁₂' : @Measurable _ ℝ
        (@Prod.instMeasurableSpace _ _ (left.toStitchBaseTree G β C).measSpace
          (right.toStitchBaseTree G β C).measSpace)
        _ (Function.uncurry (isingCutDensity G β left.verts right.verts)) := by
      rw [hmL, hmR]
      exact measurable_top_prod (Function.uncurry (isingCutDensity G β left.verts right.verts))
    exact .split ⊤ (fun _ ↦ Classical.arbitrary C)
      (isingColoringMeasure (left.verts ∪ right.verts) C)
      (isingDensity G β (left.verts ∪ right.verts)) (fun {_} _ ↦ trivial)
      (fun x ↦ (isingDensity_pos G β (left.verts ∪ right.verts) x).le)
      (isingDensity_le_one G hβ (left.verts ∪ right.verts))
      (left.toStitchBaseTree G β C) (right.toStitchBaseTree G β C)
      ihL ihR (isingCombine rfl) hcomb' hmap'
      (isingCutDensity G β left.verts right.verts) hh₁₂'
      (fun x₁ x₂ ↦ (isingCutDensity_pos G β left.verts right.verts x₁ x₂).le)
      (isingCutDensity_le_one G hβ left.verts right.verts)
      (fun x₁ x₂ ↦ by
        rw [hdL, hdR]
        exact isingDensity_isingCombine G β hdisj rfl x₁ x₂)

/-- Exactness of `Ising-AR-stitch-base(β, E, V)` (Section 3.2, lines 426–442): for any
ferromagnetic inverse temperature `0 ≤ β` and valid cut tree `T`, `Ising-AR-stitch-base`
terminates a.s. and produces colorings distributed according to the exact Boltzmann/Gibbs target
measure `rejectionTargetMeasure (isingColoringMeasure T.verts C) (isingDensity G β T.verts)`. -/
theorem map_isingStitchBaseOutput_eq_rejectionTargetMeasure (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) (C : Type*) [Fintype C] [Nonempty C] [DecidableEq C]
    {T : IsingCutTree V} (hv : T.Valid) :
    let t := T.toStitchBaseTree G β C
    (∀ᵐ s ∂t.streamMeasure, ∃ k : ℕ, s k ∈ t.stepAccept) ∧
      @Measure.map (ℕ → t.StepType) (T.verts → C) _ ⊤ t.output t.streamMeasure =
        @ProbabilityTheory.rejectionTargetMeasure (T.verts → C) ⊤
          (isingColoringMeasure T.verts C) (isingDensity G β T.verts (C := C)) := by
  intro t
  have hvt : t.Valid := hv.toStitchBaseTree G hβ C
  have hpart : t.partitionIntegral =
      ∫ x, isingDensity G β T.verts (C := C) x ∂isingColoringMeasure T.verts C := by
    cases T <;> rfl
  have hZ : 0 < t.partitionIntegral := by
    rw [hpart]; exact integral_isingDensity_pos G β T.verts C
  have hm : t.measSpace = ⊤ := T.toStitchBaseTree_measSpace G β C
  have htarg : t.targetMeasure ≍
      @ProbabilityTheory.rejectionTargetMeasure (T.verts → C) ⊤
        (isingColoringMeasure T.verts C) (isingDensity G β T.verts (C := C)) := by
    rw [StitchBaseTree.targetMeasure_def]
    have _ := T.toStitchBaseTree_refMeasure G β C
    have _ := T.toStitchBaseTree_density G β C
    congr 1
  refine ⟨ae_terminates_arStitchBase hvt hZ, ?_⟩
  have h_eq : @Measure.map (ℕ → t.StepType) (T.verts → C) _ ⊤ t.output t.streamMeasure ≍
      @Measure.map (ℕ → t.StepType) (T.verts → C) _ t.measSpace t.output t.streamMeasure := by
    congr 1; exact hm.symm
  exact eq_of_heq (h_eq.trans
    ((heq_of_eq (map_arStitchBaseOutput_eq_rejectionTargetMeasure hvt hZ)).trans htarg))

end IsingStitchBase

/-! ### 3. Concrete Non-Vacuity Witnesses (`[0, 1]^2` Strauss & 4-cycle Ising) -/

section ConcreteWitnesses

/-- Concrete Figure 1 / Section 3.1 witness on $[0, 1]^2$ with $\lambda = 200$, $r = 3/20$,
and $\gamma = 0$: bisecting $[0, 1]^2$ into two halves $[0, 1/2) \times [0, 1]$ and
$[1/2, 1] \times [0, 1]$ gives a valid `StraussRegionTree` whose `Strauss-AR-stitch-base`
output equals the exact hard-core Strauss Gibbs specification measure. -/
def straussUnitSquareHalfTree : StraussRegionTree 2 :=
  .split
    (.leaf {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ico (0 : ℝ) (1 / 2) ∧ x 1 ∈ Icc (0 : ℝ) 1})
    (.leaf {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (1 / 2 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1})

theorem straussUnitSquareHalfTree_valid : straussUnitSquareHalfTree.Valid := by
  have hm0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have hm1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have hL : MeasurableSet
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ico (0 : ℝ) (1 / 2) ∧ x 1 ∈ Icc (0 : ℝ) 1} :=
    (hm0 measurableSet_Ico).inter (hm1 measurableSet_Icc)
  have hR : MeasurableSet
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (1 / 2 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} :=
    (hm0 measurableSet_Icc).inter (hm1 measurableSet_Icc)
  have hsubL :
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ico (0 : ℝ) (1 / 2) ∧ x 1 ∈ Icc (0 : ℝ) 1} ⊆
        unitCube 2 := by
    intro x hx
    refine mem_unitCube.mpr fun i ↦ ?_
    fin_cases i
    · exact ⟨hx.1.1, hx.1.2.le.trans (by norm_num)⟩
    · exact hx.2
  have hsubR :
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (1 / 2 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} ⊆
        unitCube 2 := by
    intro x hx
    refine mem_unitCube.mpr fun i ↦ ?_
    fin_cases i
    · exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1.1, hx.1.2⟩
    · exact hx.2
  refine .split (.leaf hL (ne_top_of_le_ne_top (volume_unitCube 2 ▸ ENNReal.one_ne_top)
      (measure_mono hsubL)))
    (.leaf hR (ne_top_of_le_ne_top (volume_unitCube 2 ▸ ENNReal.one_ne_top)
      (measure_mono hsubR))) ?_
  rw [Set.disjoint_left]
  intro x hxL hxR
  linarith [hxL.1.2, hxR.1.1]

theorem straussUnitSquareHalfTree_region :
    straussUnitSquareHalfTree.region = unitCube 2 := by
  ext x
  simp only [straussUnitSquareHalfTree, StraussRegionTree.region, mem_union, mem_ofPred_eq,
    mem_unitCube, Fin.forall_fin_two, mem_Ico, mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro (⟨⟨h0, h1⟩, h2⟩ | ⟨⟨h0, h1⟩, h2⟩)
    · exact ⟨⟨h0, h1.le.trans (by norm_num)⟩, h2⟩
    · exact ⟨⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans h0, h1⟩, h2⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩
    by_cases hhalf : x 0 < 1 / 2
    · exact Or.inl ⟨⟨h0, hhalf⟩, h2⟩
    · exact Or.inr ⟨⟨not_lt.mp hhalf, h1⟩, h2⟩

theorem map_straussUnitSquareHalfTree_fig1 :
    let t := straussUnitSquareHalfTree.toStitchBaseTree 200 0 (3 / 20)
    (∀ᵐ s ∂t.streamMeasure, ∃ k : ℕ, s k ∈ t.stepAccept) ∧
      @Measure.map (ℕ → t.StepType) (PointConfig (EuclideanSpace ℝ (Fin 2)))
        _ inferInstance t.output t.streamMeasure =
        gibbsSpecMeasure volume (straussGibbsPotential 0 (3 / 20)) 200 (straussGibbsBeta 0)
          (unitCube 2) PointConfig.empty := by
  simpa [straussUnitSquareHalfTree_region] using
    map_straussStitchBaseOutput_eq_gibbsSpecMeasure 200 straussUnitSquareHalfTree_valid

/-- Concrete Section 3.2 witness on a 4-vertex path/cycle graph (`Fin 4`) with binary spins
`Bool` and inverse temperature $\beta = 1$: bisecting `{0, 1, 2, 3}` into `{0, 1}` and `{2, 3}`
yields exact Boltzmann/Gibbs samples from `Ising-AR-stitch-base`. -/
def isingFin4CutTree : IsingCutTree (Fin 4) :=
  .cut (.cut (.singleton 0) (.singleton 1)) (.cut (.singleton 2) (.singleton 3))

theorem isingFin4CutTree_valid : isingFin4CutTree.Valid := by
  refine .cut (.cut (.singleton 0) (.singleton 1) (by decide))
    (.cut (.singleton 2) (.singleton 3) (by decide)) (by decide)

theorem map_isingFin4CutTree_witness (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] :
    let t := isingFin4CutTree.toStitchBaseTree G 1 Bool
    (∀ᵐ s ∂t.streamMeasure, ∃ k : ℕ, s k ∈ t.stepAccept) ∧
      @Measure.map (ℕ → t.StepType) (isingFin4CutTree.verts → Bool) _ ⊤
        t.output t.streamMeasure =
        @ProbabilityTheory.rejectionTargetMeasure (isingFin4CutTree.verts → Bool) ⊤
          (isingColoringMeasure isingFin4CutTree.verts Bool)
          (isingDensity G 1 isingFin4CutTree.verts) :=
  map_isingStitchBaseOutput_eq_rejectionTargetMeasure G zero_le_one Bool isingFin4CutTree_valid

end ConcreteWitnesses

end Papers.arxiv_2012_08665
