module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Coey, Lea Kapelevich, Juan Pablo
   Vielma, "Solving natural conic formulations with Hypatia.jl", arXiv:2005.01136,
   https://arxiv.org/abs/2005.01136. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_01136.LogAndDetCones

import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact

/-!
# Matrix Conic Applications and Extended Formulation Combinators

This module formalizes under standard Lean axioms the Cartesian product and composition
combinators for conic extended formulations, the full standard-cone extended formulations for the
root-determinant, log-determinant, and eliminated $\ell_1$-norm cones, the natural-versus-extended
formulation dimension and barrier-parameter summary, and the four matrix/vector conic optimization
families from Coey, Kapelevich, and Vielma, *Solving natural conic formulations with Hypatia.jl*
(`arXiv:2005.01136`, Section 4 summary table and Subsections 5.1–5.4).

## Main declarations

- `Papers.arxiv_2005_01136.prodProperCone`, `Papers.arxiv_2005_01136.mem_prodProperCone_iff`,
  `Papers.arxiv_2005_01136.innerDual_prodProperCone`,
  `Papers.arxiv_2005_01136.ExtendedFormulation.prod`,
  `Papers.arxiv_2005_01136.ExtendedFormulation.trans`,
  `Papers.arxiv_2005_01136.rootDetConeFullEF`, `Papers.arxiv_2005_01136.logDetConeFullEF`,
  `Papers.arxiv_2005_01136.l1ConeElimEF`, `Papers.arxiv_2005_01136.ConeFormStats`,
  `Papers.arxiv_2005_01136.sdim_add`, `Papers.arxiv_2005_01136.one_add_mul_lt_sdim_add`.
- `Papers.arxiv_2005_01136.portfolioNF`,
  `Papers.arxiv_2005_01136.mem_primalFeasible_portfolioNF_iff`,
  `Papers.arxiv_2005_01136.exists_isPrimalOptimal_portfolioNF`,
  `Papers.arxiv_2005_01136.portfolioEF`, `Papers.arxiv_2005_01136.portfolioElimEF`.
- `Papers.arxiv_2005_01136.matrixCompletionNF`, `Papers.arxiv_2005_01136.matrixCompletionEFExp`,
  `Papers.arxiv_2005_01136.pairVec_mem_primalFeasible_matrixCompletionNF_iff`,
  `Papers.arxiv_2005_01136.matrixCompletion_benchmark_k5_l50`.
- `Papers.arxiv_2005_01136.matrixRegressionNF`, `Papers.arxiv_2005_01136.matrixRegressionEF`,
  `Papers.arxiv_2005_01136.primalOptVal_matrixRegressionNF`,
  `Papers.arxiv_2005_01136.exists_isPrimalOptimal_matrixRegressionNF`,
  `Papers.arxiv_2005_01136.matrixRegression_dims_square`.
- `Papers.arxiv_2005_01136.infoMatrix`, `Papers.arxiv_2005_01136.expDesignRtdetNF`,
  `Papers.arxiv_2005_01136.expDesignLogdetNF`, `Papers.arxiv_2005_01136.expDesignRtdetEFExp`,
  `Papers.arxiv_2005_01136.expDesignLogdetEF`,
  `Papers.arxiv_2005_01136.exists_posDef_infoMatrix_of_uniform`,
  `Papers.arxiv_2005_01136.exists_isPrimalOptimal_tailVec_expDesignRtdetNF_iff_logdetNF`,
  `Papers.arxiv_2005_01136.expDesignLogdet_dims_two_mul`,
  `Papers.arxiv_2005_01136.expDesign_witness_k2_m2`.

## Source correspondence

- `sections/cones.tex` (, lines 55–82) and `sections/conclusion.tex`
  (, lines 11–17): `prodProperCone`, `ExtendedFormulation.prod`,
  `ExtendedFormulation.trans`, `rootDetConeFullEF`, `logDetConeFullEF`, `l1ConeElimEF`,
  `ConeFormStats` (`linfConeStats`, `l1ConeStats`, `spectralNormConeStats`,
  `nuclearNormConeStats`, `geomMeanConeStats`, `rootDetConeStats`, `logConeStats`,
  `logDetConeStats`, `wsosConeStats`, `wsosDualConeStats`, `matWsosConeStats`), `sdim_add`, and
  dimensional advantage inequalities. Composing `logDetConeEF` (`\mathrm{sd}(d)` auxiliary
  variables) with `logConeEF` (`d` auxiliary variables) gives `sdim d + d` auxiliary variables in
  `logDetConeFullEF` and `logDetConeStats`, matching `\bar{n} = (1 + 2k) + (\mathrm{sd}(k) + k)`
  (`1426` at `k = 50`) in `tables/expdesign.tex` (, line 23),
  whereas  line 75 prints `1 + d + \mathrm{sd}(d)`.
- `sections/testing/portfolio.tex` and
  `tables/portfolio.tex`: `portfolioNF`,
  `mem_primalFeasible_portfolioNF_iff`, `exists_isPrimalOptimal_portfolioNF`, `portfolioEF`,
  `portfolioElimEF`, `portfolioElimEF_dims`.
- `sections/testing/matrixcompletion.tex` and `tables/matrixcompletion.tex`: `knownEntries`,
  `missingEntries`, `matrixCompletionNF`,
  `pairVec_mem_primalFeasible_matrixCompletionNF_iff`, `matrixCompletionEFExp`,
  `matrixCompletion_benchmark_k5_l50`.
- `sections/testing/matrixregression.tex` and `tables/matrixregression.tex`:
  `matrixRegressionNF`, `primalOptVal_matrixRegressionNF`,
  `exists_isPrimalOptimal_matrixRegressionNF`, `matrixRegressionEF`,
  `matrixRegression_dims_square`.
- `sections/testing/expdesign.tex` and `tables/expdesign.tex`:
  `infoMatrix`, `pairVec_box_mem_linfCone_iff`, `expDesignFeasible`,
  `exists_posDef_infoMatrix_of_uniform`, `expDesignRtdetNF`, `expDesignLogdetNF`,
  `exists_isPrimalOptimal_tailVec_expDesignRtdetNF_iff_logdetNF`, `expDesignRtdetEFExp`,
  `expDesignLogdetEF`, `expDesignLogdet_dims_two_mul`, `expDesign_witness_k2_m2`.

## Formalization Notes

- In `sections/cones.tex` (, line 75), the auxiliary-variable count $\bar{n}$
  for $\mathcal{K}_{\mathrm{logdet}}$ is printed as $1 + d + \mathrm{sd}(d)$ (matching the
  $\mathcal{K}_{\mathrm{rtdet}}$ row on line 73), whereas composing
  ($\mathrm{sd}(d)$ auxiliary variables) with  ($d$ auxiliary variables)
  introduces $\mathrm{sd}(d) + d$ auxiliary variables (`logDetConeFullEF`, `logDetConeStats`),
  matching the reported $\bar{n} = 1426 = (1 + 2 \cdot 50) + (\mathrm{sd}(50) + 50)$ at $k = 50$ in
  `tables/expdesign.tex` (, line 23) rather than $1427$
  (`logDetConeStats_table1_nAux_discrepancy`).
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2005_01136

/-! ### 1. Product & composition combinators, standard-cone EFs, and formulation statistics -/

/-- Flattened Euclidean Cartesian product $\mathcal{K}_1 \times \mathcal{K}_2 \subset
\mathbb{R}^{q_1 + q_2}$ of two proper cones. -/
noncomputable def prodProperCone {q₁ q₂ : ℕ}
    (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₁)))
    (K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₂))) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (q₁ + q₂))) :=
  (K₁.prodLp K₂).comap (splitAddEquiv q₁ q₂).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma prodProperCone_def {q₁ q₂ : ℕ}
    (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₁)))
    (K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₂))) :
    prodProperCone K₁ K₂ =
      (K₁.prodLp K₂).comap
        (splitAddEquiv q₁ q₂).symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl

@[simp, grind =] lemma mem_prodProperCone_iff_parts {q₁ q₂ : ℕ}
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₁))}
    {K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₂))}
    {z : EuclideanSpace ℝ (Fin (q₁ + q₂))} :
    z ∈ prodProperCone K₁ K₂ ↔ leftVec z ∈ K₁ ∧ rightVec z ∈ K₂ := by
  rw [prodProperCone_def, ProperCone.mem_comap]
  change (splitAddEquiv q₁ q₂).symm z ∈ K₁.prodLp K₂ ↔ _
  rw [ProperCone.mem_prodLp_iff]; rfl

theorem mem_prodProperCone_iff {q₁ q₂ : ℕ}
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₁))}
    {K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₂))}
    {s₁ : EuclideanSpace ℝ (Fin q₁)} {s₂ : EuclideanSpace ℝ (Fin q₂)} :
    appendVec s₁ s₂ ∈ prodProperCone K₁ K₂ ↔ s₁ ∈ K₁ ∧ s₂ ∈ K₂ := by simp

@[simp] theorem innerDual_prodProperCone {q₁ q₂ : ℕ}
    (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₁)))
    (K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₂))) :
    ProperCone.innerDual (prodProperCone K₁ K₂ : Set (EuclideanSpace ℝ (Fin (q₁ + q₂)))) =
      prodProperCone
        (ProperCone.innerDual (K₁ : Set (EuclideanSpace ℝ (Fin q₁))))
        (ProperCone.innerDual (K₂ : Set (EuclideanSpace ℝ (Fin q₂)))) := by
  ext z
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_prodProperCone_iff_parts]
  refine ⟨fun hz ↦ ⟨fun x₁ hx₁ ↦ ?_, fun x₂ hx₂ ↦ ?_⟩, fun ⟨hz₁, hz₂⟩ x hx ↦ ?_⟩
  · have h0 := hz (mem_prodProperCone_iff.mpr ⟨hx₁, K₂.zero_mem⟩)
    rwa [← appendVec_leftVec_rightVec z, inner_appendVec, inner_zero_left, add_zero] at h0
  · have h0 := hz (mem_prodProperCone_iff.mpr ⟨K₁.zero_mem, hx₂⟩)
    rwa [← appendVec_leftVec_rightVec z, inner_appendVec, inner_zero_left, zero_add] at h0
  · obtain ⟨hx₁, hx₂⟩ := mem_prodProperCone_iff_parts.mp hx
    rw [← appendVec_leftVec_rightVec x, ← appendVec_leftVec_rightVec z, inner_appendVec]
    exact add_nonneg (hz₁ hx₁) (hz₂ hx₂)

namespace ExtendedFormulation

/-- Re-indexes auxiliary, equality, and target-cone dimensions along natural-number equalities. -/
noncomputable def castDims {q nAux pAux qBar nAux' pAux' qBar' : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    (ef : ExtendedFormulation K nAux pAux qBar)
    (hn : nAux = nAux') (hp : pAux = pAux') (hq : qBar = qBar') :
    ExtendedFormulation K nAux' pAux' qBar' :=
  hn ▸ hp ▸ hq ▸ ef

/-- Cartesian product of two extended formulations onto `prodProperCone K₁ K₂`. -/
noncomputable def prod {q₁ q₂ n₁ p₁ qBar₁ n₂ p₂ qBar₂ : ℕ}
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₁))}
    {K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₂))}
    (ef₁ : ExtendedFormulation K₁ n₁ p₁ qBar₁)
    (ef₂ : ExtendedFormulation K₂ n₂ p₂ qBar₂) :
    ExtendedFormulation (prodProperCone K₁ K₂) (n₁ + n₂) (p₁ + p₂) (qBar₁ + qBar₂) where
  C := appendCLM (ef₁.C.comp (leftVecCLM q₁ q₂)) (ef₂.C.comp (rightVecCLM q₁ q₂))
  D := appendCLM (ef₁.D.comp (leftVecCLM n₁ n₂)) (ef₂.D.comp (rightVecCLM n₁ n₂))
  H₀ := appendVec ef₁.H₀ ef₂.H₀
  Hs := appendCLM (ef₁.Hs.comp (leftVecCLM q₁ q₂)) (ef₂.Hs.comp (rightVecCLM q₁ q₂))
  Hu := appendCLM (ef₁.Hu.comp (leftVecCLM n₁ n₂)) (ef₂.Hu.comp (rightVecCLM n₁ n₂))
  KBar := prodProperCone ef₁.KBar ef₂.KBar
  equiv_iff s := by
    rw [mem_prodProperCone_iff_parts, ef₁.equiv_iff (leftVec s), ef₂.equiv_iff (rightVec s)]
    refine ⟨fun ⟨⟨u₁, hC₁, hH₁⟩, ⟨u₂, hC₂, hH₂⟩⟩ ↦ ⟨appendVec u₁ u₂, ?_, ?_⟩,
      fun ⟨u, hC, hH⟩ ↦ ?_⟩
    · simp [appendCLM_apply, ← appendVec_add, hC₁, hC₂]
    · simp only [appendCLM_apply, ContinuousLinearMap.comp_apply, leftVecCLM_apply,
        rightVecCLM_apply, leftVec_appendVec, rightVec_appendVec, ← appendVec_add,
        mem_prodProperCone_iff]
      exact ⟨hH₁, hH₂⟩
    · simp only [appendCLM_apply, ContinuousLinearMap.comp_apply, leftVecCLM_apply,
        rightVecCLM_apply, ← appendVec_add, appendVec_eq_zero_iff] at hC
      simp only [appendCLM_apply, ContinuousLinearMap.comp_apply, leftVecCLM_apply,
        rightVecCLM_apply, ← appendVec_add, mem_prodProperCone_iff] at hH
      exact ⟨⟨leftVec u, hC.1, hH.1⟩, ⟨rightVec u, hC.2, hH.2⟩⟩

/-- Sequential composition of an extended formulation `ef₁` of `K` with an extended formulation
`ef₂` of `ef₁.KBar` under homogeneous equality compatibility `ef₂.C ef₁.H₀ = 0`. -/
noncomputable def trans {q n₁ p₁ q₁ n₂ p₂ q₂ : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    (ef₁ : ExtendedFormulation K n₁ p₁ q₁)
    (ef₂ : ExtendedFormulation ef₁.KBar n₂ p₂ q₂)
    (hH₀ : ef₂.C ef₁.H₀ = 0) :
    ExtendedFormulation K (n₁ + n₂) (p₁ + p₂) q₂ where
  C := appendCLM ef₁.C (ef₂.C.comp ef₁.Hs)
  D := appendCLM (ef₁.D.comp (leftVecCLM n₁ n₂))
    ((ef₂.C.comp (ef₁.Hu.comp (leftVecCLM n₁ n₂))) + ef₂.D.comp (rightVecCLM n₁ n₂))
  H₀ := ef₂.H₀ + ef₂.Hs ef₁.H₀
  Hs := ef₂.Hs.comp ef₁.Hs
  Hu := (ef₂.Hs.comp (ef₁.Hu.comp (leftVecCLM n₁ n₂))) + ef₂.Hu.comp (rightVecCLM n₁ n₂)
  KBar := ef₂.KBar
  equiv_iff s := by
    rw [ef₁.equiv_iff s]
    have hC_eq (u₁ : EuclideanSpace ℝ (Fin n₁)) (u₂ : EuclideanSpace ℝ (Fin n₂)) :
        ef₂.C (ef₁.H₀ + ef₁.Hs s + ef₁.Hu u₁) + ef₂.D u₂ =
          ef₂.C (ef₁.Hs s) + (ef₂.C (ef₁.Hu u₁) + ef₂.D u₂) := by
      rw [map_add, map_add, hH₀, zero_add, add_assoc]
    have hH_eq (u₁ : EuclideanSpace ℝ (Fin n₁)) (u₂ : EuclideanSpace ℝ (Fin n₂)) :
        ef₂.H₀ + ef₂.Hs (ef₁.H₀ + ef₁.Hs s + ef₁.Hu u₁) + ef₂.Hu u₂ =
          (ef₂.H₀ + ef₂.Hs ef₁.H₀) + ef₂.Hs (ef₁.Hs s) +
            (ef₂.Hs (ef₁.Hu u₁) + ef₂.Hu u₂) := by
      rw [map_add, map_add]; abel
    refine ⟨fun ⟨u₁, hC₁, hmem₁⟩ ↦ ?_, fun ⟨u, hC, hH⟩ ↦ ?_⟩
    · obtain ⟨u₂, hC₂, hH₂⟩ := (ef₂.equiv_iff _).mp hmem₁
      refine ⟨appendVec u₁ u₂, ?_, ?_⟩
      · simp only [appendCLM_apply, ContinuousLinearMap.comp_apply, add_apply,
          leftVecCLM_apply, rightVecCLM_apply, leftVec_appendVec, rightVec_appendVec,
          ← appendVec_add, appendVec_eq_zero_iff]
        exact ⟨hC₁, (hC_eq u₁ u₂).symm.trans hC₂⟩
      · simp only [ContinuousLinearMap.comp_apply, add_apply,
          leftVecCLM_apply, rightVecCLM_apply, leftVec_appendVec, rightVec_appendVec]
        rwa [← hH_eq u₁ u₂]
    · simp only [appendCLM_apply, ContinuousLinearMap.comp_apply, add_apply,
        leftVecCLM_apply, rightVecCLM_apply, ← appendVec_add, appendVec_eq_zero_iff] at hC
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        leftVecCLM_apply, rightVecCLM_apply] at hH
      refine ⟨leftVec u, hC.1, (ef₂.equiv_iff _).mpr ⟨rightVec u, ?_, ?_⟩⟩
      · rw [hC_eq]; exact hC.2
      · rw [hH_eq]; exact hH

end ExtendedFormulation

/-- Full standard-cone extended formulation of `rootDetCone d hd` into
`flatExpProdCone d × psdVecCone (d + d)` via `rootDetConeEF` and `geomMeanConeEF`. -/
noncomputable def rootDetConeFullEF (d : ℕ) (hd : 0 < d) :
    ExtendedFormulation (rootDetCone d hd) (sdim d + (1 + d)) 0
      ((2 + 3 * d) + sdim (d + d)) :=
  (rootDetConeEF d hd).trans
    ((geomMeanConeEF d hd).prod (ExtendedFormulation.refl (psdVecCone (d + d)))) (map_zero _)

/-- Full standard-cone extended formulation of `logDetCone d hd` into
`flatOneExpProdCone d × psdVecCone (d + d)` via `logDetConeEF` and `logConeEF`. -/
noncomputable def logDetConeFullEF (d : ℕ) (hd : 0 < d) :
    ExtendedFormulation (logDetCone d hd) (sdim d + d) 0
      ((1 + 3 * d) + sdim (d + d)) :=
  (logDetConeEF d hd).trans
    ((logConeEF d hd).prod (ExtendedFormulation.refl (psdVecCone (d + d)))) (map_zero _)

/-- Eliminated characterization of `l1Cone d` obtained by substituting $\lambda = \theta - w$:
$(u, w) \in \mathcal{K}_{\ell_\infty}^\ast$ iff $\exists \theta \in \mathbb{R}^d$ with
$\theta \ge 0$, $\theta - w \ge 0$, and $u - 2 e^\top \theta + e^\top w \ge 0$. -/
theorem pairVec_mem_l1Cone_iff_exists_elim {d : ℕ} (u : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    pairVec u w ∈ l1Cone d ↔
      ∃ θ : EuclideanSpace ℝ (Fin d),
        (∀ i : Fin d, 0 ≤ θ i) ∧ (∀ i : Fin d, 0 ≤ (θ - w) i) ∧
          0 ≤ u - 2 * inner ℝ (onesVec d) θ + inner ℝ (onesVec d) w := by
  rw [pairVec_mem_l1Cone_iff_exists]
  refine ⟨fun ⟨θ, lmd, hθ, hl, hw, hsum⟩ ↦ ⟨θ, hθ, fun i ↦ ?_, ?_⟩,
    fun ⟨θ, hθ, hθw, hsum⟩ ↦ ⟨θ, θ - w, hθ, hθw, by abel, ?_⟩⟩
  · have hsub : θ - w = lmd := by rw [hw]; abel
    rw [hsub]; exact hl i
  · have hadd : θ + lmd = (2 : ℝ) • θ - w := by rw [hw, two_smul]; abel
    rw [hadd, inner_sub_right, inner_smul_right] at hsum; linarith
  · have hadd : θ + (θ - w) = (2 : ℝ) • θ - w := by rw [two_smul]; abel
    rw [hadd, inner_sub_right, inner_smul_right]; linarith

/-- Continuous linear map pairing a scalar map and a `d`-vector map into `ℝ^(1 + d)`. -/
noncomputable def pairVecCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (f : E →L[ℝ] ℝ) (g : E →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    E →L[ℝ] EuclideanSpace ℝ (Fin (1 + d)) :=
  (splitOneEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (f.prod g))

@[simp, grind =] lemma pairVecCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (f : E →L[ℝ] ℝ) (g : E →L[ℝ] EuclideanSpace ℝ (Fin d)) (x : E) :
    pairVecCLM f g x = pairVec (f x) (g x) := rfl

/-- Continuous linear map combining two scalar maps and a `d`-vector map into `ℝ^(2 + d)`. -/
noncomputable def tripleVecCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (f₁ f₂ : E →L[ℝ] ℝ) (g : E →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    E →L[ℝ] EuclideanSpace ℝ (Fin (2 + d)) :=
  (splitTwoEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
        (f₁.prod f₂)).prod g))

@[simp, grind =] lemma tripleVecCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (f₁ f₂ : E →L[ℝ] ℝ) (g : E →L[ℝ] EuclideanSpace ℝ (Fin d)) (x : E) :
    tripleVecCLM f₁ f₂ g x = tripleVec (f₁ x) (f₂ x) (g x) := rfl

/-- Equality-eliminated extended formulation of `l1Cone d` into
`ProperCone.nonnegOrthant (Fin (1 + (d + d)))` with `d` auxiliary variables and `0` equalities. -/
noncomputable def l1ConeElimEF (d : ℕ) :
    ExtendedFormulation (l1Cone d) d 0 (1 + (d + d)) where
  C := 0
  D := 0
  H₀ := 0
  Hs := pairVecCLM
    (headCoordCLM d + (innerSL ℝ (onesVec d)).comp (tailVecCLM d))
    (appendCLM 0 (-tailVecCLM d))
  Hu := pairVecCLM
    ((-2 : ℝ) • innerSL ℝ (onesVec d))
    (appendCLM (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))
  KBar := ProperCone.nonnegOrthant (Fin (1 + (d + d)))
  equiv_iff s := by
    have hmem (a : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
        pairVec a (appendVec v₁ v₂) ∈ ProperCone.nonnegOrthant (Fin (1 + (d + d))) ↔
          0 ≤ a ∧ (∀ i : Fin d, 0 ≤ v₁ i) ∧ ∀ i : Fin d, 0 ≤ v₂ i := by
      rw [ProperCone.mem_nonnegOrthant_iff]
      refine ⟨fun h ↦ ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨ha, h₁, h₂⟩ k ↦ ?_⟩
      · have h0 := h ⟨0, by omega⟩
        rwa [pairVec_apply_zero] at h0
      · simpa using h (Fin.natAdd 1 (Fin.castAdd d i))
      · simpa using h (Fin.natAdd 1 (Fin.natAdd d i))
      · refine Fin.addCases (fun i0 ↦ ?_) (fun ij ↦ ?_) k
        · rw [Fin.eq_zero i0]; exact ha
        · rw [pairVec_apply_natAdd]
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij
          · rw [appendVec_apply_castAdd]; exact h₁ i
          · rw [appendVec_apply_natAdd]; exact h₂ j
    have hsum (θ : EuclideanSpace ℝ (Fin d)) :
        (0 : EuclideanSpace ℝ (Fin (1 + (d + d)))) +
          pairVec (headCoord s + inner ℝ (onesVec d) (tailVec s)) (appendVec 0 (-tailVec s)) +
          pairVec ((-2 : ℝ) * inner ℝ (onesVec d) θ) (appendVec θ θ) =
          pairVec (headCoord s + inner ℝ (onesVec d) (tailVec s) - 2 * inner ℝ (onesVec d) θ)
            (appendVec θ (θ - tailVec s)) := by
      rw [zero_add, ← pairVec_add, ← appendVec_add, zero_add]
      congr 1
      · ring
      · congr 1; abel
    conv_lhs => rw [← pairVec_headCoord_tailVec s]
    rw [pairVec_mem_l1Cone_iff_exists_elim]
    refine ⟨fun ⟨θ, hθ, hθw, hineq⟩ ↦ ⟨θ, by simp, ?_⟩, fun ⟨θ, _, hK⟩ ↦ ?_⟩
    · change (0 : EuclideanSpace ℝ (Fin (1 + (d + d)))) +
        pairVec (headCoord s + inner ℝ (onesVec d) (tailVec s)) (appendVec 0 (-tailVec s)) +
        pairVec ((-2 : ℝ) * inner ℝ (onesVec d) θ) (appendVec θ θ) ∈ _
      rw [hsum θ, hmem]
      exact ⟨by linarith, hθ, hθw⟩
    · change (0 : EuclideanSpace ℝ (Fin (1 + (d + d)))) +
        pairVec (headCoord s + inner ℝ (onesVec d) (tailVec s)) (appendVec 0 (-tailVec s)) +
        pairVec ((-2 : ℝ) * inner ℝ (onesVec d) θ) (appendVec θ θ) ∈ _ at hK
      rw [hsum θ, hmem] at hK
      exact ⟨θ, hK.2.1, hK.2.2, by linarith [hK.1]⟩

/-- Summary statistics comparing a natural conic constraint (`q`, `ν`) against its standard-cone
extended formulation (`qBar`, `νBar`, `nAux`, `pAux`). -/
structure ConeFormStats where
  /-- Dimension $q$ of the natural cone. -/
  q : ℕ
  /-- Barrier parameter $\nu$ of the natural cone. -/
  ν : ℕ
  /-- Dimension $\bar{q}$ of the extended-formulation Cartesian product cone. -/
  qBar : ℕ
  /-- Barrier parameter $\bar{\nu}$ of the extended-formulation Cartesian product cone. -/
  νBar : ℕ
  /-- Auxiliary variable dimension $\bar{n}$ of the extended formulation. -/
  nAux : ℕ
  /-- Auxiliary linear equality dimension $\bar{p}$ of the extended formulation. -/
  pAux : ℕ
  deriving DecidableEq, Repr

/-- Formulation statistics for $\mathcal{K}_{\ell_\infty}$ in $\mathbb{R}^{1 + d}$. -/
def linfConeStats (d : ℕ) : ConeFormStats :=
  { q := 1 + d, ν := 1 + d, qBar := 2 * d, νBar := 2 * d, nAux := 0, pAux := 0 }

/-- Formulation statistics for $\mathcal{K}_{\ell_\infty}^\ast$ in $\mathbb{R}^{1 + d}$. -/
def l1ConeStats (d : ℕ) : ConeFormStats :=
  { q := 1 + d, ν := 1 + d, qBar := 1 + 2 * d, νBar := 1 + 2 * d, nAux := 2 * d, pAux := d }

/-- Formulation statistics for $\mathcal{K}_{\ell_{\mathrm{spec}}(r, s)}$ ($r \le s$). -/
def spectralNormConeStats (r s : ℕ) : ConeFormStats :=
  { q := 1 + r * s, ν := 1 + r, qBar := sdim (r + s), νBar := r + s, nAux := 0, pAux := 0 }

/-- Formulation statistics for $\mathcal{K}_{\ell_{\mathrm{spec}}(r, s)}^\ast$ ($r \le s$). -/
def nuclearNormConeStats (r s : ℕ) : ConeFormStats :=
  { q := 1 + r * s, ν := 1 + r, qBar := 1 + sdim (r + s), νBar := 1 + r + s,
    nAux := sdim r + sdim s, pAux := 0 }

/-- Formulation statistics for $\mathcal{K}_{\mathrm{geom}}$ in $\mathbb{R}^{1 + d}$ (EF-exp). -/
def geomMeanConeStats (d : ℕ) : ConeFormStats :=
  { q := 1 + d, ν := 1 + d, qBar := 2 + 3 * d, νBar := 2 + 3 * d, nAux := 1 + d, pAux := 0 }

/-- Formulation statistics for $\mathcal{K}_{\mathrm{rtdet}}$ via `rootDetConeFullEF`. -/
def rootDetConeStats (d : ℕ) : ConeFormStats :=
  { q := 1 + sdim d, ν := 1 + d, qBar := (2 + 3 * d) + sdim (d + d), νBar := 2 + 5 * d,
    nAux := sdim d + (1 + d), pAux := 0 }

/-- Formulation statistics for $\mathcal{K}_{\log}$ in $\mathbb{R}^{2 + d}$. -/
def logConeStats (d : ℕ) : ConeFormStats :=
  { q := 2 + d, ν := 2 + d, qBar := 1 + 3 * d, νBar := 1 + 3 * d, nAux := d, pAux := 0 }

lemma logConeStats_def (d : ℕ) : logConeStats d =
    { q := 2 + d, ν := 2 + d, qBar := 1 + 3 * d, νBar := 1 + 3 * d, nAux := d, pAux := 0 } := rfl

/-- Formulation statistics for $\mathcal{K}_{\mathrm{logdet}}$ via `logDetConeFullEF`. -/
def logDetConeStats (d : ℕ) : ConeFormStats :=
  { q := 2 + sdim d, ν := 2 + d, qBar := (1 + 3 * d) + sdim (d + d), νBar := 1 + 5 * d,
    nAux := sdim d + d, pAux := 0 }

lemma logDetConeStats_def (d : ℕ) : logDetConeStats d =
    { q := 2 + sdim d, ν := 2 + d, qBar := (1 + 3 * d) + sdim (d + d), νBar := 1 + 5 * d,
      nAux := sdim d + d, pAux := 0 } := rfl

/-- Formulation statistics for primal weighted SOS cone $\mathcal{K}_{\mathrm{wsos}(P)}$. -/
def wsosConeStats (d r : ℕ) (t : Fin r → ℕ) : ConeFormStats :=
  { q := d, ν := ∑ l : Fin r, t l, qBar := ∑ l : Fin r, sdim (t l),
    νBar := ∑ l : Fin r, t l, nAux := ∑ l : Fin r, sdim (t l), pAux := d }

lemma wsosConeStats_def (d r : ℕ) (t : Fin r → ℕ) : wsosConeStats d r t =
    { q := d, ν := ∑ l : Fin r, t l, qBar := ∑ l : Fin r, sdim (t l),
      νBar := ∑ l : Fin r, t l, nAux := ∑ l : Fin r, sdim (t l), pAux := d } := rfl

/-- Formulation statistics for dual weighted SOS cone $\mathcal{K}_{\mathrm{wsos}(P)}^\ast$. -/
def wsosDualConeStats (d r : ℕ) (s : Fin r → ℕ) : ConeFormStats :=
  { q := d, ν := ∑ l : Fin r, s l, qBar := ∑ l : Fin r, sdim (s l),
    νBar := ∑ l : Fin r, s l, nAux := 0, pAux := 0 }

lemma wsosDualConeStats_def (d r : ℕ) (s : Fin r → ℕ) : wsosDualConeStats d r s =
    { q := d, ν := ∑ l : Fin r, s l, qBar := ∑ l : Fin r, sdim (s l),
      νBar := ∑ l : Fin r, s l, nAux := 0, pAux := 0 } := rfl

/-- Formulation statistics for matrix weighted SOS cone $\mathcal{K}_{\mathrm{matwsos}(P)}$. -/
def matWsosConeStats (t d r : ℕ) (s : Fin r → ℕ) : ConeFormStats :=
  { q := sdim t * d, ν := t * ∑ l : Fin r, s l, qBar := ∑ l : Fin r, sdim (t * s l),
    νBar := t * ∑ l : Fin r, s l, nAux := ∑ l : Fin r, sdim (t * s l), pAux := sdim t * d }

lemma matWsosConeStats_def (t d r : ℕ) (s : Fin r → ℕ) : matWsosConeStats t d r s =
    { q := sdim t * d, ν := t * ∑ l : Fin r, s l, qBar := ∑ l : Fin r, sdim (t * s l),
      νBar := t * ∑ l : Fin r, s l, nAux := ∑ l : Fin r, sdim (t * s l), pAux := sdim t * d } := rfl

/-- Block-sum identity $\mathrm{sd}(m + k) = \mathrm{sd}(m) + \mathrm{sd}(k) + m k$. -/
theorem sdim_add (m k : ℕ) : sdim (m + k) = sdim m + sdim k + m * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, sdim_succ, ih, sdim_succ]; ring

theorem le_sdim (d : ℕ) : d ≤ sdim d := by
  rcases d with _ | d
  · simp
  · rw [sdim_succ]; omega

theorem lt_sdim {d : ℕ} (hd : 2 ≤ d) : d < sdim d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  rw [sdim_succ, sdim_succ]; omega

/-- Strict conic-dimension advantage $1 + r s < \mathrm{sd}(r + s)$ for spectral norm cones
whenever $2 \le r + s$. -/
theorem one_add_mul_lt_sdim_add {r s : ℕ} (hrs : 2 ≤ r + s) :
    1 + r * s < sdim (r + s) := by
  rw [sdim_add]
  rcases le_or_gt 2 r with hr2 | hr1
  · have h3 : 3 ≤ sdim r := sdim_two ▸ sdim_mono hr2; omega
  · rcases le_or_gt 2 s with hs2 | hs1
    · have h3 : 3 ≤ sdim s := sdim_two ▸ sdim_mono hs2; omega
    · have hr_eq : r = 1 := by omega
      have hs_eq : s = 1 := by omega
      subst hr_eq hs_eq; simp

theorem spectralNormConeStats_advantage {r s : ℕ} (hs : 2 ≤ s) :
    (spectralNormConeStats r s).q < (spectralNormConeStats r s).qBar ∧
      (spectralNormConeStats r s).ν < (spectralNormConeStats r s).νBar :=
  ⟨one_add_mul_lt_sdim_add (by omega), by dsimp [spectralNormConeStats]; omega⟩

theorem nuclearNormConeStats_advantage {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (nuclearNormConeStats r s).q < (nuclearNormConeStats r s).qBar ∧
      (nuclearNormConeStats r s).ν < (nuclearNormConeStats r s).νBar := by
  dsimp [nuclearNormConeStats]; rw [sdim_add]
  exact ⟨by have := sdim_pos hr; have := sdim_pos hs; omega, by omega⟩

theorem rootDet_and_logDet_stats_advantage {d : ℕ} (hd : 1 ≤ d) :
    (rootDetConeStats d).q < (rootDetConeStats d).qBar ∧
      (rootDetConeStats d).ν < (rootDetConeStats d).νBar ∧
      (logDetConeStats d).q < (logDetConeStats d).qBar ∧
      (logDetConeStats d).ν < (logDetConeStats d).νBar := by
  dsimp [rootDetConeStats, logDetConeStats]
  rw [sdim_add]
  have h1 : 1 ≤ sdim d := sdim_pos hd
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem wsosDualConeStats_advantage {d r : ℕ} {s : Fin r → ℕ} (hs : ∃ l : Fin r, 2 ≤ s l) :
    (wsosDualConeStats d r s).ν < (wsosDualConeStats d r s).qBar := by
  obtain ⟨l₀, hl₀⟩ := hs
  exact Finset.sum_lt_sum (fun l _ ↦ le_sdim (s l)) ⟨l₀, Finset.mem_univ l₀, lt_sdim hl₀⟩

/-! ### 2. Reusable matrix operators and compactness existence criterion -/

/-- Continuous linear map $x \mapsto M x$ from $\mathbb{R}^n$ to $\mathbb{R}^m$. -/
noncomputable def matMulVecCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)
      map_add' := fun x y ↦ by
        ext i; change (M *ᵥ (x.ofLp + y.ofLp)) i = (M *ᵥ x.ofLp) i + (M *ᵥ y.ofLp) i
        rw [Matrix.mulVec_add]; rfl
      map_smul' := fun c x ↦ by
        ext i; change (M *ᵥ (c • x.ofLp)) i = c * (M *ᵥ x.ofLp) i
        rw [Matrix.mulVec_smul]; rfl }

@[simp, grind =] lemma matMulVecCLM_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVecCLM M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl

namespace ConicProgram

theorem isClosed_primalFeasible {n p q : ℕ} (P : ConicProgram n p q) :
    IsClosed P.primalFeasible :=
  (isClosed_eq (continuous_const.sub P.A.continuous) continuous_const).inter
    (P.K.isClosed.preimage (continuous_const.sub P.G.continuous))

/-- Weierstrass primal optimal existence for any feasible conic program with norm-bounded feasible
set. -/
theorem exists_isPrimalOptimal_of_bdd_norm {n p q : ℕ} (P : ConicProgram n p q)
    (hne : P.primalFeasible.Nonempty)
    (hbdd : ∃ R : ℝ, ∀ x ∈ P.primalFeasible, ‖x‖ ≤ R) :
    ∃ x : EuclideanSpace ℝ (Fin n), P.IsPrimalOptimal x := by
  obtain ⟨R, hR⟩ := hbdd
  have hcomp : IsCompact P.primalFeasible :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset
      P.isClosed_primalFeasible fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hR x hx
  have hcont : ContinuousOn P.primalObj P.primalFeasible :=
    (innerSL ℝ P.c).continuous.continuousOn
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨x, hx, fun x' hx' ↦ hmin hx'⟩

end ConicProgram

/-! ### 3. Risk-constrained portfolio rebalancing -/

/-- Natural conic formulation of risk-constrained portfolio rebalancing over
$\rho \in \mathbb{R}^k$, minimizing $-g^\top \rho$ subject to $e^\top \rho = 0$, $F \rho = 0$,
$(1, \rho) \in \mathcal{K}_{\ell_\infty}$, and
$(\gamma, \Sigma^{1/2} \rho) \in \mathcal{K}_{\ell_\infty}^\ast$. -/
noncomputable def portfolioNF {k l : ℕ} (g : EuclideanSpace ℝ (Fin k))
    (F : Matrix (Fin l) (Fin k) ℝ) (covHalf : Matrix (Fin k) (Fin k) ℝ) (γ : ℝ) :
    ConicProgram k (1 + l) ((1 + k) + (1 + k)) where
  c := -g
  A := pairVecCLM (innerSL ℝ (onesVec k)) (matMulVecCLM F)
  b := 0
  G := appendCLM
    (pairVecCLM 0 (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))))
    (pairVecCLM 0 (-matMulVecCLM covHalf))
  h := appendVec (pairVec 1 0) (pairVec γ 0)
  K := prodProperCone (linfCone k) (l1Cone k)

theorem primalObj_portfolioNF {k l : ℕ} (g : EuclideanSpace ℝ (Fin k))
    (F : Matrix (Fin l) (Fin k) ℝ) (covHalf : Matrix (Fin k) (Fin k) ℝ) (γ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin k)) :
    (portfolioNF g F covHalf γ).primalObj ρ = -inner ℝ g ρ :=
  inner_neg_left g ρ

theorem mem_primalFeasible_portfolioNF_iff {k l : ℕ} (g : EuclideanSpace ℝ (Fin k))
    (F : Matrix (Fin l) (Fin k) ℝ) (covHalf : Matrix (Fin k) (Fin k) ℝ) (γ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin k)) :
    ρ ∈ (portfolioNF g F covHalf γ).primalFeasible ↔
      inner ℝ (onesVec k) ρ = 0 ∧
        F *ᵥ ρ.ofLp = 0 ∧
        (∀ i : Fin k, |ρ i| ≤ 1) ∧
        0 ≤ γ ∧
        l1NormVec (WithLp.toLp 2 (covHalf *ᵥ ρ.ofLp)) ≤ γ := by
  rw [ConicProgram.mem_primalFeasible_iff]
  change 0 - pairVec (inner ℝ (onesVec k) ρ) (WithLp.toLp 2 (F *ᵥ ρ.ofLp)) = 0 ∧
      appendVec (pairVec 1 0) (pairVec γ 0) -
        appendVec (pairVec 0 (-ρ)) (pairVec 0 (-WithLp.toLp 2 (covHalf *ᵥ ρ.ofLp))) ∈
        prodProperCone (linfCone k) (l1Cone k) ↔ _
  have heq : 0 - pairVec (inner ℝ (onesVec k) ρ) (WithLp.toLp 2 (F *ᵥ ρ.ofLp)) = 0 ↔
      inner ℝ (onesVec k) ρ = 0 ∧ F *ᵥ ρ.ofLp = 0 := by
    rw [zero_sub, neg_eq_zero, ← pairVec_zero l, pairVec_inj]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by ext i; exact congrFun h i⟩
  have hcone : appendVec (pairVec 1 0) (pairVec γ 0) -
        appendVec (pairVec 0 (-ρ)) (pairVec 0 (-WithLp.toLp 2 (covHalf *ᵥ ρ.ofLp))) =
      appendVec (pairVec 1 ρ) (pairVec γ (WithLp.toLp 2 (covHalf *ᵥ ρ.ofLp))) := by
    rw [← appendVec_sub, ← pairVec_sub, ← pairVec_sub, sub_zero, sub_zero, sub_neg_eq_add,
      zero_add, sub_neg_eq_add, zero_add]
  rw [heq, hcone, mem_prodProperCone_iff, pairVec_mem_linfCone_iff, pairVec_mem_l1Cone_iff,
    linfNormVec_le_iff zero_le_one]
  simp [and_assoc]

/-- Existence of a primal optimal portfolio whenever the risk budget satisfies $0 \le \gamma$. -/
theorem exists_isPrimalOptimal_portfolioNF {k l : ℕ} (g : EuclideanSpace ℝ (Fin k))
    (F : Matrix (Fin l) (Fin k) ℝ) (covHalf : Matrix (Fin k) (Fin k) ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ ρ : EuclideanSpace ℝ (Fin k), (portfolioNF g F covHalf γ).IsPrimalOptimal ρ := by
  refine (portfolioNF g F covHalf γ).exists_isPrimalOptimal_of_bdd_norm ⟨0, ?_⟩
    ⟨k, fun ρ hρ ↦ ?_⟩
  · rw [mem_primalFeasible_portfolioNF_iff]
    refine ⟨inner_zero_right _, Matrix.mulVec_zero F, fun _ ↦ by simp, hγ, ?_⟩
    have h0 : WithLp.toLp 2 (covHalf *ᵥ (0 : EuclideanSpace ℝ (Fin k)).ofLp) = 0 := by
      ext i; change (covHalf *ᵥ 0) i = 0; rw [Matrix.mulVec_zero]; rfl
    rw [h0, l1NormVec_zero]; exact hγ
  · obtain ⟨_, _, hbox, _, _⟩ := (mem_primalFeasible_portfolioNF_iff g F covHalf γ ρ).mp hρ
    have hsq : ‖ρ‖ ^ 2 ≤ (k : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin k, ‖ρ i‖ ^ 2 ≤ ∑ _i : Fin k, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; nlinarith [hbox i, abs_nonneg (ρ i)]
      rw [show (∑ _i : Fin k, (1 : ℝ)) = (k : ℝ) by simp] at hsum
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
        nlinarith
    exact le_of_sq_le_sq hsq (Nat.cast_nonneg k)

/-- Standard-LP extended formulation of `portfolioNF` using `linfConeEF` and `l1ConeEF`. -/
noncomputable def portfolioEF {k l : ℕ} (hk : 0 < k) (g : EuclideanSpace ℝ (Fin k))
    (F : Matrix (Fin l) (Fin k) ℝ) (covHalf : Matrix (Fin k) (Fin k) ℝ) (γ : ℝ) :
    ConicProgram (k + (0 + (k + k))) ((1 + l) + (0 + k)) ((k + k) + (k + k + 1)) :=
  (portfolioNF g F covHalf γ).toExtended ((linfConeEF k hk).prod (l1ConeEF k))

@[simp] theorem primalOptVal_portfolioEF {k l : ℕ} (hk : 0 < k) (g : EuclideanSpace ℝ (Fin k))
    (F : Matrix (Fin l) (Fin k) ℝ) (covHalf : Matrix (Fin k) (Fin k) ℝ) (γ : ℝ) :
    (portfolioEF hk g F covHalf γ).primalOptVal = (portfolioNF g F covHalf γ).primalOptVal :=
  ConicProgram.primalOptVal_toExtended _ _

/-- Equality-eliminated LP extended formulation of `portfolioNF` using `linfConeEF` and
`l1ConeElimEF`, with dimensions $(\bar{n}, \bar{p}, \bar{q}) = (2k, l + 1, 4k + 1)$. -/
noncomputable def portfolioElimEF {k l : ℕ} (hk : 0 < k) (g : EuclideanSpace ℝ (Fin k))
    (F : Matrix (Fin l) (Fin k) ℝ) (covHalf : Matrix (Fin k) (Fin k) ℝ) (γ : ℝ) :
    ConicProgram (k + k) (1 + l) ((k + k) + (1 + (k + k))) :=
  (portfolioNF g F covHalf γ).toExtended
    (((linfConeEF k hk).prod (l1ConeElimEF k)).castDims (Nat.zero_add k) rfl rfl)

@[simp] theorem primalOptVal_portfolioElimEF {k l : ℕ} (hk : 0 < k) (g : EuclideanSpace ℝ (Fin k))
    (F : Matrix (Fin l) (Fin k) ℝ) (covHalf : Matrix (Fin k) (Fin k) ℝ) (γ : ℝ) :
    (portfolioElimEF hk g F covHalf γ).primalOptVal = (portfolioNF g F covHalf γ).primalOptVal :=
  ConicProgram.primalOptVal_toExtended _ _

theorem portfolioElimEF_dims (k l : ℕ) :
    (1 + k) + (1 + k) = 2 * k + 2 ∧
      k + k = 2 * k ∧
      1 + l = l + 1 ∧
      (k + k) + (1 + (k + k)) = 4 * k + 1 := by omega

/-! ### 4. Rectangular matrix completion -/

/-- Extracts the vector of observed entries $(X_{i, j})_{(i, j) \in \mathcal{S}}$ along `eKnown`.
-/
def knownEntries {k l pKnown : ℕ} {S : Finset (Fin k × Fin l)}
    (eKnown : Fin pKnown ≃ {p : Fin k × Fin l // p ∈ S}) (X : Matrix (Fin k) (Fin l) ℝ) :
    EuclideanSpace ℝ (Fin pKnown) :=
  WithLp.toLp 2 fun r : Fin pKnown ↦ X (eKnown r).1.1 (eKnown r).1.2

@[simp, grind =] lemma knownEntries_apply {k l pKnown : ℕ} {S : Finset (Fin k × Fin l)}
    (eKnown : Fin pKnown ≃ {p : Fin k × Fin l // p ∈ S}) (X : Matrix (Fin k) (Fin l) ℝ)
    (r : Fin pKnown) :
    knownEntries eKnown X r = X (eKnown r).1.1 (eKnown r).1.2 := rfl

/-- Continuous linear map extracting the observed entries of `X : Matrix (Fin k) (Fin l) ℝ`. -/
noncomputable def knownEntriesCLM {k l pKnown : ℕ} {S : Finset (Fin k × Fin l)}
    (eKnown : Fin pKnown ≃ {p : Fin k × Fin l // p ∈ S}) :
    Matrix (Fin k) (Fin l) ℝ →L[ℝ] EuclideanSpace ℝ (Fin pKnown) :=
  LinearMap.toContinuousLinearMap
    { toFun := knownEntries eKnown
      map_add' := fun _ _ ↦ by ext r; rfl
      map_smul' := fun _ _ ↦ by ext r; rfl }

/-- Extracts the vector of missing entries $(X_{i, j})_{(i, j) \notin \mathcal{S}}$ along `eMiss`.
-/
def missingEntries {k l dMiss : ℕ} {S : Finset (Fin k × Fin l)}
    (eMiss : Fin dMiss ≃ {p : Fin k × Fin l // p ∉ S}) (X : Matrix (Fin k) (Fin l) ℝ) :
    EuclideanSpace ℝ (Fin dMiss) :=
  WithLp.toLp 2 fun r : Fin dMiss ↦ X (eMiss r).1.1 (eMiss r).1.2

@[simp, grind =] lemma missingEntries_apply {k l dMiss : ℕ} {S : Finset (Fin k × Fin l)}
    (eMiss : Fin dMiss ≃ {p : Fin k × Fin l // p ∉ S}) (X : Matrix (Fin k) (Fin l) ℝ)
    (r : Fin dMiss) :
    missingEntries eMiss X r = X (eMiss r).1.1 (eMiss r).1.2 := rfl

/-- Continuous linear map extracting the missing entries of `X : Matrix (Fin k) (Fin l) ℝ`. -/
noncomputable def missingEntriesCLM {k l dMiss : ℕ} {S : Finset (Fin k × Fin l)}
    (eMiss : Fin dMiss ≃ {p : Fin k × Fin l // p ∉ S}) :
    Matrix (Fin k) (Fin l) ℝ →L[ℝ] EuclideanSpace ℝ (Fin dMiss) :=
  LinearMap.toContinuousLinearMap
    { toFun := missingEntries eMiss
      map_add' := fun _ _ ↦ by ext r; rfl
      map_smul' := fun _ _ ↦ by ext r; rfl }

/-- Natural conic formulation of rectangular matrix completion on $(\rho, \mathrm{vec}(X)) \in
\mathbb{R}^{1 + k l}$, minimizing $\rho$ subject to $X_{i, j} = F_{i, j}$ for $(i, j) \in S$,
$(\rho, \mathrm{vec}(X)) \in \mathcal{K}_{\ell_{\mathrm{spec}}(k, l)}$, and
$(1, (X_{i, j})_{(i, j) \notin S}) \in \mathcal{K}_{\mathrm{geom}}$. -/
noncomputable def matrixCompletionNF {k l pKnown dMiss : ℕ}
    (F : Matrix (Fin k) (Fin l) ℝ) (S : Finset (Fin k × Fin l))
    (eKnown : Fin pKnown ≃ {p : Fin k × Fin l // p ∈ S})
    (eMiss : Fin dMiss ≃ {p : Fin k × Fin l // p ∉ S}) (hdMiss : 0 < dMiss) :
    ConicProgram (1 + k * l) pKnown ((1 + k * l) + (1 + dMiss)) where
  c := pairVec 1 0
  A := (knownEntriesCLM eKnown).comp ((matRectCLM k l).comp (tailVecCLM (k * l)))
  b := knownEntries eKnown F
  G := appendCLM
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (1 + k * l))))
    (pairVecCLM 0
      (-(missingEntriesCLM eMiss).comp ((matRectCLM k l).comp (tailVecCLM (k * l)))))
  h := appendVec 0 (pairVec 1 0)
  K := prodProperCone (spectralNormCone k l) (geomMeanCone dMiss hdMiss)

theorem primalObj_matrixCompletionNF {k l pKnown dMiss : ℕ}
    (F : Matrix (Fin k) (Fin l) ℝ) (S : Finset (Fin k × Fin l))
    (eKnown : Fin pKnown ≃ {p : Fin k × Fin l // p ∈ S})
    (eMiss : Fin dMiss ≃ {p : Fin k × Fin l // p ∉ S}) (hdMiss : 0 < dMiss)
    (ρ : ℝ) (X : Matrix (Fin k) (Fin l) ℝ) :
    (matrixCompletionNF F S eKnown eMiss hdMiss).primalObj (pairVec ρ (vecRect X)) = ρ := by
  change inner ℝ (pairVec 1 0) (pairVec ρ (vecRect X)) = ρ
  rw [inner_pairVec, one_mul, inner_zero_left, add_zero]

theorem pairVec_mem_primalFeasible_matrixCompletionNF_iff {k l pKnown dMiss : ℕ}
    (F : Matrix (Fin k) (Fin l) ℝ) (S : Finset (Fin k × Fin l))
    (eKnown : Fin pKnown ≃ {p : Fin k × Fin l // p ∈ S})
    (eMiss : Fin dMiss ≃ {p : Fin k × Fin l // p ∉ S}) (hdMiss : 0 < dMiss)
    (ρ : ℝ) (X : Matrix (Fin k) (Fin l) ℝ) :
    pairVec ρ (vecRect X) ∈ (matrixCompletionNF F S eKnown eMiss hdMiss).primalFeasible ↔
      (∀ p ∈ S, X p.1 p.2 = F p.1 p.2) ∧
        spectralNormMat X ≤ ρ ∧
        (∀ p : Fin k × Fin l, p ∉ S → 0 ≤ X p.1 p.2) ∧
        1 ≤ (∏ p ∈ Finset.univ \ S, X p.1 p.2) ^ (1 / (dMiss : ℝ)) := by
  rw [ConicProgram.mem_primalFeasible_iff]
  change knownEntries eKnown F - knownEntries eKnown (matRect (tailVec (pairVec ρ (vecRect X)))) =
        0 ∧
      appendVec 0 (pairVec 1 0) -
        appendVec (-pairVec ρ (vecRect X))
          (pairVec 0 (-missingEntries eMiss (matRect (tailVec (pairVec ρ (vecRect X)))))) ∈
        prodProperCone (spectralNormCone k l) (geomMeanCone dMiss hdMiss) ↔ _
  rw [tailVec_pairVec, matRect_vecRect]
  have heq : knownEntries eKnown F - knownEntries eKnown X = 0 ↔
      ∀ p ∈ S, X p.1 p.2 = F p.1 p.2 := by
    rw [sub_eq_zero]
    refine ⟨fun h p hp ↦ ?_, fun h ↦ by ext r; exact (h (eKnown r).1 (eKnown r).2).symm⟩
    obtain ⟨r, hr⟩ := eKnown.surjective ⟨p, hp⟩
    have hr' := congrArg (fun v : EuclideanSpace ℝ (Fin pKnown) ↦ v r) h
    simp only [knownEntries_apply, hr] at hr'
    exact hr'.symm
  have hcone : appendVec (0 : EuclideanSpace ℝ (Fin (1 + k * l))) (pairVec 1 0) -
        appendVec (-pairVec ρ (vecRect X)) (pairVec 0 (-missingEntries eMiss X)) =
      appendVec (pairVec ρ (vecRect X)) (pairVec 1 (missingEntries eMiss X)) := by
    rw [← appendVec_sub, sub_neg_eq_add, zero_add, ← pairVec_sub, sub_zero, sub_neg_eq_add,
      zero_add]
  have hnn : (∀ r : Fin dMiss, 0 ≤ missingEntries eMiss X r) ↔
      ∀ p : Fin k × Fin l, p ∉ S → 0 ≤ X p.1 p.2 := by
    refine ⟨fun h p hp ↦ ?_, fun h r ↦ h (eMiss r).1 (eMiss r).2⟩
    obtain ⟨r, hr⟩ := eMiss.surjective ⟨p, hp⟩
    simpa [hr] using h r
  have hprod : (∏ r : Fin dMiss, missingEntries eMiss X r) =
      ∏ p ∈ Finset.univ \ S, X p.1 p.2 := by
    change (∏ r : Fin dMiss, X (eMiss r).1.1 (eMiss r).1.2) = _
    rw [Equiv.prod_comp eMiss (fun q : {p : Fin k × Fin l // p ∉ S} ↦ X q.1.1 q.1.2)]
    exact (Finset.prod_subtype (Finset.univ \ S)
      (fun p ↦ by simp [Finset.mem_sdiff]) (fun p ↦ X p.1 p.2)).symm
  rw [heq, hcone, mem_prodProperCone_iff, pairVec_vecRect_mem_spectralNormCone_iff,
    pairVec_mem_geomMeanCone_iff, hnn, hprod]

theorem mem_primalFeasible_matrixCompletionNF_iff {k l pKnown dMiss : ℕ}
    (F : Matrix (Fin k) (Fin l) ℝ) (S : Finset (Fin k × Fin l))
    (eKnown : Fin pKnown ≃ {p : Fin k × Fin l // p ∈ S})
    (eMiss : Fin dMiss ≃ {p : Fin k × Fin l // p ∉ S}) (hdMiss : 0 < dMiss)
    (z : EuclideanSpace ℝ (Fin (1 + k * l))) :
    z ∈ (matrixCompletionNF F S eKnown eMiss hdMiss).primalFeasible ↔
      (∀ p ∈ S, matRect (tailVec z) p.1 p.2 = F p.1 p.2) ∧
        spectralNormMat (matRect (tailVec z)) ≤ headCoord z ∧
        (∀ p : Fin k × Fin l, p ∉ S → 0 ≤ matRect (tailVec z) p.1 p.2) ∧
        1 ≤ (∏ p ∈ Finset.univ \ S, matRect (tailVec z) p.1 p.2) ^ (1 / (dMiss : ℝ)) := by
  conv_lhs => rw [← pairVec_headCoord_tailVec z, ← vecRect_matRect (tailVec z)]
  exact pairVec_mem_primalFeasible_matrixCompletionNF_iff F S eKnown eMiss hdMiss _ _

/-- Exponential-cone + PSD extended formulation (EF-exp) of `matrixCompletionNF` via
`spectralNormConeEF` and `geomMeanConeEF`. -/
noncomputable def matrixCompletionEFExp {k l pKnown dMiss : ℕ}
    (F : Matrix (Fin k) (Fin l) ℝ) (S : Finset (Fin k × Fin l))
    (eKnown : Fin pKnown ≃ {p : Fin k × Fin l // p ∈ S})
    (eMiss : Fin dMiss ≃ {p : Fin k × Fin l // p ∉ S}) (hdMiss : 0 < dMiss) :
    ConicProgram ((1 + k * l) + (1 + dMiss)) pKnown (sdim (k + l) + (2 + 3 * dMiss)) :=
  have hkl : 0 < k ∨ 0 < l := Or.inl (Fin.pos (eMiss ⟨0, hdMiss⟩).1.1)
  (matrixCompletionNF F S eKnown eMiss hdMiss).toExtended
    (((spectralNormConeEF k l hkl).prod (geomMeanConeEF dMiss hdMiss)).castDims
      (Nat.zero_add (1 + dMiss)) rfl rfl)

@[simp] theorem primalOptVal_matrixCompletionEFExp {k l pKnown dMiss : ℕ}
    (F : Matrix (Fin k) (Fin l) ℝ) (S : Finset (Fin k × Fin l))
    (eKnown : Fin pKnown ≃ {p : Fin k × Fin l // p ∈ S})
    (eMiss : Fin dMiss ≃ {p : Fin k × Fin l // p ∉ S}) (hdMiss : 0 < dMiss) :
    (matrixCompletionEFExp F S eKnown eMiss hdMiss).primalOptVal =
      (matrixCompletionNF F S eKnown eMiss hdMiss).primalOptVal :=
  ConicProgram.primalOptVal_toExtended _ _

/-- Exact dimension and barrier-parameter verification for the `k = 5, l = 50, pKnown = 200,
dMiss = 50` matrix completion benchmark. -/
theorem matrixCompletion_benchmark_k5_l50 :
    let k := 5
    let l := 50
    let pKnown := 200
    let dMiss := 50
    (spectralNormConeStats k l).ν + (geomMeanConeStats dMiss).ν = 57 ∧
      1 + k * l = 251 ∧
      pKnown = 200 ∧
      (1 + k * l) + (1 + dMiss) = 302 ∧
      (spectralNormConeStats k l).νBar + (geomMeanConeStats dMiss).νBar = 207 ∧
      (1 + k * l) + (1 + dMiss) = 302 ∧
      sdim (k + l) + (2 + 3 * dMiss) = 1692 := by decide

/-! ### 5. Multi-response linear regression with nuclear-norm loss -/

/-- Continuous linear right-multiplication map $F \mapsto F X$ on matrices. -/
noncomputable def mulRightMatCLM {m l k : ℕ} (X : Matrix (Fin l) (Fin k) ℝ) :
    Matrix (Fin m) (Fin l) ℝ →L[ℝ] Matrix (Fin m) (Fin k) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F ↦ F * X
      map_add' := fun A B ↦ Matrix.add_mul A B X
      map_smul' := fun c A ↦ Matrix.smul_mul c A X }

/-- Natural conic formulation of multi-response linear regression over $(\rho, \mu,
\mathrm{vec}(F)) \in \mathbb{R}^{2 + m l}$, minimizing $\rho + \gamma \mu$ subject to
$(\rho, \mathrm{vec}(Y - F X)) \in \mathcal{K}_{\ell_{\mathrm{spec}}(m, k)}^\ast$ and
$(\mu, \mathrm{vec}(F)) \in \mathcal{K}_{\ell_2}$. -/
noncomputable def matrixRegressionNF {m l k : ℕ}
    (X : Matrix (Fin l) (Fin k) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) (γ : ℝ) :
    ConicProgram (2 + m * l) 0 ((1 + m * k) + (1 + m * l)) where
  c := tripleVec 1 γ 0
  A := 0
  b := 0
  G := appendCLM
    (pairVecCLM (-fstCoordCLM (m * l))
      ((vecRectCLM m k).comp ((mulRightMatCLM X).comp
        ((matRectCLM m l).comp (restVecCLM (m * l))))))
    (pairVecCLM (-sndCoordCLM (m * l)) (-restVecCLM (m * l)))
  h := appendVec (pairVec 0 (vecRect Y)) 0
  K := prodProperCone (nuclearNormCone m k) (socCone (m * l))

theorem primalObj_matrixRegressionNF {m l k : ℕ}
    (X : Matrix (Fin l) (Fin k) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) (γ ρ μ : ℝ)
    (F : Matrix (Fin m) (Fin l) ℝ) :
    (matrixRegressionNF X Y γ).primalObj (tripleVec ρ μ (vecRect F)) = ρ + γ * μ := by
  change inner ℝ (tripleVec 1 γ 0) (tripleVec ρ μ (vecRect F)) = ρ + γ * μ
  rw [inner_tripleVec, one_mul, inner_zero_left, add_zero]

theorem mem_primalFeasible_matrixRegressionNF_iff {m l k : ℕ}
    (X : Matrix (Fin l) (Fin k) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) (γ : ℝ)
    (z : EuclideanSpace ℝ (Fin (2 + m * l))) :
    z ∈ (matrixRegressionNF X Y γ).primalFeasible ↔
      nuclearNormMat (Y - matRect (restVec z) * X) ≤ fstCoord z ∧
        ‖restVec z‖ ≤ sndCoord z := by
  rw [ConicProgram.mem_primalFeasible_iff]
  change (0 : EuclideanSpace ℝ (Fin 0)) - 0 = 0 ∧
      appendVec (pairVec 0 (vecRect Y)) 0 -
        appendVec (pairVec (-fstCoord z) (vecRect (matRect (restVec z) * X)))
          (pairVec (-sndCoord z) (-restVec z)) ∈
        prodProperCone (nuclearNormCone m k) (socCone (m * l)) ↔ _
  have hvec : vecRect Y - vecRect (matRect (restVec z) * X) =
      vecRect (Y - matRect (restVec z) * X) := by
    rw [← vecRectCLM_apply, ← vecRectCLM_apply, ← map_sub, vecRectCLM_apply]
  have hcone : appendVec (pairVec 0 (vecRect Y)) (0 : EuclideanSpace ℝ (Fin (1 + m * l))) -
        appendVec (pairVec (-fstCoord z) (vecRect (matRect (restVec z) * X)))
          (pairVec (-sndCoord z) (-restVec z)) =
      appendVec (pairVec (fstCoord z) (vecRect (Y - matRect (restVec z) * X)))
        (pairVec (sndCoord z) (restVec z)) := by
    rw [← appendVec_sub, ← pairVec_sub, sub_neg_eq_add, zero_add, hvec, ← pairVec_zero (m * l),
      ← pairVec_sub, sub_neg_eq_add, zero_add, sub_neg_eq_add, zero_add]
  rw [sub_self, hcone, mem_prodProperCone_iff, pairVec_vecRect_mem_nuclearNormCone_iff,
    pairVec_mem_socCone_iff]
  simp

theorem tripleVec_mem_primalFeasible_matrixRegressionNF_iff {m l k : ℕ}
    (X : Matrix (Fin l) (Fin k) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) (γ ρ μ : ℝ)
    (F : Matrix (Fin m) (Fin l) ℝ) :
    tripleVec ρ μ (vecRect F) ∈ (matrixRegressionNF X Y γ).primalFeasible ↔
      nuclearNormMat (Y - F * X) ≤ ρ ∧ ‖vecRect F‖ ≤ μ := by
  rw [mem_primalFeasible_matrixRegressionNF_iff, fstCoord_tripleVec, sndCoord_tripleVec,
    restVec_tripleVec, matRect_vecRect]

/-- For $0 \le \gamma$, the conic optimal value of `matrixRegressionNF` equals the unconstrained
regularized nuclear-norm infimum over $F \in \mathbb{R}^{m \times l}$. -/
theorem primalOptVal_matrixRegressionNF {m l k : ℕ}
    (X : Matrix (Fin l) (Fin k) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (matrixRegressionNF X Y γ).primalOptVal =
      ⨅ F : Matrix (Fin m) (Fin l) ℝ,
        ((nuclearNormMat (Y - F * X) + γ * ‖vecRect F‖ : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun F ↦ ?_
    have hz : tripleVec (nuclearNormMat (Y - F * X)) ‖vecRect F‖ (vecRect F) ∈
        (matrixRegressionNF X Y γ).primalFeasible :=
      (tripleVec_mem_primalFeasible_matrixRegressionNF_iff X Y γ _ _ F).mpr ⟨le_rfl, le_rfl⟩
    have hle := ConicProgram.primalOptVal_le_of_mem hz
    rwa [primalObj_matrixRegressionNF] at hle
  · rw [ConicProgram.primalOptVal_def, le_sInf_iff, Set.forall_mem_image]
    intro z hz
    obtain ⟨hnuc, hsoc⟩ := (mem_primalFeasible_matrixRegressionNF_iff X Y γ z).mp hz
    let F := matRect (restVec z)
    have hobj : (matrixRegressionNF X Y γ).primalObj z = fstCoord z + γ * sndCoord z := by
      conv_lhs => rw [← tripleVec_eta z, ← vecRect_matRect (restVec z)]
      exact primalObj_matrixRegressionNF X Y γ (fstCoord z) (sndCoord z) F
    have hle : nuclearNormMat (Y - F * X) + γ * ‖vecRect F‖ ≤
        (matrixRegressionNF X Y γ).primalObj z := by
      rw [hobj, show vecRect F = restVec z from vecRect_matRect (restVec z)]
      linarith [mul_le_mul_of_nonneg_left hsoc hγ]
    exact (iInf_le _ F).trans (EReal.coe_le_coe_iff.mpr hle)

/-- Existence of a primal optimal multi-response estimator whenever $0 < \gamma$. -/
theorem exists_isPrimalOptimal_matrixRegressionNF {m l k : ℕ}
    (X : Matrix (Fin l) (Fin k) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ z : EuclideanSpace ℝ (Fin (2 + m * l)), (matrixRegressionNF X Y γ).IsPrimalOptimal z := by
  let ψ : EuclideanSpace ℝ (Fin (m * l)) → ℝ :=
    fun w ↦ nuclearNormMat (Y - matRect w * X) + γ * ‖w‖
  have hψ_cont : Continuous ψ := by
    have h1 : Continuous (fun w : EuclideanSpace ℝ (Fin (m * l)) ↦ Y - matRect w * X) :=
      continuous_const.sub ((mulRightMatCLM X).continuous.comp (matRectCLM m l).continuous)
    have h2 : Continuous (fun M : Matrix (Fin m) (Fin k) ℝ ↦ nuclearNormMat M) := by
      have heq : (fun M : Matrix (Fin m) (Fin k) ℝ ↦ nuclearNormMat M) = Matrix.nuclearNorm :=
        funext nuclearNormMat_eq_nuclearNorm
      rw [heq]; exact Matrix.continuous_nuclearNorm
    exact (h2.comp h1).add (continuous_const.mul continuous_norm)
  let S_sub : Set (EuclideanSpace ℝ (Fin (m * l))) := {w | ψ w ≤ ψ 0}
  have h0_mem : (0 : EuclideanSpace ℝ (Fin (m * l))) ∈ S_sub := le_refl (ψ 0)
  have hcomp : IsCompact S_sub := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m * l))) (ψ 0 / γ)).of_isClosed_subset
      (isClosed_le hψ_cont continuous_const) fun w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnn : 0 ≤ nuclearNormMat (Y - matRect w * X) := nuclearNormMat_nonneg _
    have hmul : γ * ‖w‖ ≤ ψ 0 := by change ψ w ≤ ψ 0 at hw; dsimp [ψ] at hw; linarith
    exact (le_div_iff₀' hγ).mpr hmul
  obtain ⟨w_opt, _, hw_min⟩ := hcomp.exists_isMinOn ⟨0, h0_mem⟩ hψ_cont.continuousOn
  have hw_global : ∀ w : EuclideanSpace ℝ (Fin (m * l)), ψ w_opt ≤ ψ w := fun w ↦ by
    by_cases hw : w ∈ S_sub
    · exact hw_min hw
    · exact (hw_min h0_mem).trans (not_le.mp hw).le
  let z_opt := tripleVec (nuclearNormMat (Y - matRect w_opt * X)) ‖w_opt‖ w_opt
  refine ⟨z_opt, ?_, fun z' hz' ↦ ?_⟩
  · rw [mem_primalFeasible_matrixRegressionNF_iff]
    dsimp only [z_opt]
    rw [fstCoord_tripleVec, sndCoord_tripleVec, restVec_tripleVec]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨hnuc, hsoc⟩ := (mem_primalFeasible_matrixRegressionNF_iff X Y γ z').mp hz'
    have hobj_opt : (matrixRegressionNF X Y γ).primalObj z_opt = ψ w_opt := by
      dsimp only [z_opt, ψ]
      conv_lhs => rw [← vecRect_matRect w_opt]
      rw [primalObj_matrixRegressionNF, vecRect_matRect]
    have hobj_z' : (matrixRegressionNF X Y γ).primalObj z' =
        fstCoord z' + γ * sndCoord z' := by
      conv_lhs => rw [← tripleVec_eta z', ← vecRect_matRect (restVec z')]
      exact primalObj_matrixRegressionNF X Y γ _ _ _
    rw [hobj_opt, hobj_z']
    have hle := hw_global (restVec z')
    dsimp [ψ] at hle
    linarith [mul_le_mul_of_nonneg_left hsoc hγ.le]

/-- Semidefinite + second-order-cone extended formulation of `matrixRegressionNF` via
`nuclearNormConeEF` and `ExtendedFormulation.refl (socCone (m * l))`. -/
noncomputable def matrixRegressionEF {m l k : ℕ}
    (X : Matrix (Fin l) (Fin k) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) (γ : ℝ) :
    ConicProgram ((2 + m * l) + (sdim m + sdim k)) 0 ((1 + sdim (m + k)) + (1 + m * l)) :=
  (matrixRegressionNF X Y γ).toExtended
    ((nuclearNormConeEF m k).prod (ExtendedFormulation.refl (socCone (m * l))))

@[simp] theorem primalOptVal_matrixRegressionEF {m l k : ℕ}
    (X : Matrix (Fin l) (Fin k) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) (γ : ℝ) :
    (matrixRegressionEF X Y γ).primalOptVal = (matrixRegressionNF X Y γ).primalOptVal :=
  ConicProgram.primalOptVal_toExtended _ _

/-- Square-design ($l = m$) dimension identities $\bar{n} = 2 + m^2 + \mathrm{sd}(m) +
\mathrm{sd}(k)$ and $\bar{q} = \bar{n} + m k$, together with the $m = 15, k = 50$ benchmark. -/
theorem matrixRegression_dims_square (m k : ℕ) :
    (1 + sdim (m + k)) + (1 + m * m) = ((2 + m * m) + (sdim m + sdim k)) + m * k ∧
      (nuclearNormConeStats m k).ν + 2 = 3 + m ∧
      (nuclearNormConeStats m k).νBar + 2 = (3 + m) + k ∧
      (2 + 15 * 15) + (sdim 15 + sdim 50) = 1622 ∧
      (1 + 15 * 50) + (1 + 15 * 15) = 977 := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · rw [sdim_add]; omega
  · dsimp [nuclearNormConeStats]; omega
  · dsimp [nuclearNormConeStats]; omega

/-! ### 6. Continuous D-optimal experiment design (`rtdet` and `logdet` variants) -/

/-- Experiment design Fisher information matrix $F \mathrm{Diag}(\mu) F^\top \in \mathbb{S}^k$. -/
def infoMatrix {k m : ℕ} (F : Matrix (Fin k) (Fin m) ℝ) (μ : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin k) (Fin k) ℝ :=
  F * Matrix.diagonal μ.ofLp * Fᵀ

lemma infoMatrix_def {k m : ℕ} (F : Matrix (Fin k) (Fin m) ℝ) (μ : EuclideanSpace ℝ (Fin m)) :
    infoMatrix F μ = F * Matrix.diagonal μ.ofLp * Fᵀ := rfl

theorem isSymm_infoMatrix {k m : ℕ} (F : Matrix (Fin k) (Fin m) ℝ)
    (μ : EuclideanSpace ℝ (Fin m)) : (infoMatrix F μ).IsSymm := by
  rw [Matrix.IsSymm, infoMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem posSemidef_infoMatrix {k m : ℕ} (F : Matrix (Fin k) (Fin m) ℝ)
    {μ : EuclideanSpace ℝ (Fin m)} (hμ : ∀ i : Fin m, 0 ≤ μ i) :
    (infoMatrix F μ).PosSemidef := by
  have hd : (Matrix.diagonal μ.ofLp).PosSemidef := Matrix.PosSemidef.diagonal hμ
  simpa [infoMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hd.mul_mul_conjTranspose_same F

/-- Continuous linear map $\mu \mapsto F \mathrm{Diag}(\mu) F^\top$. -/
noncomputable def infoMatrixCLM {k m : ℕ} (F : Matrix (Fin k) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin k) (Fin k) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := infoMatrix F
      map_add' := fun x y ↦ by
        have hd : Matrix.diagonal (x + y).ofLp =
            Matrix.diagonal x.ofLp + Matrix.diagonal y.ofLp := by
          ext i j; by_cases h : i = j <;> simp [h]
        rw [infoMatrix_def, infoMatrix_def, infoMatrix_def, hd, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x ↦ by
        have hd : Matrix.diagonal (c • x).ofLp = c • Matrix.diagonal x.ofLp := by
          ext i j; by_cases h : i = j <;> simp [h]
        rw [infoMatrix_def, infoMatrix_def, hd, Matrix.mul_smul, Matrix.smul_mul,
          RingHom.id_apply] }

@[simp, grind =] lemma infoMatrixCLM_apply {k m : ℕ} (F : Matrix (Fin k) (Fin m) ℝ)
    (μ : EuclideanSpace ℝ (Fin m)) :
    infoMatrixCLM F μ = infoMatrix F μ := rfl

/-- Centered $\ell_\infty$ box constraint equivalence:
$(l / 2, \mu - (l / 2) e) \in \mathcal{K}_{\ell_\infty} \iff 0 \le l \wedge
\forall i,\, 0 \le \mu_i \le l$. -/
theorem pairVec_box_mem_linfCone_iff {m : ℕ} (l : ℝ) (μ : EuclideanSpace ℝ (Fin m)) :
    pairVec (l / 2) (μ - (l / 2) • onesVec m) ∈ linfCone m ↔
      0 ≤ l ∧ ∀ i : Fin m, 0 ≤ μ i ∧ μ i ≤ l := by
  rw [pairVec_mem_linfCone_iff]
  refine ⟨fun ⟨hl2, hinf⟩ ↦ ?_, fun ⟨hl, hbox⟩ ↦ ?_⟩
  · refine ⟨by linarith, fun i ↦ ?_⟩
    have hi := (linfNormVec_le_iff hl2).mp hinf i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
      abs_le] at hi
    exact ⟨by linarith, by linarith⟩
  · have hl2 : 0 ≤ l / 2 := by linarith
    refine ⟨hl2, (linfNormVec_le_iff hl2).mpr fun i ↦ ?_⟩
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one, abs_le]
    exact ⟨by linarith [(hbox i).1], by linarith [(hbox i).2]⟩

/-- Budget- and box-feasible experiment design set
$\{\mu \in \mathbb{R}^m : e^\top \mu = j,\, 0 \le l,\, \forall i,\, 0 \le \mu_i \le l\}$. -/
def expDesignFeasible (m : ℕ) (j l : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {μ | inner ℝ (onesVec m) μ = j ∧ 0 ≤ l ∧ ∀ i : Fin m, 0 ≤ μ i ∧ μ i ≤ l}

@[simp, grind =] lemma mem_expDesignFeasible_iff {m : ℕ} {j l : ℝ}
    {μ : EuclideanSpace ℝ (Fin m)} :
    μ ∈ expDesignFeasible m j l ↔
      inner ℝ (onesVec m) μ = j ∧ 0 ≤ l ∧ ∀ i : Fin m, 0 ≤ μ i ∧ μ i ≤ l := .rfl

theorem isCompact_expDesignFeasible (m : ℕ) (j l : ℝ) :
    IsCompact (expDesignFeasible m j l) := by
  have hclosed : IsClosed (expDesignFeasible m j l) := by
    have h1 : IsClosed {μ : EuclideanSpace ℝ (Fin m) | inner ℝ (onesVec m) μ = j} :=
      isClosed_eq (innerSL ℝ (onesVec m)).continuous continuous_const
    have h2 : IsClosed {μ : EuclideanSpace ℝ (Fin m) | 0 ≤ l} := isClosed_const
    have h3 : IsClosed {μ : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 ≤ μ i ∧ μ i ≤ l} := by
      rw [show {μ : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 ≤ μ i ∧ μ i ≤ l} =
          ⋂ i : Fin m, ({μ | 0 ≤ μ i} ∩ {μ | μ i ≤ l}) by ext; simp]
      exact isClosed_iInter fun i ↦
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
          (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)
    have heq : expDesignFeasible m j l =
        {μ | inner ℝ (onesVec m) μ = j} ∩
          ({μ | 0 ≤ l} ∩ {μ | ∀ i : Fin m, 0 ≤ μ i ∧ μ i ≤ l}) := by ext; rfl
    rw [heq]; exact h1.inter (h2.inter h3)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) ((m : ℝ) * |l|)).of_isClosed_subset
    hclosed fun μ hμ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨_, _, hbox⟩ := hμ
  have hsq : ‖μ‖ ^ 2 ≤ ((m : ℝ) * |l|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin m, ‖μ i‖ ^ 2 ≤ ∑ _i : Fin m, l ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hbox i).1, (hbox i).2]
    rw [show (∑ _i : Fin m, l ^ 2) = (m : ℝ) * l ^ 2 by simp] at hsum
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      have hm_sq : (m : ℝ) * l ^ 2 ≤ ((m : ℝ) * |l|) ^ 2 := by
        rw [mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg l)
      exact hsum.trans hm_sq
  exact le_of_sq_le_sq hsq (mul_nonneg (Nat.cast_nonneg m) (abs_nonneg l))

/-- Sufficient condition for positive-definite D-optimal design feasibility via the uniform design
$\mu_0 = (j / m) e$: whenever $0 < m$, $0 < j \le m l$, and $F F^\top \succ 0$, $\mu_0$ is budget-
and box-feasible with $F \mathrm{Diag}(\mu_0) F^\top \succ 0$. -/
theorem exists_posDef_infoMatrix_of_uniform {k m : ℕ} {F : Matrix (Fin k) (Fin m) ℝ}
    {j l : ℝ} (hm : 0 < m) (hj : 0 < j) (hjl : j ≤ (m : ℝ) * l)
    (hFFt : (F * Fᵀ).PosDef) :
    ∃ μ₀ ∈ expDesignFeasible m j l, (infoMatrix F μ₀).PosDef := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let μ₀ : EuclideanSpace ℝ (Fin m) := (j / (m : ℝ)) • onesVec m
  refine ⟨μ₀, ?_, ?_⟩
  · rw [mem_expDesignFeasible_iff]
    have hl_pos : 0 ≤ l := by
      by_contra hneg; push Not at hneg
      nlinarith [mul_neg_of_pos_of_neg hm_pos hneg]
    refine ⟨?_, hl_pos, fun i ↦ ?_⟩
    · rw [inner_onesVec_left]
      have hsum : (∑ _i : Fin m, μ₀ _i) = (m : ℝ) * (j / (m : ℝ)) := by simp [μ₀]
      rw [hsum, mul_div_cancel₀ _ hm_pos.ne']
    · simp only [μ₀, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
      exact ⟨(div_pos hj hm_pos).le, (div_le_iff₀' hm_pos).mpr hjl⟩
  · have hdiag : Matrix.diagonal μ₀.ofLp = (j / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext a b; by_cases hab : a = b <;> simp [μ₀, hab]
    have hinfo : infoMatrix F μ₀ = (j / (m : ℝ)) • (F * Fᵀ) := by
      rw [infoMatrix_def, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hinfo]
    exact hFFt.smul (div_pos hj hm_pos)

/-- Root-determinant natural conic formulation (`rtdet`) of continuous D-optimal experiment design
on $(\rho, \mu) \in \mathbb{R}^{1 + m}$, minimizing $-\rho$ subject to $e^\top \mu = j$,
$(l / 2, \mu - (l / 2) e) \in \mathcal{K}_{\ell_\infty}$, and
$(\rho, \mathrm{vec}(F \mathrm{Diag}(\mu) F^\top)) \in \mathcal{K}_{\mathrm{rtdet}}$. -/
noncomputable def expDesignRtdetNF {k m : ℕ} (hk : 0 < k) (F : Matrix (Fin k) (Fin m) ℝ)
    (j l : ℝ) : ConicProgram (1 + m) 1 ((1 + m) + (1 + sdim k)) where
  c := pairVec (-1) 0
  A := ((innerSL ℝ (onesVec m)).comp (tailVecCLM m)).smulRight (onesVec 1)
  b := j • onesVec 1
  G := appendCLM
    (pairVecCLM 0 (-tailVecCLM m))
    (pairVecCLM (-headCoordCLM m)
      (-(vecSymmCLM k).comp ((infoMatrixCLM F).comp (tailVecCLM m))))
  h := appendVec (pairVec (l / 2) (-(l / 2) • onesVec m)) 0
  K := prodProperCone (linfCone m) (rootDetCone k hk)

/-- Log-determinant natural conic formulation (`logdet`) of continuous D-optimal experiment design
on $(\rho, \mu) \in \mathbb{R}^{1 + m}$, minimizing $-\rho$ subject to $e^\top \mu = j$,
$(l / 2, \mu - (l / 2) e) \in \mathcal{K}_{\ell_\infty}$, and
$(\rho, 1, \mathrm{vec}(F \mathrm{Diag}(\mu) F^\top)) \in \mathcal{K}_{\mathrm{logdet}}$. -/
noncomputable def expDesignLogdetNF {k m : ℕ} (hk : 0 < k) (F : Matrix (Fin k) (Fin m) ℝ)
    (j l : ℝ) : ConicProgram (1 + m) 1 ((1 + m) + (2 + sdim k)) where
  c := pairVec (-1) 0
  A := ((innerSL ℝ (onesVec m)).comp (tailVecCLM m)).smulRight (onesVec 1)
  b := j • onesVec 1
  G := appendCLM
    (pairVecCLM 0 (-tailVecCLM m))
    (tripleVecCLM (-headCoordCLM m) 0
      (-(vecSymmCLM k).comp ((infoMatrixCLM F).comp (tailVecCLM m))))
  h := appendVec (pairVec (l / 2) (-(l / 2) • onesVec m)) (tripleVec 0 1 0)
  K := prodProperCone (linfCone m) (logDetCone k hk)

theorem primalObj_expDesignRtdetNF {k m : ℕ} (hk : 0 < k) (F : Matrix (Fin k) (Fin m) ℝ)
    (j l : ℝ) (z : EuclideanSpace ℝ (Fin (1 + m))) :
    (expDesignRtdetNF hk F j l).primalObj z = -headCoord z := by
  change inner ℝ (pairVec (-1) 0) z = -headCoord z
  conv_lhs => rw [← pairVec_headCoord_tailVec z]
  rw [inner_pairVec, inner_zero_left, add_zero]; ring

theorem primalObj_expDesignLogdetNF {k m : ℕ} (hk : 0 < k) (F : Matrix (Fin k) (Fin m) ℝ)
    (j l : ℝ) (z : EuclideanSpace ℝ (Fin (1 + m))) :
    (expDesignLogdetNF hk F j l).primalObj z = -headCoord z := by
  change inner ℝ (pairVec (-1) 0) z = -headCoord z
  conv_lhs => rw [← pairVec_headCoord_tailVec z]
  rw [inner_pairVec, inner_zero_left, add_zero]; ring

private lemma smul_onesVec_one_sub_eq_zero_iff (a b : ℝ) :
    a • onesVec 1 - b • onesVec 1 = 0 ↔ b = a := by
  rw [sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa using (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h).symm

theorem mem_primalFeasible_expDesignRtdetNF_iff {k m : ℕ} (hk : 0 < k)
    (F : Matrix (Fin k) (Fin m) ℝ) (j l : ℝ) (z : EuclideanSpace ℝ (Fin (1 + m))) :
    z ∈ (expDesignRtdetNF hk F j l).primalFeasible ↔
      tailVec z ∈ expDesignFeasible m j l ∧
        headCoord z ≤ (infoMatrix F (tailVec z)).det ^ (1 / (k : ℝ)) := by
  rw [ConicProgram.mem_primalFeasible_iff]
  change j • onesVec 1 - inner ℝ (onesVec m) (tailVec z) • onesVec 1 = 0 ∧
      appendVec (pairVec (l / 2) (-(l / 2) • onesVec m)) 0 -
        appendVec (pairVec 0 (-tailVec z))
          (pairVec (-headCoord z) (-vecSymm (infoMatrix F (tailVec z)))) ∈
        prodProperCone (linfCone m) (rootDetCone k hk) ↔ _
  have hsub : -(l / 2) • onesVec m - -tailVec z = tailVec z - (l / 2) • onesVec m := by
    rw [neg_smul]; abel
  have hcone : appendVec (pairVec (l / 2) (-(l / 2) • onesVec m))
          (0 : EuclideanSpace ℝ (Fin (1 + sdim k))) -
        appendVec (pairVec 0 (-tailVec z))
          (pairVec (-headCoord z) (-vecSymm (infoMatrix F (tailVec z)))) =
      appendVec (pairVec (l / 2) (tailVec z - (l / 2) • onesVec m))
        (pairVec (headCoord z) (vecSymm (infoMatrix F (tailVec z)))) := by
    rw [← appendVec_sub, ← pairVec_sub, sub_zero, hsub, ← pairVec_zero (sdim k), ← pairVec_sub,
      sub_neg_eq_add, zero_add, sub_neg_eq_add, zero_add]
  rw [smul_onesVec_one_sub_eq_zero_iff, hcone, mem_prodProperCone_iff, pairVec_box_mem_linfCone_iff,
    pairVec_vecSymm_mem_rootDetCone_iff _ (isSymm_infoMatrix F (tailVec z))]
  exact ⟨fun ⟨hj', ⟨hl, hbox⟩, _, hdet⟩ ↦ ⟨⟨hj', hl, hbox⟩, hdet⟩,
    fun ⟨⟨hj', hl, hbox⟩, hdet⟩ ↦
      ⟨hj', ⟨hl, hbox⟩, posSemidef_infoMatrix F fun i ↦ (hbox i).1, hdet⟩⟩

theorem mem_primalFeasible_expDesignLogdetNF_iff {k m : ℕ} (hk : 0 < k)
    (F : Matrix (Fin k) (Fin m) ℝ) (j l : ℝ) (z : EuclideanSpace ℝ (Fin (1 + m))) :
    z ∈ (expDesignLogdetNF hk F j l).primalFeasible ↔
      tailVec z ∈ expDesignFeasible m j l ∧
        (infoMatrix F (tailVec z)).PosDef ∧
        headCoord z ≤ Real.log (infoMatrix F (tailVec z)).det := by
  rw [ConicProgram.mem_primalFeasible_iff]
  change j • onesVec 1 - inner ℝ (onesVec m) (tailVec z) • onesVec 1 = 0 ∧
      appendVec (pairVec (l / 2) (-(l / 2) • onesVec m)) (tripleVec 0 1 0) -
        appendVec (pairVec 0 (-tailVec z))
          (tripleVec (-headCoord z) 0 (-vecSymm (infoMatrix F (tailVec z)))) ∈
        prodProperCone (linfCone m) (logDetCone k hk) ↔ _
  have hsub : -(l / 2) • onesVec m - -tailVec z = tailVec z - (l / 2) • onesVec m := by
    rw [neg_smul]; abel
  have hcone : appendVec (pairVec (l / 2) (-(l / 2) • onesVec m))
          (tripleVec 0 1 (0 : EuclideanSpace ℝ (Fin (sdim k)))) -
        appendVec (pairVec 0 (-tailVec z))
          (tripleVec (-headCoord z) 0 (-vecSymm (infoMatrix F (tailVec z)))) =
      appendVec (pairVec (l / 2) (tailVec z - (l / 2) • onesVec m))
        (tripleVec (headCoord z) 1 (vecSymm (infoMatrix F (tailVec z)))) := by
    rw [← appendVec_sub, ← pairVec_sub, sub_zero, hsub, ← tripleVec_sub, sub_neg_eq_add, zero_add,
      sub_zero, sub_neg_eq_add, zero_add]
  rw [smul_onesVec_one_sub_eq_zero_iff, hcone, mem_prodProperCone_iff, pairVec_box_mem_linfCone_iff,
    tripleVec_vecSymm_mem_logDetCone_iff _ _ (isSymm_infoMatrix F (tailVec z))]
  simp only [zero_lt_one, one_div_one, one_smul, one_mul, true_and, one_ne_zero, false_and,
    or_false]
  exact ⟨fun ⟨hj', ⟨hl, hbox⟩, hpd, hlog⟩ ↦ ⟨⟨hj', hl, hbox⟩, hpd, hlog⟩,
    fun ⟨⟨hj', hl, hbox⟩, hpd, hlog⟩ ↦ ⟨hj', ⟨hl, hbox⟩, hpd, hlog⟩⟩

/-- Characterization of optimal designs for `expDesignRtdetNF`: $\mu$ is the design component of a
primal optimal solution iff $\mu$ maximizes $\det(F \mathrm{Diag}(\cdot) F^\top)$ over
`expDesignFeasible m j l`. -/
theorem exists_isPrimalOptimal_tailVec_expDesignRtdetNF_iff {k m : ℕ} (hk : 0 < k)
    (F : Matrix (Fin k) (Fin m) ℝ) (j l : ℝ) (μ : EuclideanSpace ℝ (Fin m)) :
    (∃ z : EuclideanSpace ℝ (Fin (1 + m)),
        (expDesignRtdetNF hk F j l).IsPrimalOptimal z ∧ tailVec z = μ) ↔
      μ ∈ expDesignFeasible m j l ∧
        ∀ μ' ∈ expDesignFeasible m j l, (infoMatrix F μ').det ≤ (infoMatrix F μ).det := by
  have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk)
  refine ⟨?_, fun ⟨hμ, hmax⟩ ↦ ?_⟩
  · rintro ⟨z, ⟨hz_feas, hz_min⟩, rfl⟩
    obtain ⟨hμ_feas, hρ_le⟩ := (mem_primalFeasible_expDesignRtdetNF_iff hk F j l z).mp hz_feas
    refine ⟨hμ_feas, fun μ' hμ' ↦ ?_⟩
    let z' := pairVec ((infoMatrix F μ').det ^ (1 / (k : ℝ))) μ'
    have hz'_feas : z' ∈ (expDesignRtdetNF hk F j l).primalFeasible := by
      rw [mem_primalFeasible_expDesignRtdetNF_iff, headCoord_pairVec, tailVec_pairVec]
      exact ⟨hμ', le_rfl⟩
    have hle := hz_min z' hz'_feas
    simp only [primalObj_expDesignRtdetNF, headCoord_pairVec, z'] at hle
    have hrpow_le : (infoMatrix F μ').det ^ (1 / (k : ℝ)) ≤
        (infoMatrix F (tailVec z)).det ^ (1 / (k : ℝ)) := by linarith
    have hnn' : 0 ≤ (infoMatrix F μ').det :=
      (posSemidef_infoMatrix F fun i ↦ (hμ'.2.2 i).1).det_nonneg
    have hnn : 0 ≤ (infoMatrix F (tailVec z)).det :=
      (posSemidef_infoMatrix F fun i ↦ (hμ_feas.2.2 i).1).det_nonneg
    exact (Real.rpow_le_rpow_iff hnn' hnn hk_pos).mp hrpow_le
  · let z := pairVec ((infoMatrix F μ).det ^ (1 / (k : ℝ))) μ
    refine ⟨z, ⟨?_, fun z' hz' ↦ ?_⟩, tailVec_pairVec _ _⟩
    · rw [mem_primalFeasible_expDesignRtdetNF_iff, headCoord_pairVec, tailVec_pairVec]
      exact ⟨hμ, le_rfl⟩
    · obtain ⟨hμ', hρ'⟩ := (mem_primalFeasible_expDesignRtdetNF_iff hk F j l z').mp hz'
      have hnn' : 0 ≤ (infoMatrix F (tailVec z')).det :=
        (posSemidef_infoMatrix F fun i ↦ (hμ'.2.2 i).1).det_nonneg
      have hrpow_le := Real.rpow_le_rpow hnn' (hmax (tailVec z') hμ') hk_pos.le
      simp only [primalObj_expDesignRtdetNF, headCoord_pairVec, z]
      linarith

/-- Optimal-design equivalence between the root-determinant (`rtdet`) and log-determinant
(`logdet`) formulations under the standing D-optimal design regularity hypothesis that some
feasible design achieves a positive-definite information matrix. -/
theorem exists_isPrimalOptimal_tailVec_expDesignRtdetNF_iff_logdetNF {k m : ℕ} (hk : 0 < k)
    (F : Matrix (Fin k) (Fin m) ℝ) (j l : ℝ)
    (hPD : ∃ μ₀ ∈ expDesignFeasible m j l, (infoMatrix F μ₀).PosDef)
    (μ : EuclideanSpace ℝ (Fin m)) :
    (∃ z : EuclideanSpace ℝ (Fin (1 + m)),
        (expDesignRtdetNF hk F j l).IsPrimalOptimal z ∧ tailVec z = μ) ↔
      (∃ z : EuclideanSpace ℝ (Fin (1 + m)),
        (expDesignLogdetNF hk F j l).IsPrimalOptimal z ∧ tailVec z = μ) := by
  rw [exists_isPrimalOptimal_tailVec_expDesignRtdetNF_iff]
  obtain ⟨μ₀, hμ₀_feas, hμ₀_pd⟩ := hPD
  refine ⟨fun ⟨hμ, hmax⟩ ↦ ?_, ?_⟩
  · have hdet_pos : 0 < (infoMatrix F μ).det := hμ₀_pd.det_pos.trans_le (hmax μ₀ hμ₀_feas)
    have hμ_pd : (infoMatrix F μ).PosDef :=
      (posSemidef_infoMatrix F fun i ↦ (hμ.2.2 i).1).posDef_iff_det_ne_zero.mpr hdet_pos.ne'
    let z := pairVec (Real.log (infoMatrix F μ).det) μ
    refine ⟨z, ⟨?_, fun z' hz' ↦ ?_⟩, tailVec_pairVec _ _⟩
    · rw [mem_primalFeasible_expDesignLogdetNF_iff, headCoord_pairVec, tailVec_pairVec]
      exact ⟨hμ, hμ_pd, le_rfl⟩
    · obtain ⟨hμ', hpd', hρ'⟩ := (mem_primalFeasible_expDesignLogdetNF_iff hk F j l z').mp hz'
      have hlog_le := Real.log_le_log hpd'.det_pos (hmax (tailVec z') hμ')
      simp only [primalObj_expDesignLogdetNF, headCoord_pairVec, z]
      linarith
  · rintro ⟨z, ⟨hz_feas, hz_min⟩, rfl⟩
    obtain ⟨hμ_feas, hμ_pd, hρ_le⟩ :=
      (mem_primalFeasible_expDesignLogdetNF_iff hk F j l z).mp hz_feas
    refine ⟨hμ_feas, fun μ' hμ' ↦ ?_⟩
    have hpsd' := posSemidef_infoMatrix F fun i ↦ (hμ'.2.2 i).1
    rcases eq_or_lt_of_le hpsd'.det_nonneg with hdet0 | hdet_pos'
    · linarith [hμ_pd.det_pos]
    · have hpd' : (infoMatrix F μ').PosDef := hpsd'.posDef_iff_det_ne_zero.mpr hdet_pos'.ne'
      let z' := pairVec (Real.log (infoMatrix F μ').det) μ'
      have hz'_feas : z' ∈ (expDesignLogdetNF hk F j l).primalFeasible := by
        rw [mem_primalFeasible_expDesignLogdetNF_iff, headCoord_pairVec, tailVec_pairVec]
        exact ⟨hμ', hpd', le_rfl⟩
      have hle := hz_min z' hz'_feas
      simp only [primalObj_expDesignLogdetNF, headCoord_pairVec, z'] at hle
      have hlog_le : Real.log (infoMatrix F μ').det ≤
          Real.log (infoMatrix F (tailVec z)).det := by linarith
      exact (Real.log_le_log_iff hdet_pos' hμ_pd.det_pos).mp hlog_le

/-- Existence of a primal optimal solution for `expDesignRtdetNF` whenever the budget/box design
polytope is nonempty. -/
theorem exists_isPrimalOptimal_expDesignRtdetNF {k m : ℕ} (hk : 0 < k)
    (F : Matrix (Fin k) (Fin m) ℝ) {j l : ℝ}
    (hne : (expDesignFeasible m j l).Nonempty) :
    ∃ z : EuclideanSpace ℝ (Fin (1 + m)), (expDesignRtdetNF hk F j l).IsPrimalOptimal z := by
  have hcont : ContinuousOn (fun μ ↦ (infoMatrix F μ).det) (expDesignFeasible m j l) :=
    (Continuous.matrix_det (infoMatrixCLM F).continuous).continuousOn
  obtain ⟨μ, hμ, hmax⟩ := (isCompact_expDesignFeasible m j l).exists_isMaxOn hne hcont
  obtain ⟨z, hz, _⟩ := (exists_isPrimalOptimal_tailVec_expDesignRtdetNF_iff hk F j l μ).mpr
    ⟨hμ, fun μ' hμ' ↦ hmax hμ'⟩
  exact ⟨z, hz⟩

/-- Existence of a simultaneous optimal design $\mu$ for both `expDesignRtdetNF` and
`expDesignLogdetNF` under the standing positive-definite feasibility hypothesis. -/
theorem exists_isPrimalOptimal_expDesignLogdetNF {k m : ℕ} (hk : 0 < k)
    (F : Matrix (Fin k) (Fin m) ℝ) {j l : ℝ}
    (hPD : ∃ μ₀ ∈ expDesignFeasible m j l, (infoMatrix F μ₀).PosDef) :
    ∃ μ : EuclideanSpace ℝ (Fin m),
      (∃ z₁, (expDesignRtdetNF hk F j l).IsPrimalOptimal z₁ ∧ tailVec z₁ = μ) ∧
        (∃ z₂, (expDesignLogdetNF hk F j l).IsPrimalOptimal z₂ ∧ tailVec z₂ = μ) := by
  obtain ⟨μ₀, hμ₀, hpd₀⟩ := hPD
  obtain ⟨z₁, hz₁⟩ := exists_isPrimalOptimal_expDesignRtdetNF hk F ⟨μ₀, hμ₀⟩
  refine ⟨tailVec z₁, ⟨z₁, hz₁, rfl⟩, ?_⟩
  exact (exists_isPrimalOptimal_tailVec_expDesignRtdetNF_iff_logdetNF hk F j l
    ⟨μ₀, hμ₀, hpd₀⟩ (tailVec z₁)).mp ⟨z₁, hz₁, rfl⟩

/-- Standard-cone extended formulation (EF-exp) of `expDesignRtdetNF` via `linfConeEF` and
`rootDetConeFullEF`. -/
noncomputable def expDesignRtdetEFExp {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (F : Matrix (Fin k) (Fin m) ℝ) (j l : ℝ) :
    ConicProgram ((1 + m) + (sdim k + (1 + k))) 1
      ((m + m) + ((2 + 3 * k) + sdim (k + k))) :=
  (expDesignRtdetNF hk F j l).toExtended
    (((linfConeEF m hm).prod (rootDetConeFullEF k hk)).castDims (Nat.zero_add _) rfl rfl)

@[simp] theorem primalOptVal_expDesignRtdetEFExp {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (F : Matrix (Fin k) (Fin m) ℝ) (j l : ℝ) :
    (expDesignRtdetEFExp hk hm F j l).primalOptVal =
      (expDesignRtdetNF hk F j l).primalOptVal :=
  ConicProgram.primalOptVal_toExtended _ _

/-- Standard-cone extended formulation of `expDesignLogdetNF` via `linfConeEF` and
`logDetConeFullEF`. -/
noncomputable def expDesignLogdetEF {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (F : Matrix (Fin k) (Fin m) ℝ) (j l : ℝ) :
    ConicProgram ((1 + m) + (sdim k + k)) 1
      ((m + m) + ((1 + 3 * k) + sdim (k + k))) :=
  (expDesignLogdetNF hk F j l).toExtended
    (((linfConeEF m hm).prod (logDetConeFullEF k hk)).castDims (Nat.zero_add _) rfl rfl)

@[simp] theorem primalOptVal_expDesignLogdetEF {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (F : Matrix (Fin k) (Fin m) ℝ) (j l : ℝ) :
    (expDesignLogdetEF hk hm F j l).primalOptVal =
      (expDesignLogdetNF hk F j l).primalOptVal :=
  ConicProgram.primalOptVal_toExtended _ _

/-- Exact dimension and barrier-parameter formulas for `expDesignLogdetNF` and `expDesignLogdetEF`
at $m = 2 k$, together with the $k = 50$ benchmark ($\bar{n} = 1426$, $q = 1378$,
$\bar{q} = 5401$). -/
theorem expDesignLogdet_dims_two_mul (k : ℕ) :
    let m := 2 * k
    (linfConeStats m).ν + (logDetConeStats k).ν = 3 + 3 * k ∧
      (linfConeStats m).νBar + (logDetConeStats k).νBar = 1 + 9 * k ∧
      (m + m) + ((1 + 3 * k) + sdim (k + k)) = 4 * k + ((1 + 3 * k) + sdim (k + k)) ∧
      (1 + 2 * 50) + (sdim 50 + 50) = 1426 ∧
      (1 + 2 * 50) + (2 + sdim 50) = 1378 ∧
      4 * 50 + ((1 + 3 * 50) + sdim (50 + 50)) = 5401 := by
  dsimp only [linfConeStats, logDetConeStats]
  refine ⟨by omega, by omega, by omega, by decide, by decide, by decide⟩

/-- Explicit discrepancy check between the composed auxiliary-variable count
$\mathrm{sd}(d) + d$ of `logDetConeFullEF` (which matches $\bar{n} = 1426$ at $k = 50$ in
, line 23) and the expression $1 + d + \mathrm{sd}(d)$ printed on
line 75 of . -/
theorem logDetConeStats_table1_nAux_discrepancy (d : ℕ) :
    (logDetConeStats d).nAux = sdim d + d ∧
      (logDetConeStats d).nAux ≠ 1 + d + sdim d ∧
      (1 + 2 * 50) + (logDetConeStats 50).nAux = 1426 ∧
      (1 + 2 * 50) + (1 + 50 + sdim 50) = 1427 := by
  rw [logDetConeStats_def]
  exact ⟨rfl, by dsimp; omega, by decide, by decide⟩

/-- Concrete non-degenerate $k = 2, m = 2$ D-optimal experiment design witness
($F = \mathrm{Diag}(2, 3)$, $j = 2$, $l = 2$) verifying positive-definite feasibility, optimal
solution existence, and exact agreement of optimal design $\mu^\ast = (1, 1)$ across the `rtdet`
and `logdet` formulations. -/
theorem expDesign_witness_k2_m2 :
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let μ_opt : EuclideanSpace ℝ (Fin 2) := onesVec 2
    (F * Fᵀ).PosDef ∧
      μ_opt ∈ expDesignFeasible 2 2 2 ∧
      (infoMatrix F μ_opt).PosDef ∧
      (expDesignRtdetNF (by decide) F 2 2).IsPrimalOptimal (pairVec 6 μ_opt) ∧
      (expDesignLogdetNF (by decide) F 2 2).IsPrimalOptimal
        (pairVec (Real.log 36) μ_opt) ∧
      ∀ μ : EuclideanSpace ℝ (Fin 2),
        ((∃ z, (expDesignRtdetNF (by decide) F 2 2).IsPrimalOptimal z ∧ tailVec z = μ) ↔
          μ = μ_opt) ∧
        ((∃ z, (expDesignLogdetNF (by decide) F 2 2).IsPrimalOptimal z ∧ tailVec z = μ) ↔
          μ = μ_opt) := by
  dsimp only
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let μ_opt : EuclideanSpace ℝ (Fin 2) := onesVec 2
  have hFFt_eq : F * Fᵀ = Matrix.diagonal ![4, 9] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F] <;> norm_num
  have hFFt : (F * Fᵀ).PosDef := by
    rw [hFFt_eq]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hμ_feas : μ_opt ∈ expDesignFeasible 2 2 2 := by
    rw [mem_expDesignFeasible_iff, inner_onesVec_left]
    exact ⟨by simp [μ_opt], by norm_num, fun i ↦ by simp [μ_opt]⟩
  have hdet_formula (μ : EuclideanSpace ℝ (Fin 2)) :
      (infoMatrix F μ).det = 36 * (μ 0 * μ 1) := by
    have hmat : infoMatrix F μ = Matrix.diagonal ![4 * μ 0, 9 * μ 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [infoMatrix_def, F, Matrix.mul_apply, Matrix.diagonal_apply] <;> ring
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]; simp; ring
  have hdet_opt : (infoMatrix F μ_opt).det = 36 := by rw [hdet_formula]; simp [μ_opt]
  have hpd_opt : (infoMatrix F μ_opt).PosDef :=
    (posSemidef_infoMatrix F fun i ↦ by simp [μ_opt]).posDef_iff_det_ne_zero.mpr
      (by rw [hdet_opt]; norm_num)
  have hmax_iff (μ : EuclideanSpace ℝ (Fin 2)) :
      (μ ∈ expDesignFeasible 2 2 2 ∧
        ∀ μ' ∈ expDesignFeasible 2 2 2, (infoMatrix F μ').det ≤ (infoMatrix F μ).det) ↔
      μ = μ_opt := by
    have hid (t : ℝ) : 36 * (t * (2 - t)) = 36 - 36 * (t - 1) ^ 2 := by ring
    refine ⟨fun ⟨hfeas, hle⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hsum : μ 0 + μ 1 = 2 := by
        have hs := hfeas.1; rwa [inner_onesVec_left, Fin.sum_univ_two] at hs
      have hge := hle μ_opt hμ_feas
      rw [hdet_opt, hdet_formula μ, show μ 1 = 2 - μ 0 by linarith, hid] at hge
      have h0 : μ 0 = 1 := by nlinarith [sq_nonneg (μ 0 - 1)]
      have h1 : μ 1 = 1 := by linarith
      ext i; fin_cases i <;> simp [μ_opt, h0, h1]
    · subst h
      refine ⟨hμ_feas, fun μ' hμ' ↦ ?_⟩
      have hsum : μ' 0 + μ' 1 = 2 := by
        have hs := hμ'.1; rwa [inner_onesVec_left, Fin.sum_univ_two] at hs
      rw [hdet_opt, hdet_formula μ', show μ' 1 = 2 - μ' 0 by linarith, hid]
      nlinarith [sq_nonneg (μ' 0 - 1)]
  have hrtdet_opt : (expDesignRtdetNF (by decide) F 2 2).IsPrimalOptimal (pairVec 6 μ_opt) := by
    obtain ⟨z, ⟨hfeas, hmin⟩, htail⟩ :=
      (exists_isPrimalOptimal_tailVec_expDesignRtdetNF_iff (by decide) F 2 2 μ_opt).mpr
        ((hmax_iff μ_opt).mpr rfl)
    obtain ⟨_, hρ_le⟩ := (mem_primalFeasible_expDesignRtdetNF_iff (by decide) F 2 2 z).mp hfeas
    rw [htail, hdet_opt] at hρ_le
    have hsqrt : (36 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = 6 := by
      rw [Nat.cast_ofNat, show (36 : ℝ) = 6 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hsqrt] at hρ_le
    have h6_feas : pairVec 6 μ_opt ∈ (expDesignRtdetNF (by decide) F 2 2).primalFeasible := by
      rw [mem_primalFeasible_expDesignRtdetNF_iff, headCoord_pairVec, tailVec_pairVec,
        hdet_opt, hsqrt]
      exact ⟨hμ_feas, le_rfl⟩
    have hge := hmin (pairVec 6 μ_opt) h6_feas
    simp only [primalObj_expDesignRtdetNF, headCoord_pairVec] at hge
    have hz_eq : z = pairVec 6 μ_opt := by
      rw [← pairVec_headCoord_tailVec z, htail]; congr 1; linarith
    exact hz_eq ▸ ⟨hfeas, hmin⟩
  have hlogdet_opt :
      (expDesignLogdetNF (by decide) F 2 2).IsPrimalOptimal (pairVec (Real.log 36) μ_opt) := by
    obtain ⟨z, ⟨hfeas, hmin⟩, htail⟩ :=
      (exists_isPrimalOptimal_tailVec_expDesignRtdetNF_iff_logdetNF (by decide) F 2 2
        ⟨μ_opt, hμ_feas, hpd_opt⟩ μ_opt).mp ⟨pairVec 6 μ_opt, hrtdet_opt, tailVec_pairVec _ _⟩
    obtain ⟨_, _, hρ_le⟩ :=
      (mem_primalFeasible_expDesignLogdetNF_iff (by decide) F 2 2 z).mp hfeas
    rw [htail, hdet_opt] at hρ_le
    have hlog_feas :
        pairVec (Real.log 36) μ_opt ∈ (expDesignLogdetNF (by decide) F 2 2).primalFeasible := by
      rw [mem_primalFeasible_expDesignLogdetNF_iff, headCoord_pairVec, tailVec_pairVec, hdet_opt]
      exact ⟨hμ_feas, hpd_opt, le_rfl⟩
    have hge := hmin (pairVec (Real.log 36) μ_opt) hlog_feas
    simp only [primalObj_expDesignLogdetNF, headCoord_pairVec] at hge
    have hz_eq : z = pairVec (Real.log 36) μ_opt := by
      rw [← pairVec_headCoord_tailVec z, htail]; congr 1; linarith
    exact hz_eq ▸ ⟨hfeas, hmin⟩
  refine ⟨hFFt, hμ_feas, hpd_opt, hrtdet_opt, hlogdet_opt, fun μ ↦ ⟨?_, ?_⟩⟩
  · rw [exists_isPrimalOptimal_tailVec_expDesignRtdetNF_iff, hmax_iff]
  · rw [← exists_isPrimalOptimal_tailVec_expDesignRtdetNF_iff_logdetNF (by decide) F 2 2
      ⟨μ_opt, hμ_feas, hpd_opt⟩, exists_isPrimalOptimal_tailVec_expDesignRtdetNF_iff, hmax_iff]

end Papers.arxiv_2005_01136
