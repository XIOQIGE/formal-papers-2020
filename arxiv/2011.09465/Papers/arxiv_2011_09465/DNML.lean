module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Fukushima, Kenji Yamanishi,
   "Detecting Hierarchical Changes in Latent Variable Models", arXiv:2011.09465 (v1),
   https://arxiv.org/abs/2011.09465. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09465.ProblemSetting

/-!
# Decomposed Normalized Maximum Likelihood (DNML), SBM Code-Length, and MDL Test

This module formalizes Section 3.2 of Shintaro Fukushima and Kenji Yamanishi,
*Detecting Hierarchical Changes in Latent Variable Models* (`arXiv:2011.09465v1`), in Lean with
standard axioms:

- Decomposed normalized maximum likelihood (DNML) code-length
  $L_{\mathrm{DNML}}(x, z; M) = L_{\mathrm{NML}}(x \mid z; M) + L_{\mathrm{NML}}(z; M)$,
  conditional and latent parametric complexities $C_{X \mid z}(M)$, $C_Z(M)$,
  $C_{X \mid Z}(M) = \max_z C_{X \mid z}(M)$, and $C(M) = C_{X \mid Z}(M) C_Z(M)$,
  normalized NML/DNML distributions, Kraft normalization identities, and likelihood domination
  inequalities.
- Stochastic Block Model (SBM) block/link count statistics and the explicit SBM DNML code-length
  formula (`sbmBlockCount`, `sbmLinkCountPos`, `sbmLinkCountNeg`, `sbmLinkCountTotal`,
  `sbmCondNegLogMaxLikelihood`, `sbmLatentNegLogMaxLikelihood`, `sbmDnmlCodeLength`).
- DNML model selection (`dnmlModelEstimator`, `dnmlPairEstimator`), windowed sum DNML
  code-lengths (`windowSumDnmlCodeLength`), the combined MDL+DNML change statistic
  (`dnmlChangeStat`), the threshold MDL test (`mdlTest`), and a concrete non-vacuity witness
  (`binaryPointMassLVM`, `exists_nontrivial_latentVariableModel`).

## Main declarations

- `Papers.arxiv_2011_09465.LatentVariableModel.condParamComplexity`,
  `Papers.arxiv_2011_09465.LatentVariableModel.latentParamComplexity`,
  `Papers.arxiv_2011_09465.LatentVariableModel.maxCondParamComplexity`,
  `Papers.arxiv_2011_09465.LatentVariableModel.totalParamComplexity`: conditional, latent,
  worst-case conditional, and total parametric complexities.
- `Papers.arxiv_2011_09465.LatentVariableModel.condNmlCodeLength`,
  `Papers.arxiv_2011_09465.LatentVariableModel.latentNmlCodeLength`,
  `Papers.arxiv_2011_09465.LatentVariableModel.dnmlCodeLength`: conditional NML, latent NML, and
  DNML code-lengths.
- `Papers.arxiv_2011_09465.sbmDnmlCodeLength`: DNML code-length for the Stochastic Block Model.
- `Papers.arxiv_2011_09465.LatentVariableModel.dnmlModelEstimator`,
  `Papers.arxiv_2011_09465.dnmlChangeStat`, `Papers.arxiv_2011_09465.mdlTest`: DNML model
  estimator $\hat{M}_t$, MDL+DNML change statistic $\Phi_t$, and threshold test $\Phi_t > \epsilon$.

## Source correspondence

- `3_Information_Theoretic_Methods_for_Change_Detection.tex`:
  Definition 3.2 (`eq:def_dnml`, `eq:parametericcomplexity`), Example 3.1 (`eq:dnml_sbm`), and
  Equations (`eq:DMDLestimator`), (`eq:estimated_theta1_in_window`),
  (`eq:estimated_theta2_in_window`), (`eq:def_MDL+DNML`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2011_09465

/-! ### Section 3.2: DNML Code-Length, Parametric Complexities, SBM Formula, and MDL+DNML Test -/

section DNML

variable {X Z : Type*} [Fintype X] [Fintype Z] {M : Type*} {Θ₁ Θ₂ : M → Type*}

/-- Conditional parametric complexity
$C_{X \mid z}(m) = \sum_{x \in X} f(x \mid z; \hat{\theta}_1(x, z), m)$. -/
def LatentVariableModel.condParamComplexity (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) : ℝ :=
  ∑ x : X, L.condDist m (L.mleCond m x z) z x

/-- Unfolding formula for `LatentVariableModel.condParamComplexity`. -/
lemma LatentVariableModel.condParamComplexity_def (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) :
    L.condParamComplexity m z = ∑ x : X, L.condDist m (L.mleCond m x z) z x := rfl

/-- Latent parametric complexity $C_Z(m) = \sum_{z \in Z} f(z; \hat{\theta}_2(z), m)$. -/
def LatentVariableModel.latentParamComplexity (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) : ℝ :=
  ∑ z : Z, L.latentDist m (L.mleLatent m z) z

/-- Unfolding formula for `LatentVariableModel.latentParamComplexity`. -/
lemma LatentVariableModel.latentParamComplexity_def (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) : L.latentParamComplexity m = ∑ z : Z, L.latentDist m (L.mleLatent m z) z := rfl

/-- Worst-case conditional parametric complexity
$C_{X \mid Z}(m) = \max_{z \in Z} C_{X \mid z}(m)$. -/
noncomputable def LatentVariableModel.maxCondParamComplexity [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun z : Z ↦ L.condParamComplexity m z)

/-- Unfolding formula for `LatentVariableModel.maxCondParamComplexity`. -/
lemma LatentVariableModel.maxCondParamComplexity_def [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    L.maxCondParamComplexity m =
      Finset.univ.sup' Finset.univ_nonempty (fun z : Z ↦ L.condParamComplexity m z) := rfl

/-- Total decomposed parametric complexity $C(m) = C_{X \mid Z}(m) \cdot C_Z(m)$. -/
noncomputable def LatentVariableModel.totalParamComplexity [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) : ℝ :=
  L.maxCondParamComplexity m * L.latentParamComplexity m

/-- Unfolding formula for `LatentVariableModel.totalParamComplexity`. -/
lemma LatentVariableModel.totalParamComplexity_def [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    L.totalParamComplexity m = L.maxCondParamComplexity m * L.latentParamComplexity m := rfl

/-- For every $x \in X$, $f(x \mid z; \hat{\theta}_1(x, z), m) \le C_{X \mid z}(m)$. -/
lemma LatentVariableModel.mleCond_le_condParamComplexity (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (x : X) (z : Z) : L.condDist m (L.mleCond m x z) z x ≤ L.condParamComplexity m z :=
  Finset.single_le_sum (fun x' _ ↦ L.mleCond_nonneg m x' z) (Finset.mem_univ x)

/-- For every $z \in Z$, $f(z; \hat{\theta}_2(z), m) \le C_Z(m)$. -/
lemma LatentVariableModel.mleLatent_le_latentParamComplexity (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) : L.latentDist m (L.mleLatent m z) z ≤ L.latentParamComplexity m :=
  Finset.single_le_sum (fun z' _ ↦ L.mleLatent_nonneg m z') (Finset.mem_univ z)

/-- Whenever $\Theta_1(m)$ is nonempty, $1 \le C_{X \mid z}(m)$. -/
lemma LatentVariableModel.one_le_condParamComplexity_of_nonempty_param
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (hΘ₁ : Nonempty (Θ₁ m)) (z : Z) :
    1 ≤ L.condParamComplexity m z := by
  obtain ⟨θ₁⟩ := hΘ₁
  rw [← L.sum_condDist_eq_one m θ₁ z, condParamComplexity_def]
  exact Finset.sum_le_sum fun x _ ↦ L.le_mleCond m x z θ₁

/-- On a nonempty observation domain $X$, $1 \le C_{X \mid z}(m)$. -/
lemma LatentVariableModel.one_le_condParamComplexity [Nonempty X]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) : 1 ≤ L.condParamComplexity m z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact L.one_le_condParamComplexity_of_nonempty_param m ⟨L.mleCond m x₀ z⟩ z

/-- On a nonempty observation domain $X$, $0 < C_{X \mid z}(m)$. -/
lemma LatentVariableModel.condParamComplexity_pos [Nonempty X]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) : 0 < L.condParamComplexity m z :=
  lt_of_lt_of_le zero_lt_one (L.one_le_condParamComplexity m z)

/-- Given any $x \in X$, $0 < C_{X \mid z}(m)$. -/
lemma LatentVariableModel.condParamComplexity_pos_of_elem
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : X) (z : Z) : 0 < L.condParamComplexity m z :=
  lt_of_lt_of_le (L.mleCond_pos m x z) (L.mleCond_le_condParamComplexity m x z)

/-- On a nonempty observation domain $X$, $\log C_{X \mid z}(m) \ge 0$. -/
lemma LatentVariableModel.log_condParamComplexity_nonneg [Nonempty X]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    0 ≤ Real.log (L.condParamComplexity m z) :=
  Real.log_nonneg (L.one_le_condParamComplexity m z)

/-- Whenever $\Theta_2(m)$ is nonempty, $1 \le C_Z(m)$. -/
lemma LatentVariableModel.one_le_latentParamComplexity_of_nonempty_param
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (hΘ₂ : Nonempty (Θ₂ m)) :
    1 ≤ L.latentParamComplexity m := by
  obtain ⟨θ₂⟩ := hΘ₂
  rw [← L.sum_latentDist_eq_one m θ₂, latentParamComplexity_def]
  exact Finset.sum_le_sum fun z _ ↦ L.le_mleLatent m z θ₂

/-- On a nonempty latent domain $Z$, $1 \le C_Z(m)$. -/
lemma LatentVariableModel.one_le_latentParamComplexity [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) : 1 ≤ L.latentParamComplexity m := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  exact L.one_le_latentParamComplexity_of_nonempty_param m ⟨L.mleLatent m z₀⟩

/-- On a nonempty latent domain $Z$, $0 < C_Z(m)$. -/
lemma LatentVariableModel.latentParamComplexity_pos [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) : 0 < L.latentParamComplexity m :=
  lt_of_lt_of_le zero_lt_one (L.one_le_latentParamComplexity m)

/-- Given any $z \in Z$, $0 < C_Z(m)$. -/
lemma LatentVariableModel.latentParamComplexity_pos_of_elem
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) : 0 < L.latentParamComplexity m :=
  lt_of_lt_of_le (L.mleLatent_pos m z) (L.mleLatent_le_latentParamComplexity m z)

/-- On a nonempty latent domain $Z$, $\log C_Z(m) \ge 0$. -/
lemma LatentVariableModel.log_latentParamComplexity_nonneg [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    0 ≤ Real.log (L.latentParamComplexity m) :=
  Real.log_nonneg (L.one_le_latentParamComplexity m)

/-- Every $C_{X \mid z}(m)$ is bounded above by $C_{X \mid Z}(m) = \max_{z'} C_{X \mid z'}(m)$. -/
lemma LatentVariableModel.condParamComplexity_le_maxCondParamComplexity [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    L.condParamComplexity m z ≤ L.maxCondParamComplexity m :=
  Finset.le_sup' (fun z' : Z ↦ L.condParamComplexity m z') (Finset.mem_univ z)

/-- There exists $z \in Z$ attaining $C_{X \mid Z}(m) = C_{X \mid z}(m)$. -/
lemma LatentVariableModel.exists_condParamComplexity_eq_maxCondParamComplexity [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    ∃ z : Z, L.condParamComplexity m z = L.maxCondParamComplexity m := by
  obtain ⟨z, _, hz⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z' : Z ↦ L.condParamComplexity m z')
  exact ⟨z, hz.symm⟩

/-- On nonempty domains $X$ and $Z$, $1 \le C_{X \mid Z}(m)$. -/
lemma LatentVariableModel.one_le_maxCondParamComplexity [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) : 1 ≤ L.maxCondParamComplexity m := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  exact le_trans (L.one_le_condParamComplexity m z₀)
    (L.condParamComplexity_le_maxCondParamComplexity m z₀)

/-- On nonempty domains $X$ and $Z$, $0 < C_{X \mid Z}(m)$. -/
lemma LatentVariableModel.maxCondParamComplexity_pos [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) : 0 < L.maxCondParamComplexity m :=
  lt_of_lt_of_le zero_lt_one (L.one_le_maxCondParamComplexity m)

/-- On nonempty domains $X$ and $Z$, $\log C_{X \mid Z}(m) \ge 0$. -/
lemma LatentVariableModel.log_maxCondParamComplexity_nonneg [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    0 ≤ Real.log (L.maxCondParamComplexity m) :=
  Real.log_nonneg (L.one_le_maxCondParamComplexity m)

/-- For every $z \in Z$, $C_{X \mid z}(m) C_Z(m) \le C(m) = C_{X \mid Z}(m) C_Z(m)$. -/
lemma LatentVariableModel.condParamComplexity_mul_latentParamComplexity_le_totalParamComplexity
    [Nonempty Z] (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    L.condParamComplexity m z * L.latentParamComplexity m ≤ L.totalParamComplexity m :=
  mul_le_mul_of_nonneg_right (L.condParamComplexity_le_maxCondParamComplexity m z)
    (le_of_lt (L.latentParamComplexity_pos m))

/-- On nonempty domains $X$ and $Z$, $1 \le C(m) = C_{X \mid Z}(m) C_Z(m)$. -/
lemma LatentVariableModel.one_le_totalParamComplexity [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) : 1 ≤ L.totalParamComplexity m := by
  rw [totalParamComplexity_def]
  exact one_le_mul_of_one_le_of_one_le (L.one_le_maxCondParamComplexity m)
    (L.one_le_latentParamComplexity m)

/-- On nonempty domains $X$ and $Z$, $0 < C(m) = C_{X \mid Z}(m) C_Z(m)$. -/
lemma LatentVariableModel.totalParamComplexity_pos [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) : 0 < L.totalParamComplexity m :=
  lt_of_lt_of_le zero_lt_one (L.one_le_totalParamComplexity m)

/-- On nonempty domains $X$ and $Z$, $\log C(m) \ge 0$. -/
lemma LatentVariableModel.log_totalParamComplexity_nonneg [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) : 0 ≤ Real.log (L.totalParamComplexity m) :=
  Real.log_nonneg (L.one_le_totalParamComplexity m)

/-- Logarithmic decomposition $\log C(m) = \log C_{X \mid Z}(m) + \log C_Z(m)$. -/
lemma LatentVariableModel.log_totalParamComplexity [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    Real.log (L.totalParamComplexity m) =
      Real.log (L.maxCondParamComplexity m) + Real.log (L.latentParamComplexity m) := by
  rw [totalParamComplexity_def,
    Real.log_mul (ne_of_gt (L.maxCondParamComplexity_pos m))
      (ne_of_gt (L.latentParamComplexity_pos m))]

/-- Conditional NML code-length
$L_{\mathrm{NML}}(x \mid z; m) = -\log f(x \mid z; \hat{\theta}_1(x, z), m)
  + \log C_{X \mid z}(m)$. -/
noncomputable def LatentVariableModel.condNmlCodeLength (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (x : X) (z : Z) : ℝ :=
  -Real.log (L.condDist m (L.mleCond m x z) z x) + Real.log (L.condParamComplexity m z)

/-- Unfolding formula for `LatentVariableModel.condNmlCodeLength`. -/
lemma LatentVariableModel.condNmlCodeLength_def (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (x : X) (z : Z) :
    L.condNmlCodeLength m x z =
      -Real.log (L.condDist m (L.mleCond m x z) z x) + Real.log (L.condParamComplexity m z) := rfl

/-- Latent NML code-length
$L_{\mathrm{NML}}(z; m) = -\log f(z; \hat{\theta}_2(z), m) + \log C_Z(m)$. -/
noncomputable def LatentVariableModel.latentNmlCodeLength (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) : ℝ :=
  -Real.log (L.latentDist m (L.mleLatent m z) z) + Real.log (L.latentParamComplexity m)

/-- Unfolding formula for `LatentVariableModel.latentNmlCodeLength`. -/
lemma LatentVariableModel.latentNmlCodeLength_def (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) :
    L.latentNmlCodeLength m z =
      -Real.log (L.latentDist m (L.mleLatent m z) z) + Real.log (L.latentParamComplexity m) := rfl

/-- Decomposed normalized maximum likelihood (DNML) code-length
$L_{\mathrm{DNML}}(x, z; m) = L_{\mathrm{NML}}(x \mid z; m) + L_{\mathrm{NML}}(z; m)$. -/
noncomputable def LatentVariableModel.dnmlCodeLength (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (x : X) (z : Z) : ℝ :=
  L.condNmlCodeLength m x z + L.latentNmlCodeLength m z

/-- Unfolding formula for `LatentVariableModel.dnmlCodeLength`. -/
lemma LatentVariableModel.dnmlCodeLength_def (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (x : X) (z : Z) :
    L.dnmlCodeLength m x z = L.condNmlCodeLength m x z + L.latentNmlCodeLength m z := rfl

/-- Normalized conditional NML distribution
$p_{\mathrm{NML}}(x \mid z; m) = f(x \mid z; \hat{\theta}_1(x, z), m) / C_{X \mid z}(m)$. -/
noncomputable def LatentVariableModel.condNmlDist (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) (x : X) : ℝ :=
  L.condDist m (L.mleCond m x z) z x / L.condParamComplexity m z

/-- Unfolding formula for `LatentVariableModel.condNmlDist`. -/
lemma LatentVariableModel.condNmlDist_def (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) :
    L.condNmlDist m z =
      fun x : X ↦ L.condDist m (L.mleCond m x z) z x / L.condParamComplexity m z := rfl

/-- Pointwise evaluation of `LatentVariableModel.condNmlDist`. -/
@[simp, grind =]
lemma LatentVariableModel.condNmlDist_apply (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) (x : X) :
    L.condNmlDist m z x = L.condDist m (L.mleCond m x z) z x / L.condParamComplexity m z := rfl

/-- Normalized latent NML distribution
$p_{\mathrm{NML}}(z; m) = f(z; \hat{\theta}_2(z), m) / C_Z(m)$. -/
noncomputable def LatentVariableModel.latentNmlDist (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) : ℝ :=
  L.latentDist m (L.mleLatent m z) z / L.latentParamComplexity m

/-- Unfolding formula for `LatentVariableModel.latentNmlDist`. -/
lemma LatentVariableModel.latentNmlDist_def (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    L.latentNmlDist m =
      fun z : Z ↦ L.latentDist m (L.mleLatent m z) z / L.latentParamComplexity m := rfl

/-- Pointwise evaluation of `LatentVariableModel.latentNmlDist`. -/
@[simp, grind =]
lemma LatentVariableModel.latentNmlDist_apply (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) :
    L.latentNmlDist m z = L.latentDist m (L.mleLatent m z) z / L.latentParamComplexity m := rfl

/-- Normalized joint DNML distribution
$p_{\mathrm{DNML}}(x, z; m) = p_{\mathrm{NML}}(x \mid z; m) \, p_{\mathrm{NML}}(z; m)$. -/
noncomputable def LatentVariableModel.dnmlDist (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (xz : X × Z) : ℝ :=
  L.condNmlDist m xz.2 xz.1 * L.latentNmlDist m xz.2

/-- Unfolding formula for `LatentVariableModel.dnmlDist`. -/
lemma LatentVariableModel.dnmlDist_def (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    L.dnmlDist m = fun xz : X × Z ↦ L.condNmlDist m xz.2 xz.1 * L.latentNmlDist m xz.2 := rfl

/-- Pointwise evaluation of `LatentVariableModel.dnmlDist`. -/
@[simp, grind =]
lemma LatentVariableModel.dnmlDist_apply (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (xz : X × Z) :
    L.dnmlDist m xz = L.condNmlDist m xz.2 xz.1 * L.latentNmlDist m xz.2 := rfl

/-- Pointwise evaluation of `LatentVariableModel.dnmlDist` on $(x, z)$. -/
@[simp, grind =]
lemma LatentVariableModel.dnmlDist_mk (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (x : X) (z : Z) :
    L.dnmlDist m (x, z) = L.condNmlDist m z x * L.latentNmlDist m z := rfl

/-- Every coordinate of `condNmlDist` is strictly positive. -/
lemma LatentVariableModel.condNmlDist_pos (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) (x : X) : 0 < L.condNmlDist m z x :=
  div_pos (L.mleCond_pos m x z) (L.condParamComplexity_pos_of_elem m x z)

/-- Every coordinate of `condNmlDist` is nonnegative. -/
lemma LatentVariableModel.condNmlDist_nonneg (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) (x : X) : 0 ≤ L.condNmlDist m z x :=
  le_of_lt (L.condNmlDist_pos m z x)

/-- Every coordinate of `condNmlDist` is at most $1$. -/
lemma LatentVariableModel.condNmlDist_le_one (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) (x : X) : L.condNmlDist m z x ≤ 1 :=
  (div_le_one (L.condParamComplexity_pos_of_elem m x z)).mpr
    (L.mleCond_le_condParamComplexity m x z)

/-- On a nonempty observation domain $X$, `condNmlDist m z` sums to $1$ over $X$. -/
lemma LatentVariableModel.sum_condNmlDist_eq_one [Nonempty X]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    ∑ x : X, L.condNmlDist m z x = 1 := by
  simp only [condNmlDist_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (L.condParamComplexity_pos m z))

/-- On a nonempty observation domain $X$, `condNmlDist m z` is a probability distribution on $X$. -/
lemma LatentVariableModel.isProbDist_condNmlDist [Nonempty X]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    ProbabilityTheory.IsProbDist (L.condNmlDist m z) :=
  ⟨L.condNmlDist_nonneg m z, L.sum_condNmlDist_eq_one m z⟩

/-- Every coordinate of `latentNmlDist` is strictly positive. -/
lemma LatentVariableModel.latentNmlDist_pos (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) : 0 < L.latentNmlDist m z :=
  div_pos (L.mleLatent_pos m z) (L.latentParamComplexity_pos_of_elem m z)

/-- Every coordinate of `latentNmlDist` is nonnegative. -/
lemma LatentVariableModel.latentNmlDist_nonneg (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) : 0 ≤ L.latentNmlDist m z :=
  le_of_lt (L.latentNmlDist_pos m z)

/-- Every coordinate of `latentNmlDist` is at most $1$. -/
lemma LatentVariableModel.latentNmlDist_le_one (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) : L.latentNmlDist m z ≤ 1 :=
  (div_le_one (L.latentParamComplexity_pos_of_elem m z)).mpr
    (L.mleLatent_le_latentParamComplexity m z)

/-- On a nonempty latent domain $Z$, `latentNmlDist m` sums to $1$ over $Z$. -/
lemma LatentVariableModel.sum_latentNmlDist_eq_one [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    ∑ z : Z, L.latentNmlDist m z = 1 := by
  simp only [latentNmlDist_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (L.latentParamComplexity_pos m))

/-- On a nonempty latent domain $Z$, `latentNmlDist m` is a probability distribution on $Z$. -/
lemma LatentVariableModel.isProbDist_latentNmlDist [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    ProbabilityTheory.IsProbDist (L.latentNmlDist m) :=
  ⟨L.latentNmlDist_nonneg m, L.sum_latentNmlDist_eq_one m⟩

/-- Every coordinate of `dnmlDist` is strictly positive. -/
lemma LatentVariableModel.dnmlDist_pos (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (xz : X × Z) : 0 < L.dnmlDist m xz :=
  mul_pos (L.condNmlDist_pos m xz.2 xz.1) (L.latentNmlDist_pos m xz.2)

/-- Every coordinate of `dnmlDist` is nonnegative. -/
lemma LatentVariableModel.dnmlDist_nonneg (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (xz : X × Z) : 0 ≤ L.dnmlDist m xz :=
  le_of_lt (L.dnmlDist_pos m xz)

/-- Marginalizing `dnmlDist` over $x \in X$ recovers `latentNmlDist`. -/
lemma LatentVariableModel.sum_dnmlDist_fst_eq_latentNmlDist [Nonempty X]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    ∑ x : X, L.dnmlDist m (x, z) = L.latentNmlDist m z := by
  simp only [dnmlDist_mk, ← Finset.sum_mul, L.sum_condNmlDist_eq_one, one_mul]

/-- On nonempty domains $X$ and $Z$, `dnmlDist m` sums to $1$ over $X \times Z$. -/
lemma LatentVariableModel.sum_dnmlDist_eq_one [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    ∑ xz : X × Z, L.dnmlDist m xz = 1 := by
  rw [Fintype.sum_prod_type_right]
  simp only [L.sum_dnmlDist_fst_eq_latentNmlDist, L.sum_latentNmlDist_eq_one]

/-- On nonempty domains $X$ and $Z$, `dnmlDist m` is a probability distribution on $X \times Z$. -/
lemma LatentVariableModel.isProbDist_dnmlDist [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    ProbabilityTheory.IsProbDist (L.dnmlDist m) :=
  ⟨L.dnmlDist_nonneg m, L.sum_dnmlDist_eq_one m⟩

/-- The conditional NML code-length equals $-\log p_{\mathrm{NML}}(x \mid z; m)$. -/
lemma LatentVariableModel.condNmlCodeLength_eq_neg_log_condNmlDist
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : X) (z : Z) :
    L.condNmlCodeLength m x z = -Real.log (L.condNmlDist m z x) := by
  rw [condNmlCodeLength_def, condNmlDist_apply,
    Real.log_div (L.mleCond_ne_zero m x z) (ne_of_gt (L.condParamComplexity_pos_of_elem m x z))]
  ring

/-- The latent NML code-length equals $-\log p_{\mathrm{NML}}(z; m)$. -/
lemma LatentVariableModel.latentNmlCodeLength_eq_neg_log_latentNmlDist
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    L.latentNmlCodeLength m z = -Real.log (L.latentNmlDist m z) := by
  rw [latentNmlCodeLength_def, latentNmlDist_apply,
    Real.log_div (L.mleLatent_ne_zero m z) (ne_of_gt (L.latentParamComplexity_pos_of_elem m z))]
  ring

/-- The DNML code-length equals $-\log p_{\mathrm{DNML}}(x, z; m)$. -/
lemma LatentVariableModel.dnmlCodeLength_eq_neg_log_dnmlDist
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : X) (z : Z) :
    L.dnmlCodeLength m x z = -Real.log (L.dnmlDist m (x, z)) := by
  rw [dnmlCodeLength_def, L.condNmlCodeLength_eq_neg_log_condNmlDist,
    L.latentNmlCodeLength_eq_neg_log_latentNmlDist, dnmlDist_mk,
    Real.log_mul (ne_of_gt (L.condNmlDist_pos m z x)) (ne_of_gt (L.latentNmlDist_pos m z))]
  ring

/-- Every conditional NML code-length $L_{\mathrm{NML}}(x \mid z; m)$ is nonnegative. -/
lemma LatentVariableModel.condNmlCodeLength_nonneg
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : X) (z : Z) :
    0 ≤ L.condNmlCodeLength m x z := by
  rw [L.condNmlCodeLength_eq_neg_log_condNmlDist, neg_nonneg]
  exact Real.log_nonpos (L.condNmlDist_nonneg m z x) (L.condNmlDist_le_one m z x)

/-- Every latent NML code-length $L_{\mathrm{NML}}(z; m)$ is nonnegative. -/
lemma LatentVariableModel.latentNmlCodeLength_nonneg
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    0 ≤ L.latentNmlCodeLength m z := by
  rw [L.latentNmlCodeLength_eq_neg_log_latentNmlDist, neg_nonneg]
  exact Real.log_nonpos (L.latentNmlDist_nonneg m z) (L.latentNmlDist_le_one m z)

/-- Every DNML code-length $L_{\mathrm{DNML}}(x, z; m)$ is nonnegative. -/
lemma LatentVariableModel.dnmlCodeLength_nonneg
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : X) (z : Z) :
    0 ≤ L.dnmlCodeLength m x z :=
  add_nonneg (L.condNmlCodeLength_nonneg m x z) (L.latentNmlCodeLength_nonneg m z)

/-- Exact exponential identity
$\exp(-L_{\mathrm{NML}}(x \mid z; m)) = p_{\mathrm{NML}}(x \mid z; m)$. -/
@[simp, grind =]
lemma LatentVariableModel.exp_neg_condNmlCodeLength_eq
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : X) (z : Z) :
    Real.exp (-L.condNmlCodeLength m x z) = L.condNmlDist m z x := by
  rw [L.condNmlCodeLength_eq_neg_log_condNmlDist, neg_neg,
    Real.exp_log (L.condNmlDist_pos m z x)]

/-- Inequality form $\exp(-L_{\mathrm{NML}}(x \mid z; m)) \le p_{\mathrm{NML}}(x \mid z; m)$. -/
lemma LatentVariableModel.exp_neg_condNmlCodeLength_le
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : X) (z : Z) :
    Real.exp (-L.condNmlCodeLength m x z) ≤ L.condNmlDist m z x :=
  le_of_eq (L.exp_neg_condNmlCodeLength_eq m x z)

/-- Exact exponential identity $\exp(-L_{\mathrm{NML}}(z; m)) = p_{\mathrm{NML}}(z; m)$. -/
@[simp, grind =]
lemma LatentVariableModel.exp_neg_latentNmlCodeLength_eq
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    Real.exp (-L.latentNmlCodeLength m z) = L.latentNmlDist m z := by
  rw [L.latentNmlCodeLength_eq_neg_log_latentNmlDist, neg_neg,
    Real.exp_log (L.latentNmlDist_pos m z)]

/-- Inequality form $\exp(-L_{\mathrm{NML}}(z; m)) \le p_{\mathrm{NML}}(z; m)$. -/
lemma LatentVariableModel.exp_neg_latentNmlCodeLength_le
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    Real.exp (-L.latentNmlCodeLength m z) ≤ L.latentNmlDist m z :=
  le_of_eq (L.exp_neg_latentNmlCodeLength_eq m z)

/-- Exact exponential identity $\exp(-L_{\mathrm{DNML}}(x, z; m)) = p_{\mathrm{DNML}}(x, z; m)$. -/
@[simp, grind =]
lemma LatentVariableModel.exp_neg_dnmlCodeLength_eq
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : X) (z : Z) :
    Real.exp (-L.dnmlCodeLength m x z) = L.dnmlDist m (x, z) := by
  rw [L.dnmlCodeLength_eq_neg_log_dnmlDist, neg_neg,
    Real.exp_log (L.dnmlDist_pos m (x, z))]

/-- Inequality form $\exp(-L_{\mathrm{DNML}}(x, z; m)) \le p_{\mathrm{DNML}}(x, z; m)$. -/
lemma LatentVariableModel.exp_neg_dnmlCodeLength_le
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : X) (z : Z) :
    Real.exp (-L.dnmlCodeLength m x z) ≤ L.dnmlDist m (x, z) :=
  le_of_eq (L.exp_neg_dnmlCodeLength_eq m x z)

/-- Multiplicative factorization of $\exp(-L_{\mathrm{DNML}}(x, z; m))$. -/
lemma LatentVariableModel.exp_neg_dnmlCodeLength_eq_mul
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : X) (z : Z) :
    Real.exp (-L.dnmlCodeLength m x z) =
      Real.exp (-L.condNmlCodeLength m x z) * Real.exp (-L.latentNmlCodeLength m z) := by
  rw [dnmlCodeLength_def, neg_add, Real.exp_add]

/-- On a nonempty observation domain $X$,
$\sum_{x \in X} \exp(-L_{\mathrm{NML}}(x \mid z; m)) = 1$. -/
lemma LatentVariableModel.sum_exp_neg_condNmlCodeLength_eq_one [Nonempty X]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    ∑ x : X, Real.exp (-L.condNmlCodeLength m x z) = 1 := by
  simp only [L.exp_neg_condNmlCodeLength_eq, L.sum_condNmlDist_eq_one]

/-- For every finite observation domain $X$,
$\sum_{x \in X} \exp(-L_{\mathrm{NML}}(x \mid z; m)) \le 1$. -/
lemma LatentVariableModel.sum_exp_neg_condNmlCodeLength_le_one
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    ∑ x : X, Real.exp (-L.condNmlCodeLength m x z) ≤ 1 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  · exact le_of_eq (L.sum_exp_neg_condNmlCodeLength_eq_one m z)

/-- On a nonempty latent domain $Z$, $\sum_{z \in Z} \exp(-L_{\mathrm{NML}}(z; m)) = 1$. -/
lemma LatentVariableModel.sum_exp_neg_latentNmlCodeLength_eq_one [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    ∑ z : Z, Real.exp (-L.latentNmlCodeLength m z) = 1 := by
  simp only [L.exp_neg_latentNmlCodeLength_eq, L.sum_latentNmlDist_eq_one]

/-- For every finite latent domain $Z$, $\sum_{z \in Z} \exp(-L_{\mathrm{NML}}(z; m)) \le 1$. -/
lemma LatentVariableModel.sum_exp_neg_latentNmlCodeLength_le_one
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    ∑ z : Z, Real.exp (-L.latentNmlCodeLength m z) ≤ 1 := by
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · simp
  · exact le_of_eq (L.sum_exp_neg_latentNmlCodeLength_eq_one m)

/-- Summing $\exp(-L_{\mathrm{DNML}}(x, z; m))$ over $x \in X$ on a nonempty domain $X$ yields
$\exp(-L_{\mathrm{NML}}(z; m))$. -/
lemma LatentVariableModel.sum_exp_neg_dnmlCodeLength_fst_eq [Nonempty X]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    ∑ x : X, Real.exp (-L.dnmlCodeLength m x z) = Real.exp (-L.latentNmlCodeLength m z) := by
  simp only [L.exp_neg_dnmlCodeLength_eq_mul, ← Finset.sum_mul,
    L.sum_exp_neg_condNmlCodeLength_eq_one, one_mul]

/-- On nonempty domains $X$ and $Z$,
$\sum_{x \in X} \sum_{z \in Z} \exp(-L_{\mathrm{DNML}}(x, z; m)) = 1$. -/
lemma LatentVariableModel.sum_exp_neg_dnmlCodeLength_eq_one [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    ∑ x : X, ∑ z : Z, Real.exp (-L.dnmlCodeLength m x z) = 1 := by
  rw [Finset.sum_comm]
  simp only [L.sum_exp_neg_dnmlCodeLength_fst_eq, L.sum_exp_neg_latentNmlCodeLength_eq_one]

/-- On any finite domains $X$ and $Z$,
$\sum_{x \in X} \sum_{z \in Z} \exp(-L_{\mathrm{DNML}}(x, z; m)) \le 1$. -/
lemma LatentVariableModel.sum_exp_neg_dnmlCodeLength_le_one
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    ∑ x : X, ∑ z : Z, Real.exp (-L.dnmlCodeLength m x z) ≤ 1 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  · rcases isEmpty_or_nonempty Z with hZ | hZ
    · simp
    · exact le_of_eq (L.sum_exp_neg_dnmlCodeLength_eq_one m)

/-- On nonempty domains $X$ and $Z$,
$\sum_{(x, z) \in X \times Z} \exp(-L_{\mathrm{DNML}}(x, z; m)) = 1$. -/
lemma LatentVariableModel.sum_prod_exp_neg_dnmlCodeLength_eq_one [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    ∑ xz : X × Z, Real.exp (-L.dnmlCodeLength m xz.1 xz.2) = 1 := by
  simp only [L.exp_neg_dnmlCodeLength_eq, L.sum_dnmlDist_eq_one]

/-- The conditional NML code-length satisfies Kraft's inequality `IsKraftCodeLength`. -/
lemma LatentVariableModel.isKraftCodeLength_condNmlCodeLength
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    IsKraftCodeLength (fun x : X ↦ L.condNmlCodeLength m x z) :=
  ⟨fun x ↦ L.condNmlCodeLength_nonneg m x z, L.sum_exp_neg_condNmlCodeLength_le_one m z⟩

/-- The latent NML code-length satisfies Kraft's inequality `IsKraftCodeLength`. -/
lemma LatentVariableModel.isKraftCodeLength_latentNmlCodeLength
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    IsKraftCodeLength (fun z : Z ↦ L.latentNmlCodeLength m z) :=
  ⟨fun z ↦ L.latentNmlCodeLength_nonneg m z, L.sum_exp_neg_latentNmlCodeLength_le_one m⟩

/-- The joint DNML code-length satisfies Kraft's inequality `IsKraftCodeLength` on $X \times Z$. -/
lemma LatentVariableModel.isKraftCodeLength_dnmlCodeLength
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) :
    IsKraftCodeLength (fun xz : X × Z ↦ L.dnmlCodeLength m xz.1 xz.2) := by
  refine ⟨fun xz ↦ L.dnmlCodeLength_nonneg m xz.1 xz.2, ?_⟩
  rw [Fintype.sum_prod_type]
  exact L.sum_exp_neg_dnmlCodeLength_le_one m

/-- Exact representation
$f(x \mid z; \hat{\theta}_1(x, z), m) = C_{X \mid z}(m) \exp(-L_{\mathrm{NML}}(x \mid z; m))$. -/
lemma LatentVariableModel.mleCond_eq_condParamComplexity_mul_exp_neg
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : X) (z : Z) :
    L.condDist m (L.mleCond m x z) z x =
      L.condParamComplexity m z * Real.exp (-L.condNmlCodeLength m x z) := by
  rw [L.exp_neg_condNmlCodeLength_eq, condNmlDist_apply,
    mul_div_cancel₀ _ (ne_of_gt (L.condParamComplexity_pos_of_elem m x z))]

/-- For every conditional parameter $\theta_1 \in \Theta_1(m)$,
$f(x \mid z; \theta_1, m) \le C_{X \mid z}(m) \exp(-L_{\mathrm{NML}}(x \mid z; m))$. -/
lemma LatentVariableModel.condDist_le_condParamComplexity_mul_exp_neg
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (x : X) (z : Z) :
    L.condDist m θ₁ z x ≤
      L.condParamComplexity m z * Real.exp (-L.condNmlCodeLength m x z) := by
  rw [← L.mleCond_eq_condParamComplexity_mul_exp_neg]
  exact L.le_mleCond m x z θ₁

/-- For every conditional parameter $\theta_1 \in \Theta_1(m)$,
$f(x \mid z; \theta_1, m) \le C_{X \mid Z}(m) \exp(-L_{\mathrm{NML}}(x \mid z; m))$. -/
lemma LatentVariableModel.condDist_le_maxCondParamComplexity_mul_exp_neg [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (x : X) (z : Z) :
    L.condDist m θ₁ z x ≤
      L.maxCondParamComplexity m * Real.exp (-L.condNmlCodeLength m x z) := by
  refine le_trans (L.condDist_le_condParamComplexity_mul_exp_neg m θ₁ x z) ?_
  exact mul_le_mul_of_nonneg_right (L.condParamComplexity_le_maxCondParamComplexity m z)
    (le_of_lt (Real.exp_pos _))

/-- Exact representation
$f(z; \hat{\theta}_2(z), m) = C_Z(m) \exp(-L_{\mathrm{NML}}(z; m))$. -/
lemma LatentVariableModel.mleLatent_eq_latentParamComplexity_mul_exp_neg
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (z : Z) :
    L.latentDist m (L.mleLatent m z) z =
      L.latentParamComplexity m * Real.exp (-L.latentNmlCodeLength m z) := by
  rw [L.exp_neg_latentNmlCodeLength_eq, latentNmlDist_apply,
    mul_div_cancel₀ _ (ne_of_gt (L.latentParamComplexity_pos_of_elem m z))]

/-- For every latent parameter $\theta_2 \in \Theta_2(m)$,
$f(z; \theta_2, m) \le C_Z(m) \exp(-L_{\mathrm{NML}}(z; m))$. -/
lemma LatentVariableModel.latentDist_le_latentParamComplexity_mul_exp_neg
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₂ : Θ₂ m) (z : Z) :
    L.latentDist m θ₂ z ≤
      L.latentParamComplexity m * Real.exp (-L.latentNmlCodeLength m z) := by
  rw [← L.mleLatent_eq_latentParamComplexity_mul_exp_neg]
  exact L.le_mleLatent m z θ₂

/-- For every parameter pair $(\theta_1, \theta_2)$,
$f(x, z; \theta_1, \theta_2, m) \le C_{X \mid z}(m) C_Z(m) \exp(-L_{\mathrm{DNML}}(x, z; m))$. -/
lemma LatentVariableModel.jointDist_le_condParamComplexity_mul_latentParamComplexity_mul_exp_neg
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (x : X) (z : Z) :
    L.jointDist m θ₁ θ₂ (x, z) ≤
      (L.condParamComplexity m z * L.latentParamComplexity m) *
        Real.exp (-L.dnmlCodeLength m x z) := by
  rw [jointDist_mk, L.exp_neg_dnmlCodeLength_eq_mul,
    show (L.condParamComplexity m z * L.latentParamComplexity m) *
        (Real.exp (-L.condNmlCodeLength m x z) * Real.exp (-L.latentNmlCodeLength m z)) =
      (L.condParamComplexity m z * Real.exp (-L.condNmlCodeLength m x z)) *
        (L.latentParamComplexity m * Real.exp (-L.latentNmlCodeLength m z)) by ring]
  exact mul_le_mul (L.condDist_le_condParamComplexity_mul_exp_neg m θ₁ x z)
    (L.latentDist_le_latentParamComplexity_mul_exp_neg m θ₂ z)
    (L.latentDist_nonneg m θ₂ z)
    (mul_nonneg (le_of_lt (L.condParamComplexity_pos_of_elem m x z)) (le_of_lt (Real.exp_pos _)))

/-- For every parameter pair $(\theta_1, \theta_2)$,
$f(x, z; \theta_1, \theta_2, m) \le C(m) \exp(-L_{\mathrm{DNML}}(x, z; m))$. -/
lemma LatentVariableModel.jointDist_le_totalParamComplexity_mul_exp_neg [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (x : X) (z : Z) :
    L.jointDist m θ₁ θ₂ (x, z) ≤
      L.totalParamComplexity m * Real.exp (-L.dnmlCodeLength m x z) := by
  refine le_trans
    (L.jointDist_le_condParamComplexity_mul_latentParamComplexity_mul_exp_neg m θ₁ θ₂ x z) ?_
  exact mul_le_mul_of_nonneg_right
    (L.condParamComplexity_mul_latentParamComplexity_le_totalParamComplexity m z)
    (le_of_lt (Real.exp_pos _))

/-- Logarithmic optimality of conditional NML: whenever $f(x \mid z; \theta_1, m) > 0$,
$L_{\mathrm{NML}}(x \mid z; m) - \log C_{X \mid z}(m) \le -\log f(x \mid z; \theta_1, m)$. -/
lemma LatentVariableModel.condNmlCodeLength_sub_log_le_neg_log
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (x : X) (z : Z)
    (hpos : 0 < L.condDist m θ₁ z x) :
    L.condNmlCodeLength m x z - Real.log (L.condParamComplexity m z) ≤
      -Real.log (L.condDist m θ₁ z x) := by
  rw [condNmlCodeLength_def, add_sub_cancel_right, neg_le_neg_iff]
  exact (Real.log_le_log_iff hpos (L.mleCond_pos m x z)).mpr (L.le_mleCond m x z θ₁)

/-- Logarithmic optimality of latent NML: whenever $f(z; \theta_2, m) > 0$,
$L_{\mathrm{NML}}(z; m) - \log C_Z(m) \le -\log f(z; \theta_2, m)$. -/
lemma LatentVariableModel.latentNmlCodeLength_sub_log_le_neg_log
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₂ : Θ₂ m) (z : Z)
    (hpos : 0 < L.latentDist m θ₂ z) :
    L.latentNmlCodeLength m z - Real.log (L.latentParamComplexity m) ≤
      -Real.log (L.latentDist m θ₂ z) := by
  rw [latentNmlCodeLength_def, add_sub_cancel_right, neg_le_neg_iff]
  exact (Real.log_le_log_iff hpos (L.mleLatent_pos m z)).mpr (L.le_mleLatent m z θ₂)

end DNML

/-! ### Example 3.1: DNML Code-Length for the Stochastic Block Model (SBM) -/

section StochasticBlockModel

variable {n K : ℕ}

/-- Number of vertices $n_k = |\{i \in \mathrm{Fin}\,n \mid z(i) = k\}|$ assigned to block $k$. -/
def sbmBlockCount (z : Fin n → Fin K) (k : Fin K) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ z i = k)).card

/-- Unfolding formula for `sbmBlockCount`. -/
lemma sbmBlockCount_def (z : Fin n → Fin K) (k : Fin K) :
    sbmBlockCount z k = (Finset.univ.filter (fun i : Fin n ↦ z i = k)).card := rfl

/-- Number of present links $n_{k_1 k_2}^+$ between block $k_1$ and block $k_2$. -/
def sbmLinkCountPos (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) (k₁ k₂ : Fin K) : ℕ :=
  (Finset.univ.filter
    (fun p : Fin n × Fin n ↦ z p.1 = k₁ ∧ z p.2 = k₂ ∧ x p = true)).card

/-- Unfolding formula for `sbmLinkCountPos`. -/
lemma sbmLinkCountPos_def (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) (k₁ k₂ : Fin K) :
    sbmLinkCountPos x z k₁ k₂ =
      (Finset.univ.filter
        (fun p : Fin n × Fin n ↦ z p.1 = k₁ ∧ z p.2 = k₂ ∧ x p = true)).card := rfl

/-- Number of absent links (no-links) $n_{k_1 k_2}^-$ between block $k_1$ and block $k_2$. -/
def sbmLinkCountNeg (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) (k₁ k₂ : Fin K) : ℕ :=
  (Finset.univ.filter
    (fun p : Fin n × Fin n ↦ z p.1 = k₁ ∧ z p.2 = k₂ ∧ x p = false)).card

/-- Unfolding formula for `sbmLinkCountNeg`. -/
lemma sbmLinkCountNeg_def (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) (k₁ k₂ : Fin K) :
    sbmLinkCountNeg x z k₁ k₂ =
      (Finset.univ.filter
        (fun p : Fin n × Fin n ↦ z p.1 = k₁ ∧ z p.2 = k₂ ∧ x p = false)).card := rfl

/-- Total number of directed vertex pairs $n_{k_1 k_2} = n_{k_1 k_2}^+ + n_{k_1 k_2}^-$ in block
pair $(k_1, k_2)$. -/
def sbmLinkCountTotal (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) (k₁ k₂ : Fin K) : ℕ :=
  sbmLinkCountPos x z k₁ k₂ + sbmLinkCountNeg x z k₁ k₂

/-- Unfolding formula for `sbmLinkCountTotal`. -/
lemma sbmLinkCountTotal_def (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) (k₁ k₂ : Fin K) :
    sbmLinkCountTotal x z k₁ k₂ = sbmLinkCountPos x z k₁ k₂ + sbmLinkCountNeg x z k₁ k₂ := rfl

/-- Each block count $n_k$ is at most the total number of vertices $n$. -/
lemma sbmBlockCount_le (z : Fin n → Fin K) (k : Fin K) : sbmBlockCount z k ≤ n := by
  simpa [sbmBlockCount_def] using
    Finset.card_le_univ (Finset.univ.filter (fun i : Fin n ↦ z i = k))

/-- The block counts $n_k$ sum to $n$: $\sum_{k \in \mathrm{Fin}\,K} n_k = n$. -/
@[simp]
lemma sum_sbmBlockCount (z : Fin n → Fin K) : ∑ k : Fin K, sbmBlockCount z k = n := by
  simp only [sbmBlockCount_def]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := z) (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin K)))
    (fun i _ ↦ Finset.mem_univ (z i))
  simpa using h.symm

/-- The present-link count $n_{k_1 k_2}^+$ is at most $n_{k_1 k_2}$. -/
lemma sbmLinkCountPos_le_total (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) (k₁ k₂ : Fin K) :
    sbmLinkCountPos x z k₁ k₂ ≤ sbmLinkCountTotal x z k₁ k₂ :=
  Nat.le_add_right _ _

/-- The no-link count $n_{k_1 k_2}^-$ is at most $n_{k_1 k_2}$. -/
lemma sbmLinkCountNeg_le_total (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) (k₁ k₂ : Fin K) :
    sbmLinkCountNeg x z k₁ k₂ ≤ sbmLinkCountTotal x z k₁ k₂ :=
  Nat.le_add_left _ _

/-- The total pair count $n_{k_1 k_2}$ equals the product $n_{k_1} n_{k_2}$ of block counts. -/
lemma sbmLinkCountTotal_eq_mul (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) (k₁ k₂ : Fin K) :
    sbmLinkCountTotal x z k₁ k₂ = sbmBlockCount z k₁ * sbmBlockCount z k₂ := by
  rw [sbmLinkCountTotal_def, sbmLinkCountPos_def, sbmLinkCountNeg_def,
    ← Finset.card_union_of_disjoint]
  · have hunion :
        (Finset.univ.filter
            (fun p : Fin n × Fin n ↦ z p.1 = k₁ ∧ z p.2 = k₂ ∧ x p = true) ∪
          Finset.univ.filter
            (fun p : Fin n × Fin n ↦ z p.1 = k₁ ∧ z p.2 = k₂ ∧ x p = false)) =
        (Finset.univ.filter (fun i : Fin n ↦ z i = k₁)) ×ˢ
          (Finset.univ.filter (fun j : Fin n ↦ z j = k₂)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product]
      cases x (i, j) <;> tauto
    rw [hunion, Finset.card_product, sbmBlockCount_def, sbmBlockCount_def]
  · rw [Finset.disjoint_filter]
    intro p _ h1 h2
    rw [h1.2.2] at h2
    exact Bool.noConfusion h2.2.2

/-- The total pair counts $n_{k_1 k_2}$ sum over all block pairs $(k_1, k_2)$ to $n^2$. -/
@[simp]
lemma sum_sbmLinkCountTotal (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) :
    ∑ k₁ : Fin K, ∑ k₂ : Fin K, sbmLinkCountTotal x z k₁ k₂ = n * n := by
  simp only [sbmLinkCountTotal_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sum_sbmBlockCount]

/-- Conditional empirical negative log-maximum-likelihood term in the SBM DNML formula. -/
noncomputable def sbmCondNegLogMaxLikelihood (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) : ℝ :=
  ∑ k₁ : Fin K, ∑ k₂ : Fin K,
    ((sbmLinkCountTotal x z k₁ k₂ : ℝ) * Real.log (sbmLinkCountTotal x z k₁ k₂) -
      (sbmLinkCountPos x z k₁ k₂ : ℝ) * Real.log (sbmLinkCountPos x z k₁ k₂) -
      (sbmLinkCountNeg x z k₁ k₂ : ℝ) * Real.log (sbmLinkCountNeg x z k₁ k₂))

/-- Unfolding formula for `sbmCondNegLogMaxLikelihood`. -/
lemma sbmCondNegLogMaxLikelihood_def (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) :
    sbmCondNegLogMaxLikelihood x z =
      ∑ k₁ : Fin K, ∑ k₂ : Fin K,
        ((sbmLinkCountTotal x z k₁ k₂ : ℝ) * Real.log (sbmLinkCountTotal x z k₁ k₂) -
          (sbmLinkCountPos x z k₁ k₂ : ℝ) * Real.log (sbmLinkCountPos x z k₁ k₂) -
          (sbmLinkCountNeg x z k₁ k₂ : ℝ) * Real.log (sbmLinkCountNeg x z k₁ k₂)) := rfl

/-- Latent empirical negative log-maximum-likelihood term $\sum_k n_k (\log n - \log n_k)$ in the
SBM DNML formula. -/
noncomputable def sbmLatentNegLogMaxLikelihood (z : Fin n → Fin K) : ℝ :=
  ∑ k : Fin K, (sbmBlockCount z k : ℝ) * (Real.log n - Real.log (sbmBlockCount z k))

/-- Unfolding formula for `sbmLatentNegLogMaxLikelihood`. -/
lemma sbmLatentNegLogMaxLikelihood_def (z : Fin n → Fin K) :
    sbmLatentNegLogMaxLikelihood z =
      ∑ k : Fin K, (sbmBlockCount z k : ℝ) * (Real.log n - Real.log (sbmBlockCount z k)) := rfl

/-- Conditional NML code-length part of the SBM DNML formula, parameterized by the multinomial
parametric complexity function `C : ℕ → ℕ → ℝ`. -/
noncomputable def sbmCondNmlCodeLength (C : ℕ → ℕ → ℝ)
    (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) : ℝ :=
  sbmCondNegLogMaxLikelihood x z +
    ∑ k₁ : Fin K, ∑ k₂ : Fin K, Real.log (C (sbmLinkCountTotal x z k₁ k₂) 2)

/-- Latent NML code-length part of the SBM DNML formula. -/
noncomputable def sbmLatentNmlCodeLength (C : ℕ → ℕ → ℝ) (z : Fin n → Fin K) : ℝ :=
  sbmLatentNegLogMaxLikelihood z + Real.log (C n K)

/-- Complete DNML code-length for the Stochastic Block Model (`eq:dnml_sbm`). -/
noncomputable def sbmDnmlCodeLength (C : ℕ → ℕ → ℝ)
    (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) : ℝ :=
  sbmCondNegLogMaxLikelihood x z +
    (∑ k₁ : Fin K, ∑ k₂ : Fin K, Real.log (C (sbmLinkCountTotal x z k₁ k₂) 2)) +
    sbmLatentNegLogMaxLikelihood z +
    Real.log (C n K)

/-- Unfolding formula for `sbmDnmlCodeLength`. -/
lemma sbmDnmlCodeLength_def (C : ℕ → ℕ → ℝ)
    (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) :
    sbmDnmlCodeLength C x z =
      sbmCondNegLogMaxLikelihood x z +
        (∑ k₁ : Fin K, ∑ k₂ : Fin K, Real.log (C (sbmLinkCountTotal x z k₁ k₂) 2)) +
        sbmLatentNegLogMaxLikelihood z +
        Real.log (C n K) := rfl

/-- The SBM DNML code-length decomposes into the sum of the SBM conditional NML code-length and the
SBM latent NML code-length. -/
lemma sbmDnmlCodeLength_eq_add (C : ℕ → ℕ → ℝ)
    (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) :
    sbmDnmlCodeLength C x z = sbmCondNmlCodeLength C x z + sbmLatentNmlCodeLength C z := by
  simp only [sbmDnmlCodeLength, sbmCondNmlCodeLength, sbmLatentNmlCodeLength]
  ring

private lemma nat_mul_log_sub_nonneg {a b c : ℕ} (hab : a + b = c) :
    0 ≤ (c : ℝ) * Real.log c - (a : ℝ) * Real.log a - (b : ℝ) * Real.log b := by
  subst hab
  have ha : (a : ℝ) * Real.log a ≤ (a : ℝ) * Real.log (a + b : ℕ) := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg a)
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0))
        (by exact_mod_cast Nat.le_add_right a b)
  have hb : (b : ℝ) * Real.log b ≤ (b : ℝ) * Real.log (a + b : ℕ) := by
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg b)
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0))
        (by exact_mod_cast Nat.le_add_left b a)
  push_cast at ha hb ⊢
  linarith

/-- The conditional negative log-maximum-likelihood in the SBM DNML formula is nonnegative. -/
lemma sbmCondNegLogMaxLikelihood_nonneg (x : Fin n × Fin n → Bool) (z : Fin n → Fin K) :
    0 ≤ sbmCondNegLogMaxLikelihood x z := by
  rw [sbmCondNegLogMaxLikelihood_def]
  refine Finset.sum_nonneg fun k₁ _ ↦ Finset.sum_nonneg fun k₂ _ ↦ ?_
  exact nat_mul_log_sub_nonneg rfl

/-- The latent negative log-maximum-likelihood in the SBM DNML formula is nonnegative. -/
lemma sbmLatentNegLogMaxLikelihood_nonneg (z : Fin n → Fin K) :
    0 ≤ sbmLatentNegLogMaxLikelihood z := by
  rw [sbmLatentNegLogMaxLikelihood_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rcases eq_or_ne (sbmBlockCount z k) 0 with hk0 | hk0
  · simp [hk0]
  · refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))
      (by exact_mod_cast sbmBlockCount_le z k)

end StochasticBlockModel

/-! ### Section 3.2 (cont.): DNML Model Estimator, Windowed DNML, and MDL+DNML Change Test -/

section DNMLModelSelectionAndChangeStat

variable {X Z Xh Zh : Type*} [Fintype X] [Fintype Z] [Fintype Xh] [Fintype Zh]
variable {M : Type*} {Θ₁ Θ₂ : M → Type*}

/-- Single-model DNML description length objective $L_{\mathrm{DNML}}(x, z; m) + L(m)$. -/
noncomputable def LatentVariableModel.dnmlSingleObjective
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (modelLen : M → ℝ) (x : X) (z : Z) (m : M) : ℝ :=
  L.dnmlCodeLength m x z + modelLen m

/-- Unfolding formula for `LatentVariableModel.dnmlSingleObjective`. -/
lemma LatentVariableModel.dnmlSingleObjective_def
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (modelLen : M → ℝ) (x : X) (z : Z) (m : M) :
    L.dnmlSingleObjective modelLen x z m = L.dnmlCodeLength m x z + modelLen m := rfl

/-- Split-window model-pair DNML description length objective
$L_{\mathrm{DNML}}(x^-, z^-; m_1) + L_{\mathrm{DNML}}(x^+, z^+; m_2) + L(m_1, m_2)$. -/
noncomputable def LatentVariableModel.dnmlSplitObjective
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) (m₁ m₂ : M) : ℝ :=
  Lhalf.dnmlCodeLength m₁ xMinus zMinus + Lhalf.dnmlCodeLength m₂ xPlus zPlus + pairLen m₁ m₂

/-- Unfolding formula for `LatentVariableModel.dnmlSplitObjective`. -/
lemma LatentVariableModel.dnmlSplitObjective_def
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) (m₁ m₂ : M) :
    Lhalf.dnmlSplitObjective pairLen xMinus xPlus zMinus zPlus m₁ m₂ =
      Lhalf.dnmlCodeLength m₁ xMinus zMinus +
        Lhalf.dnmlCodeLength m₂ xPlus zPlus + pairLen m₁ m₂ := rfl

/-- The DNML model estimator $\hat{M}_t = \arg\min_{m \in M} \{L_{\mathrm{DNML}}(x, z; m) + L(m)\}$
(`eq:DMDLestimator`). -/
noncomputable def LatentVariableModel.dnmlModelEstimator [Fintype M] [Nonempty M]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (modelLen : M → ℝ) (x : X) (z : Z) : M :=
  (exists_eq_minSingleTotalLen (fun x' z' m ↦ L.dnmlCodeLength m x' z') modelLen x z).choose

/-- The DNML model estimator $\hat{M}_t$ attains `minSingleTotalLen`. -/
lemma LatentVariableModel.dnmlModelEstimator_spec [Fintype M] [Nonempty M]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (modelLen : M → ℝ) (x : X) (z : Z) :
    L.dnmlCodeLength (L.dnmlModelEstimator modelLen x z) x z +
        modelLen (L.dnmlModelEstimator modelLen x z) =
      minSingleTotalLen (fun x' z' m ↦ L.dnmlCodeLength m x' z') modelLen x z :=
  (exists_eq_minSingleTotalLen (fun x' z' m ↦ L.dnmlCodeLength m x' z') modelLen x z).choose_spec

/-- The DNML model estimator $\hat{M}_t$ minimizes $L_{\mathrm{DNML}}(x, z; m) + L(m)$. -/
lemma LatentVariableModel.dnmlModelEstimator_le [Fintype M] [Nonempty M]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (modelLen : M → ℝ) (x : X) (z : Z) (m : M) :
    L.dnmlCodeLength (L.dnmlModelEstimator modelLen x z) x z +
        modelLen (L.dnmlModelEstimator modelLen x z) ≤
      L.dnmlCodeLength m x z + modelLen m := by
  rw [L.dnmlModelEstimator_spec]
  exact minSingleTotalLen_le (fun x' z' m' ↦ L.dnmlCodeLength m' x' z') modelLen x z m

/-- The split-window DNML model-pair estimator $(\hat{M}_1, \hat{M}_2)$. -/
noncomputable def LatentVariableModel.dnmlPairEstimator [Fintype M] [Nonempty M]
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) : M × M :=
  let h := exists_eq_minPairTotalLen
    (fun x' z' m ↦ Lhalf.dnmlCodeLength m x' z') pairLen xMinus xPlus zMinus zPlus
  (h.choose, h.choose_spec.choose)

/-- The split-window DNML model-pair estimator attains `minPairTotalLen`. -/
lemma LatentVariableModel.dnmlPairEstimator_spec [Fintype M] [Nonempty M]
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    Lhalf.dnmlCodeLength (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).1
        xMinus zMinus +
      Lhalf.dnmlCodeLength (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).2
        xPlus zPlus +
      pairLen (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).1
        (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).2 =
      minPairTotalLen (fun x' z' m ↦ Lhalf.dnmlCodeLength m x' z') pairLen
        xMinus xPlus zMinus zPlus :=
  (exists_eq_minPairTotalLen
    (fun x' z' m ↦ Lhalf.dnmlCodeLength m x' z') pairLen
    xMinus xPlus zMinus zPlus).choose_spec.choose_spec

/-- The split-window DNML model-pair estimator minimizes the split-window objective over all pairs
$(m_1, m_2) \in M \times M$. -/
lemma LatentVariableModel.dnmlPairEstimator_le [Fintype M] [Nonempty M]
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) (m₁ m₂ : M) :
    Lhalf.dnmlCodeLength (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).1
        xMinus zMinus +
      Lhalf.dnmlCodeLength (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).2
        xPlus zPlus +
      pairLen (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).1
        (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).2 ≤
      Lhalf.dnmlCodeLength m₁ xMinus zMinus +
        Lhalf.dnmlCodeLength m₂ xPlus zPlus + pairLen m₁ m₂ := by
  rw [Lhalf.dnmlPairEstimator_spec]
  exact minPairTotalLen_le (fun x' z' m ↦ Lhalf.dnmlCodeLength m x' z') pairLen
    xMinus xPlus zMinus zPlus m₁ m₂

/-- Sum of single-datum DNML code-lengths over a finite window $\iota$:
$L_{\mathrm{DNML}}(\bm{x}, \bm{z}; m) = \sum_{i \in \iota} L_{\mathrm{DNML}}(x_i, z_i; m)$. -/
noncomputable def LatentVariableModel.windowSumDnmlCodeLength {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : ι → X) (z : ι → Z) : ℝ :=
  ∑ i : ι, L.dnmlCodeLength m (x i) (z i)

/-- Unfolding formula for `LatentVariableModel.windowSumDnmlCodeLength`. -/
lemma LatentVariableModel.windowSumDnmlCodeLength_def {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : ι → X) (z : ι → Z) :
    L.windowSumDnmlCodeLength m x z = ∑ i : ι, L.dnmlCodeLength m (x i) (z i) := rfl

/-- The windowed sum of DNML code-lengths decomposes into the sum of windowed conditional NML
code-lengths plus the sum of windowed latent NML code-lengths. -/
lemma LatentVariableModel.windowSumDnmlCodeLength_eq_add {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : ι → X) (z : ι → Z) :
    L.windowSumDnmlCodeLength m x z =
      (∑ i : ι, L.condNmlCodeLength m (x i) (z i)) +
        ∑ i : ι, L.latentNmlCodeLength m (z i) := by
  simp only [windowSumDnmlCodeLength_def, dnmlCodeLength_def, Finset.sum_add_distrib]

/-- Over a disjoint sum window $\iota_1 \oplus \iota_2$, `windowSumDnmlCodeLength` splits into the
left half-window sum plus the right half-window sum. -/
lemma LatentVariableModel.windowSumDnmlCodeLength_sum_type {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (x : ι₁ ⊕ ι₂ → X) (z : ι₁ ⊕ ι₂ → Z) :
    L.windowSumDnmlCodeLength m x z =
      L.windowSumDnmlCodeLength m (x ∘ Sum.inl) (z ∘ Sum.inl) +
        L.windowSumDnmlCodeLength m (x ∘ Sum.inr) (z ∘ Sum.inr) := by
  simp only [windowSumDnmlCodeLength_def, Fintype.sum_sum_type, Function.comp_apply]

/-- MDL change statistic combined with DNML (`eq:def_MDL+DNML`). -/
noncomputable def dnmlChangeStat [Fintype M] [Nonempty M]
    (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) : ℝ :=
  mdlChangeStat h
    (fun x z m ↦ Lfull.dnmlCodeLength m x z)
    (fun x z m ↦ Lhalf.dnmlCodeLength m x z)
    modelLen pairLen xMinus xPlus zMinus zPlus

/-- Unfolding formula for `dnmlChangeStat`. -/
lemma dnmlChangeStat_def [Fintype M] [Nonempty M]
    (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    dnmlChangeStat h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus =
      (1 / (2 * (h : ℝ))) *
        minSingleTotalLen (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen
          (xMinus, xPlus) (zMinus, zPlus) -
      (1 / (2 * (h : ℝ))) *
        minPairTotalLen (fun x z m ↦ Lhalf.dnmlCodeLength m x z) pairLen
          xMinus xPlus zMinus zPlus := rfl

/-- Expression of `dnmlChangeStat` in terms of the optimal DNML model estimator $\hat{M}_t$ and
split-window pair estimator $(\hat{M}_1, \hat{M}_2)$. -/
lemma dnmlChangeStat_eq_estimators [Fintype M] [Nonempty M]
    (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    dnmlChangeStat h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus =
      (1 / (2 * (h : ℝ))) *
        (Lfull.dnmlCodeLength
          (Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus))
          (xMinus, xPlus) (zMinus, zPlus) +
          modelLen (Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus))) -
      (1 / (2 * (h : ℝ))) *
        (Lhalf.dnmlCodeLength
          (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).1 xMinus zMinus +
          Lhalf.dnmlCodeLength
            (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).2 xPlus zPlus +
          pairLen (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).1
            (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).2) := by
  rw [dnmlChangeStat_def, Lfull.dnmlModelEstimator_spec, Lhalf.dnmlPairEstimator_spec]

/-- The MDL threshold test: a model change alarm is raised at threshold $\epsilon$ if and only if
the change statistic $\Phi$ exceeds $\epsilon$ ($\Phi > \epsilon$). -/
def mdlTest (Φ ε : ℝ) : Prop := ε < Φ

/-- Unfolding formula for `mdlTest`. -/
lemma mdlTest_def (Φ ε : ℝ) : mdlTest Φ ε = (ε < Φ) := rfl

/-- Characterization of `mdlTest`. -/
@[simp, grind =]
lemma mdlTest_iff {Φ ε : ℝ} : mdlTest Φ ε ↔ ε < Φ := Iff.rfl

end DNMLModelSelectionAndChangeStat

/-! ### Canonical Non-Vacuity Witness -/

section NonVacuity

/-- Point-mass binary conditional and latent model on $\mathrm{Fin}\,2$ with two discrete models
$M = \mathrm{Fin}\,2$ and parameter spaces $\Theta_1(m) = \mathrm{Fin}\,2$ and
$\Theta_2(m) = \mathrm{Fin}\,2$. -/
noncomputable def binaryPointMassLVM :
    LatentVariableModel (Fin 2) (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  condDist := fun _ θ₁ _ x ↦ if x = θ₁ then 1 else 0
  latentDist := fun _ θ₂ z ↦ if z = θ₂ then 1 else 0
  isProbDist_condDist := by
    intro _ θ₁ _
    exact ProbabilityTheory.isProbDist_ite_eq θ₁
  isProbDist_latentDist := by
    intro _ θ₂
    exact ProbabilityTheory.isProbDist_ite_eq θ₂
  mleCond := fun _ x _ ↦ x
  mleLatent := fun _ z ↦ z
  le_mleCond := by
    intro _ x _ θ₁
    simp only [↓reduceIte]
    split_ifs <;> norm_num
  le_mleLatent := by
    intro _ z θ₂
    simp only [↓reduceIte]
    split_ifs <;> norm_num
  mleCond_pos := by
    intro _ x _
    simp
  mleLatent_pos := by
    intro _ z
    simp

/-- Conditional distribution evaluation for `binaryPointMassLVM`. -/
@[simp]
lemma binaryPointMassLVM_condDist (m θ₁ z x : Fin 2) :
    binaryPointMassLVM.condDist m θ₁ z x = if x = θ₁ then 1 else 0 := rfl

/-- Latent distribution evaluation for `binaryPointMassLVM`. -/
@[simp]
lemma binaryPointMassLVM_latentDist (m θ₂ z : Fin 2) :
    binaryPointMassLVM.latentDist m θ₂ z = if z = θ₂ then 1 else 0 := rfl

/-- Conditional MLE evaluation for `binaryPointMassLVM`. -/
@[simp]
lemma binaryPointMassLVM_mleCond (m x z : Fin 2) :
    binaryPointMassLVM.mleCond m x z = x := rfl

/-- Latent MLE evaluation for `binaryPointMassLVM`. -/
@[simp]
lemma binaryPointMassLVM_mleLatent (m z : Fin 2) :
    binaryPointMassLVM.mleLatent m z = z := rfl

/-- In `binaryPointMassLVM`, the conditional parametric complexity $C_{X \mid z}(m)$ equals $2$. -/
@[simp, grind =]
lemma binaryPointMassLVM_condParamComplexity (m z : Fin 2) :
    binaryPointMassLVM.condParamComplexity m z = 2 := by
  simp only [LatentVariableModel.condParamComplexity_def, binaryPointMassLVM_condDist,
    binaryPointMassLVM_mleCond, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- In `binaryPointMassLVM`, the latent parametric complexity $C_Z(m)$ equals $2$. -/
@[simp, grind =]
lemma binaryPointMassLVM_latentParamComplexity (m : Fin 2) :
    binaryPointMassLVM.latentParamComplexity m = 2 := by
  simp only [LatentVariableModel.latentParamComplexity_def, binaryPointMassLVM_latentDist,
    binaryPointMassLVM_mleLatent, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- In `binaryPointMassLVM`, the total parametric complexity $C(m)$ equals $4$. -/
@[simp, grind =]
lemma binaryPointMassLVM_totalParamComplexity (m : Fin 2) :
    binaryPointMassLVM.totalParamComplexity m = 4 := by
  rw [LatentVariableModel.totalParamComplexity_def, LatentVariableModel.maxCondParamComplexity_def]
  simp only [binaryPointMassLVM_condParamComplexity, Finset.sup'_const,
    binaryPointMassLVM_latentParamComplexity]
  norm_num

/-- Non-vacuity witness: there exists a non-degenerate `LatentVariableModel` over nontrivial finite
observation, latent, and model types whose DNML distribution is a valid probability distribution on
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ with total parametric complexity $C(m) = 4 > 1$. -/
lemma exists_nontrivial_latentVariableModel :
    ∃ L : LatentVariableModel (Fin 2) (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2),
      (∀ m : Fin 2, L.totalParamComplexity m = 4) ∧
      (∀ m : Fin 2, ProbabilityTheory.IsProbDist (L.dnmlDist m)) :=
  ⟨binaryPointMassLVM, binaryPointMassLVM_totalParamComplexity,
    fun m ↦ binaryPointMassLVM.isProbDist_dnmlDist m⟩

end NonVacuity

end Papers.arxiv_2011_09465
