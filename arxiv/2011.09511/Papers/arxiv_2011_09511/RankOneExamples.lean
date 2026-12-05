module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tito Alexandro Medina Tejeda,
   "Extendibility and boundedness of invariants on singularities of wavefronts",
   arXiv:2011.09511v2, https://arxiv.org/abs/2011.09511. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09511.ParallelAndInvariance

/-!
# Concrete Wavefront Examples for Rank-1 Singularities (`arXiv:2011.09511v2`)

Formalizes the concrete rank-1 wavefront examples from Section 4 of T. A. Medina-Tejeda,
*Extendibility and boundedness of invariants on singularities of wavefronts* (`arXiv:2011.09511v2`),
verified under standard Lean axioms:

1. **Example 4.1 (`\label{ex1}`, cuspidal lips)**:
   $\mathbf{x}(u, v) = (u, 2v^3 + u^2 v, 3v^4 + u^2 v^2)$ has an isolated rank-1 singularity at
   $(0, 0)$ with $\lambda_\Omega(u, v) = u^2 + 6v^2$ and Gaussian curvature
   $K(u, v) = -\frac{4v^2}{(4u^2 v^4 + 4v^2 + 1)^2 (u^2 + 6v^2)}$ satisfying $|K| \le 1$ on
   $\mathbb{R}^2 \setminus \{0\}$, yet $K$ admits no continuous extension across $(0, 0)$ (having
   directional limits $0$ along $(u, 0)$ and $-2/3$ along $(0, v)$).
2. **Example 4.2 (`\label{ex2}`, smooth Gaussian curvature with ideal membership)**:
   For $k \ge 1$, $\mathbf{x}(u, v) = (u, \sin(ku)\frac{v^{k+1}}{k+1},
   \sin(ku)\frac{v^{k+2}}{k+2})$ has $\lambda_\Omega(u, v) = \sin(ku) v^k$, relative Gaussian
   curvature $K_\Omega \in \mathfrak{T}_\Omega(\mathbb{R}^2)$, second fundamental form entries
   $I\!I_{ij} \in \mathfrak{T}_\Omega(\mathbb{R}^2)$, and $C^\infty$-extendable Gaussian
   curvature $K$ across $\Sigma(\mathbf{x})$ on $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2011_09511.cuspidalLips`, `Papers.arxiv_2011_09511.cuspidalLipsTmb`,
  `Papers.arxiv_2011_09511.cuspidalLips_isProperFrontOn_and_rankOne`,
  `Papers.arxiv_2011_09511.cuspidalLips_tmbDensity`,
  `Papers.arxiv_2011_09511.cuspidalLips_gaussCurv_bounded_non_extendable`.
- `Papers.arxiv_2011_09511.ex48Map`, `Papers.arxiv_2011_09511.ex48Tmb`,
  `Papers.arxiv_2011_09511.ex48_tmbDensity`, `Papers.arxiv_2011_09511.ex48_properties`.
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix Set Topology WaveFront WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2011_09511

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private calculus helpers for explicit surfaces and moving frames -/

private lemma toLp3_ext {x y : ℝ³} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i; fin_cases i <;> assumption

private lemma inner_toLp3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    inner ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) (toLp 2 ![b₀, b₁, b₂] : ℝ³) =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

private lemma cross3_toLp3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    cross3 (toLp 2 ![a₀, a₁, a₂] : ℝ³) (toLp 2 ![b₀, b₁, b₂] : ℝ³) =
      (toLp 2 ![a₁ * b₂ - a₂ * b₁, a₂ * b₀ - a₀ * b₂, a₀ * b₁ - a₁ * b₀] : ℝ³) := by
  apply toLp3_ext <;> simp [cross3_def, cross_apply]

private lemma norm_toLp3_eq_sqrt (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ = √(a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_toLp3]
  ring_nf

private lemma contDiff_coord0 : ContDiff ℝ ∞ (fun q : ℝ² ↦ q 0) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff

private lemma contDiff_coord1 : ContDiff ℝ ∞ (fun q : ℝ² ↦ q 1) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff

private lemma diff_coord0 : Differentiable ℝ (fun q : ℝ² ↦ q 0) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).differentiable

private lemma diff_coord1 : Differentiable ℝ (fun q : ℝ² ↦ q 1) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).differentiable

attribute [local fun_prop] diff_coord0 diff_coord1

private lemma contDiff_toLp3 {f₀ f₁ f₂ : ℝ² → ℝ}
    (h0 : ContDiff ℝ ∞ f₀) (h1 : ContDiff ℝ ∞ f₁) (h2 : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun q : ℝ² ↦ (toLp 2 ![f₀ q, f₁ q, f₂ q] : ℝ³)) := by
  have hpi : ContDiff ℝ ∞ (fun q : ℝ² ↦ (![f₀ q, f₁ q, f₂ q] : Fin 3 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp hpi

private lemma diff_toLp3 {f₀ f₁ f₂ : ℝ² → ℝ}
    (h0 : Differentiable ℝ f₀) (h1 : Differentiable ℝ f₁) (h2 : Differentiable ℝ f₂) :
    Differentiable ℝ (fun q : ℝ² ↦ (toLp 2 ![f₀ q, f₁ q, f₂ q] : ℝ³)) := by
  have hpi : Differentiable ℝ (fun q : ℝ² ↦ (![f₀ q, f₁ q, f₂ q] : Fin 3 → ℝ)) :=
    differentiable_pi.mpr fun i ↦ by fin_cases i <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiable.comp hpi

private lemma contDiff_frame2 {w₀ w₁ : ℝ² → ℝ³}
    (h0 : ContDiff ℝ ∞ w₀) (h1 : ContDiff ℝ ∞ w₁) :
    ContDiff ℝ ∞ (fun q : ℝ² ↦ (![w₀ q, w₁ q] : Fin 2 → ℝ³)) :=
  contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption

private lemma partialU_coord0 (q : ℝ²) : partialU (fun r : ℝ² ↦ r 0) q = 1 := by
  have h : partialU (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) q = 1 := by
    rw [partialU_def,
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.fderiv]
    simp [PiLp.proj_apply]
  exact h

private lemma partialV_coord0 (q : ℝ²) : partialV (fun r : ℝ² ↦ r 0) q = 0 := by
  have h : partialV (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) q = 0 := by
    rw [partialV_def,
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.fderiv]
    simp [PiLp.proj_apply]
  exact h

private lemma partialU_coord1 (q : ℝ²) : partialU (fun r : ℝ² ↦ r 1) q = 0 := by
  have h : partialU (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) q = 0 := by
    rw [partialU_def,
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.fderiv]
    simp [PiLp.proj_apply]
  exact h

private lemma partialV_coord1 (q : ℝ²) : partialV (fun r : ℝ² ↦ r 1) q = 1 := by
  have h : partialV (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) q = 1 := by
    rw [partialV_def,
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.fderiv]
    simp [PiLp.proj_apply]
  exact h

private lemma partialU_pow {f : ℝ² → ℝ} (hf : Differentiable ℝ f) (n : ℕ) (q : ℝ²) :
    partialU (fun r ↦ f r ^ n) q = (n : ℝ) * f q ^ (n - 1) * partialU f q := by
  rw [partialU_def, ((hf q).hasFDerivAt.pow n).fderiv]
  simp [partialU_def]

private lemma partialV_pow {f : ℝ² → ℝ} (hf : Differentiable ℝ f) (n : ℕ) (q : ℝ²) :
    partialV (fun r ↦ f r ^ n) q = (n : ℝ) * f q ^ (n - 1) * partialV f q := by
  rw [partialV_def, ((hf q).hasFDerivAt.pow n).fderiv]
  simp [partialV_def]

private lemma partialU_comp_real {g : ℝ → ℝ} {f : ℝ² → ℝ} {g' : ℝ} {q : ℝ²}
    (hg : HasDerivAt g g' (f q)) (hf : DifferentiableAt ℝ f q) :
    partialU (fun r ↦ g (f r)) q = g' * partialU f q := by
  change partialU (g ∘ f) q = g' * partialU f q
  rw [partialU_def, (hg.comp_hasFDerivAt q hf.hasFDerivAt).fderiv]
  simp [partialU_def]

private lemma partialV_comp_real {g : ℝ → ℝ} {f : ℝ² → ℝ} {g' : ℝ} {q : ℝ²}
    (hg : HasDerivAt g g' (f q)) (hf : DifferentiableAt ℝ f q) :
    partialV (fun r ↦ g (f r)) q = g' * partialV f q := by
  change partialV (g ∘ f) q = g' * partialV f q
  rw [partialV_def, (hg.comp_hasFDerivAt q hf.hasFDerivAt).fderiv]
  simp [partialV_def]

private lemma partialU_toLp3 {f₀ f₁ f₂ : ℝ² → ℝ}
    (h0 : Differentiable ℝ f₀) (h1 : Differentiable ℝ f₁) (h2 : Differentiable ℝ f₂) (q : ℝ²) :
    partialU (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) q =
      (toLp 2 ![partialU f₀ q, partialU f₁ q, partialU f₂ q] : ℝ³) := by
  have hf := diff_toLp3 h0 h1 h2
  have hcomp (i : Fin 3) :
      (partialU (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) q) i =
        partialU (fun r : ℝ² ↦ (![f₀ r, f₁ r, f₂ r] : Fin 3 → ℝ) i) q := by
    have h := ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp q
      (hf q).hasFDerivAt).fderiv
    have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single 0 1)) h
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at hval
    exact hval.symm
  apply toLp3_ext <;> simp [hcomp]

private lemma partialV_toLp3 {f₀ f₁ f₂ : ℝ² → ℝ}
    (h0 : Differentiable ℝ f₀) (h1 : Differentiable ℝ f₁) (h2 : Differentiable ℝ f₂) (q : ℝ²) :
    partialV (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) q =
      (toLp 2 ![partialV f₀ q, partialV f₁ q, partialV f₂ q] : ℝ³) := by
  have hf := diff_toLp3 h0 h1 h2
  have hcomp (i : Fin 3) :
      (partialV (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) q) i =
        partialV (fun r : ℝ² ↦ (![f₀ r, f₁ r, f₂ r] : Fin 3 → ℝ) i) q := by
    have h := ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp q
      (hf q).hasFDerivAt).fderiv
    have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single 1 1)) h
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at hval
    exact hval.symm
  apply toLp3_ext <;> simp [hcomp]

private lemma linearIndependent_fin2_of_det2 {v₀ v₁ : ℝ³}
    (h : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0 ∨
         v₀ 0 * v₁ 2 - v₀ 2 * v₁ 0 ≠ 0 ∨
         v₀ 1 * v₁ 2 - v₀ 2 * v₁ 1 ≠ 0) :
    LinearIndependent ℝ ![v₀, v₁] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • v₀ + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
  have e0 : c 0 * v₀ 0 + c 1 * v₁ 0 = 0 := by simpa using congrArg (fun z : ℝ³ ↦ z 0) hsum
  have e1 : c 0 * v₀ 1 + c 1 * v₁ 1 = 0 := by simpa using congrArg (fun z : ℝ³ ↦ z 1) hsum
  have e2 : c 0 * v₀ 2 + c 1 * v₁ 2 = 0 := by simpa using congrArg (fun z : ℝ³ ↦ z 2) hsum
  have solve_pair {i j : Fin 3} (hij : v₀ i * v₁ j - v₀ j * v₁ i ≠ 0)
      (ei : c 0 * v₀ i + c 1 * v₁ i = 0) (ej : c 0 * v₀ j + c 1 * v₁ j = 0) :
      c 0 = 0 ∧ c 1 = 0 := by
    have h0 : (v₀ i * v₁ j - v₀ j * v₁ i) * c 0 = 0 := by linear_combination v₁ j * ei - v₁ i * ej
    have h1 : (v₀ i * v₁ j - v₀ j * v₁ i) * c 1 = 0 := by linear_combination -v₀ j * ei + v₀ i * ej
    exact ⟨(mul_eq_zero.mp h0).resolve_left hij, (mul_eq_zero.mp h1).resolve_left hij⟩
  have h01 : c 0 = 0 ∧ c 1 = 0 := by
    rcases h with h01 | h02 | h12
    · exact solve_pair h01 e0 e1
    · exact solve_pair h02 e0 e2
    · exact solve_pair h12 e1 e2
  intro i; fin_cases i <;> [exact h01.1; exact h01.2]

private lemma tmbLambda_eq_of_partial_eq {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U)
    (a₀₀ a₀₁ a₁₀ a₁₁ : ℝ)
    (hu : partialU x q = a₀₀ • w q 0 + a₀₁ • w q 1)
    (hv : partialV x q = a₁₀ • w q 0 + a₁₁ • w q 1) :
    tmbLambda x w q = !![a₀₀, a₀₁; a₁₀, a₁₁] := by
  have hli := Fintype.linearIndependent_iff.mp (hw.linearIndependent hq)
  ext i j
  fin_cases i
  · have h0 := hw.paramTangent_eq_sum_base hq 0
    rw [← partialU_eq_paramTangent, hu] at h0
    have hc := hli ![tmbLambda x w q 0 0 - a₀₀, tmbLambda x w q 0 1 - a₀₁] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
      rw [sub_add_sub_comm, sub_eq_zero]
      exact h0.symm)
    fin_cases j
    · exact sub_eq_zero.mp (hc 0)
    · exact sub_eq_zero.mp (hc 1)
  · have h1 := hw.paramTangent_eq_sum_base hq 1
    rw [← partialV_eq_paramTangent, hv] at h1
    have hc := hli ![tmbLambda x w q 1 0 - a₁₀, tmbLambda x w q 1 1 - a₁₁] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
      rw [sub_add_sub_comm, sub_eq_zero]
      exact h1.symm)
    fin_cases j
    · exact sub_eq_zero.mp (hc 0)
    · exact sub_eq_zero.mp (hc 1)

private lemma tmbSecondForm_eq_of_cross {w : ℝ² → (Fin 2 → ℝ³)} {c : ℝ² → ℝ³} {d : ℝ² → ℝ}
    {q : ℝ²} (hc_eq : ∀ r, tmbCross w r = c r) (hc_diff : DifferentiableAt ℝ c q)
    (hd_eq : ∀ r, ‖c r‖ ^ 2 = d r) (hd_diff : DifferentiableAt ℝ d q) (hd_pos : 0 < d q) :
    tmbSecondForm w q =
      -(√(d q))⁻¹ •
        !![inner ℝ (w q 0) (partialU c q), inner ℝ (w q 0) (partialV c q);
           inner ℝ (w q 1) (partialU c q), inner ℝ (w q 1) (partialV c q)] := by
  have hn_eq : tmbNormal w = fun r ↦ (√(d r))⁻¹ • c r := by
    funext r
    rw [tmbNormal_def, hc_eq r, ← Real.sqrt_sq (norm_nonneg _), hd_eq r]
  have hsinv_diff : DifferentiableAt ℝ (fun r ↦ (√(d r))⁻¹) q :=
    (hd_diff.sqrt hd_pos.ne').inv (Real.sqrt_ne_zero'.mpr hd_pos)
  have horth (i : Fin 2) : inner ℝ (w q i) (c q) = 0 := by
    have h0 := inner_base_tmbNormal w q i
    rw [tmbNormal_def, real_inner_smul_right, hc_eq q] at h0
    have hnorm_ne : ‖c q‖⁻¹ ≠ 0 := by
      rw [ne_eq, inv_eq_zero, ← sq_eq_zero_iff, hd_eq q]
      exact hd_pos.ne'
    exact (mul_eq_zero.mp h0).resolve_left hnorm_ne
  ext i j
  fin_cases i <;> fin_cases j
  · change -inner ℝ (w q 0) (partialU (tmbNormal w) q) =
      -(√(d q))⁻¹ * inner ℝ (w q 0) (partialU c q)
    rw [hn_eq, partialU_smul hsinv_diff hc_diff, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, horth 0, mul_zero, zero_add]
    ring
  · change -inner ℝ (w q 0) (partialV (tmbNormal w) q) =
      -(√(d q))⁻¹ * inner ℝ (w q 0) (partialV c q)
    rw [hn_eq, partialV_smul hsinv_diff hc_diff, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, horth 0, mul_zero, zero_add]
    ring
  · change -inner ℝ (w q 1) (partialU (tmbNormal w) q) =
      -(√(d q))⁻¹ * inner ℝ (w q 1) (partialU c q)
    rw [hn_eq, partialU_smul hsinv_diff hc_diff, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, horth 1, mul_zero, zero_add]
    ring
  · change -inner ℝ (w q 1) (partialV (tmbNormal w) q) =
      -(√(d q))⁻¹ * inner ℝ (w q 1) (partialV c q)
    rw [hn_eq, partialV_smul hsinv_diff hc_diff, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, horth 1, mul_zero, zero_add]
    ring

private lemma tmbRelCurv_eq_det_tmbSecondForm_div {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    tmbRelCurv w q = (tmbSecondForm w q).det / (tmbFirstForm w q).det := by
  have hd_ne : (tmbFirstForm w q).det ≠ 0 := (hw.isUnit_tmbFirstForm_det hq).ne_zero
  rw [tmbRelCurv_def, tmbMu_def, Matrix.det_mul, Matrix.det_neg, Fintype.card_fin,
    Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  field_simp [hd_ne]

private lemma tmbRelMeanCurv_of_diag {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U)
    (a b s p r : ℝ)
    (hL : tmbLambda x w q = !![a, 0; 0, b])
    (hII : tmbSecondForm w q = s • !![p, 0; 0, r]) :
    tmbRelMeanCurv x w q =
      (1 / 2) * s * (tmbFirstForm w q).det⁻¹ *
        (p * tmbFirstForm w q 1 1 * b + r * tmbFirstForm w q 0 0 * a) := by
  have hd_ne : (tmbFirstForm w q).det ≠ 0 := (hw.isUnit_tmbFirstForm_det hq).ne_zero
  rw [tmbRelMeanCurv_def, tmbWeingarten_def, tmbMu_def, hL, hII,
    Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.transpose_smul, ← neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_fin_two]
  simp only [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
  field_simp [hd_ne]
  ring

/-! ### 1. Example 4.1 (`\label{ex1}`): Cuspidal Lips -/

/-- Cuspidal lips wavefront `x(u, v) = (u, 2 v^3 + u^2 v, 3 v^4 + u^2 v^2)` (Example 4.1). -/
def cuspidalLips (q : ℝ²) : ℝ³ :=
  EuclideanSpace.equiv (Fin 3) ℝ |>.symm
    ![q 0, 2 * (q 1) ^ 3 + (q 0) ^ 2 * (q 1), 3 * (q 1) ^ 4 + (q 0) ^ 2 * (q 1) ^ 2]

/-- Tangent moving base `Ω(u, v) = ((1, 2uv, 2uv^2), (0, 1, 2v))` for `cuspidalLips`. -/
def cuspidalLipsTmb (q : ℝ²) : Fin 2 → ℝ³ :=
  ![(EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 2 * q 0 * q 1, 2 * q 0 * (q 1) ^ 2],
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, 2 * q 1]]

private lemma cuspidalLips_partials (q : ℝ²) :
    partialU cuspidalLips q = cuspidalLipsTmb q 0 ∧
      partialV cuspidalLips q = (q 0 ^ 2 + 6 * q 1 ^ 2) • cuspidalLipsTmb q 1 := by
  have hd0 : Differentiable ℝ (fun r : ℝ² ↦ r 0) := diff_coord0
  have hd1 : Differentiable ℝ (fun r : ℝ² ↦ 2 * r 1 ^ 3 + r 0 ^ 2 * r 1) := by fun_prop
  have hd2 : Differentiable ℝ (fun r : ℝ² ↦ 3 * r 1 ^ 4 + r 0 ^ 2 * r 1 ^ 2) := by fun_prop
  have hmap : cuspidalLips = fun r : ℝ² ↦
      (toLp 2 ![r 0, 2 * r 1 ^ 3 + r 0 ^ 2 * r 1, 3 * r 1 ^ 4 + r 0 ^ 2 * r 1 ^ 2] : ℝ³) := rfl
  have hw0 : cuspidalLipsTmb q 0 = (toLp 2 ![1, 2 * q 0 * q 1, 2 * q 0 * q 1 ^ 2] : ℝ³) := rfl
  have hw1 : cuspidalLipsTmb q 1 = (toLp 2 ![0, 1, 2 * q 1] : ℝ³) := rfl
  refine ⟨?_, ?_⟩
  · rw [hmap, partialU_toLp3 hd0 hd1 hd2, hw0]
    apply toLp3_ext
    · change partialU (fun r : ℝ² ↦ r 0) q = 1
      exact partialU_coord0 q
    · change partialU (fun r : ℝ² ↦ 2 * r 1 ^ 3 + r 0 ^ 2 * r 1) q = 2 * q 0 * q 1
      rw [partialU_add (by fun_prop) (by fun_prop),
        partialU_mul (by fun_prop) (by fun_prop),
        partialU_const, partialU_pow diff_coord1 3 q,
        partialU_mul (by fun_prop) (by fun_prop),
        partialU_pow diff_coord0 2 q, partialU_coord0, partialU_coord1]; ring
    · change partialU (fun r : ℝ² ↦ 3 * r 1 ^ 4 + r 0 ^ 2 * r 1 ^ 2) q = 2 * q 0 * q 1 ^ 2
      rw [partialU_add (by fun_prop) (by fun_prop),
        partialU_mul (by fun_prop) (by fun_prop),
        partialU_const, partialU_pow diff_coord1 4 q,
        partialU_mul (by fun_prop) (by fun_prop),
        partialU_pow diff_coord0 2 q, partialU_pow diff_coord1 2 q, partialU_coord0,
        partialU_coord1]; ring
  · rw [hmap, partialV_toLp3 hd0 hd1 hd2, hw1]
    apply toLp3_ext
    · change partialV (fun r : ℝ² ↦ r 0) q = (q 0 ^ 2 + 6 * q 1 ^ 2) * 0
      rw [partialV_coord0]; ring
    · change partialV (fun r : ℝ² ↦ 2 * r 1 ^ 3 + r 0 ^ 2 * r 1) q =
        (q 0 ^ 2 + 6 * q 1 ^ 2) * 1
      rw [partialV_add (by fun_prop) (by fun_prop),
        partialV_mul (by fun_prop) (by fun_prop),
        partialV_const, partialV_pow diff_coord1 3 q,
        partialV_mul (by fun_prop) (by fun_prop),
        partialV_pow diff_coord0 2 q, partialV_coord0, partialV_coord1]; ring
    · change partialV (fun r : ℝ² ↦ 3 * r 1 ^ 4 + r 0 ^ 2 * r 1 ^ 2) q =
        (q 0 ^ 2 + 6 * q 1 ^ 2) * (2 * q 1)
      rw [partialV_add (by fun_prop) (by fun_prop),
        partialV_mul (by fun_prop) (by fun_prop),
        partialV_const, partialV_pow diff_coord1 4 q,
        partialV_mul (by fun_prop) (by fun_prop),
        partialV_pow diff_coord0 2 q, partialV_pow diff_coord1 2 q, partialV_coord0,
        partialV_coord1]; ring

private lemma tmbCross_cuspidalLipsTmb (q : ℝ²) :
    tmbCross cuspidalLipsTmb q = (toLp 2 ![2 * q 0 * q 1 ^ 2, -2 * q 1, 1] : ℝ³) := by
  rw [tmbCross_def]
  have hw0 : cuspidalLipsTmb q 0 = (toLp 2 ![1, 2 * q 0 * q 1, 2 * q 0 * q 1 ^ 2] : ℝ³) := rfl
  have hw1 : cuspidalLipsTmb q 1 = (toLp 2 ![0, 1, 2 * q 1] : ℝ³) := rfl
  rw [hw0, hw1, cross3_toLp3]
  apply toLp3_ext
  · simp; ring
  · simp
  · simp

/-- `cuspidalLipsTmb` is a tangent moving base for `cuspidalLips` on `ℝ²`. -/
theorem cuspidalLips_isTmb :
    IsTangentMovingBaseOn cuspidalLips cuspidalLipsTmb Set.univ := by
  have hxd : ContDiff ℝ ∞ cuspidalLips :=
    contDiff_toLp3 contDiff_coord0
      ((contDiff_const.mul (contDiff_coord1.pow 3)).add
        ((contDiff_coord0.pow 2).mul contDiff_coord1))
      ((contDiff_const.mul (contDiff_coord1.pow 4)).add
        ((contDiff_coord0.pow 2).mul (contDiff_coord1.pow 2)))
  have hwd : ContDiff ℝ ∞ cuspidalLipsTmb :=
    contDiff_frame2
      (contDiff_toLp3 contDiff_const ((contDiff_const.mul contDiff_coord0).mul contDiff_coord1)
        ((contDiff_const.mul contDiff_coord0).mul (contDiff_coord1.pow 2)))
      (contDiff_toLp3 contDiff_const contDiff_const (contDiff_const.mul contDiff_coord1))
  refine ⟨isOpen_univ, hxd.contDiffOn, hwd.contDiffOn, fun q _ ↦ ?_⟩
  have hli : LinearIndependent ℝ (cuspidalLipsTmb q) := by
    have heq : cuspidalLipsTmb q = ![cuspidalLipsTmb q 0, cuspidalLipsTmb q 1] := by
      ext i; fin_cases i <;> rfl
    rw [heq]; refine linearIndependent_fin2_of_det2 (Or.inl ?_)
    simp [cuspidalLipsTmb]
  obtain ⟨hu, hv⟩ := cuspidalLips_partials q
  exact ⟨hli,
    hu ▸ Submodule.subset_span ⟨0, rfl⟩,
    hv ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)⟩

/-- `tmbDensity cuspidalLips cuspidalLipsTmb q = u^2 + 6 v^2`. -/
theorem cuspidalLips_tmbDensity (q : ℝ²) :
    tmbDensity cuspidalLips cuspidalLipsTmb q = (q 0) ^ 2 + 6 * (q 1) ^ 2 := by
  obtain ⟨hu, hv⟩ := cuspidalLips_partials q
  rw [tmbDensity_def, tmbLambda_eq_of_partial_eq cuspidalLips_isTmb (mem_univ q)
    1 0 0 (q 0 ^ 2 + 6 * q 1 ^ 2) (by rw [hu]; module) (by rw [hv]; module), Matrix.det_fin_two]
  simp

private lemma cuspidalLips_tmbSecondForm (q : ℝ²) :
    tmbSecondForm cuspidalLipsTmb q =
      -(√(4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1))⁻¹ •
        !![2 * q 1 ^ 2, 0; 0, -2] := by
  let c : ℝ² → ℝ³ := fun r ↦ (toLp 2 ![2 * r 0 * r 1 ^ 2, -2 * r 1, 1] : ℝ³)
  let d : ℝ² → ℝ := fun r ↦ 4 * r 0 ^ 2 * r 1 ^ 4 + 4 * r 1 ^ 2 + 1
  have hc0 : Differentiable ℝ (fun r : ℝ² ↦ 2 * r 0 * r 1 ^ 2) := by fun_prop
  have hc1 : Differentiable ℝ (fun r : ℝ² ↦ -2 * r 1) := by fun_prop
  have hc_diff : Differentiable ℝ c := diff_toLp3 hc0 hc1 (differentiable_const _)
  have hd_diff : Differentiable ℝ d := by dsimp [d]; fun_prop
  have hd_eq : ∀ r, ‖c r‖ ^ 2 = d r := fun r ↦ by
    rw [norm_toLp3_eq_sqrt, Real.sq_sqrt (by positivity)]; dsimp [d]; ring
  rw [tmbSecondForm_eq_of_cross tmbCross_cuspidalLipsTmb (hc_diff q) hd_eq (hd_diff q)
    (by dsimp [d]; positivity)]
  have hcu : partialU c q = (toLp 2 ![2 * q 1 ^ 2, 0, 0] : ℝ³) := by
    rw [partialU_toLp3 hc0 hc1 (differentiable_const _)]
    apply toLp3_ext
    · change partialU (fun r : ℝ² ↦ 2 * r 0 * r 1 ^ 2) q = 2 * q 1 ^ 2
      rw [partialU_mul (by fun_prop) (by fun_prop),
        partialU_mul (by fun_prop) (by fun_prop),
        partialU_const, partialU_pow diff_coord1 2 q, partialU_coord0, partialU_coord1]; ring
    · change partialU (fun r : ℝ² ↦ -2 * r 1) q = 0
      rw [partialU_mul (by fun_prop) (by fun_prop), partialU_const,
        partialU_coord1]; ring
    · change partialU (fun _ : ℝ² ↦ (1 : ℝ)) q = 0
      exact partialU_const 1 q
  have hcv : partialV c q = (toLp 2 ![4 * q 0 * q 1, -2, 0] : ℝ³) := by
    rw [partialV_toLp3 hc0 hc1 (differentiable_const _)]
    apply toLp3_ext
    · change partialV (fun r : ℝ² ↦ 2 * r 0 * r 1 ^ 2) q = 4 * q 0 * q 1
      rw [partialV_mul (by fun_prop) (by fun_prop),
        partialV_mul (by fun_prop) (by fun_prop),
        partialV_const, partialV_pow diff_coord1 2 q, partialV_coord0, partialV_coord1]; ring
    · change partialV (fun r : ℝ² ↦ -2 * r 1) q = -2
      rw [partialV_mul (by fun_prop) (by fun_prop), partialV_const,
        partialV_coord1]; ring
    · change partialV (fun _ : ℝ² ↦ (1 : ℝ)) q = 0
      exact partialV_const 1 q
  have hw0 : cuspidalLipsTmb q 0 = (toLp 2 ![1, 2 * q 0 * q 1, 2 * q 0 * q 1 ^ 2] : ℝ³) := rfl
  have hw1 : cuspidalLipsTmb q 1 = (toLp 2 ![0, 1, 2 * q 1] : ℝ³) := rfl
  rw [hcu, hcv]
  congr 1; ext i j
  fin_cases i <;> fin_cases j
  · change inner ℝ (cuspidalLipsTmb q 0) (toLp 2 ![2 * q 1 ^ 2, 0, 0]) = 2 * q 1 ^ 2
    rw [hw0, inner_toLp3]; ring
  · change inner ℝ (cuspidalLipsTmb q 0) (toLp 2 ![4 * q 0 * q 1, -2, 0]) = 0
    rw [hw0, inner_toLp3]; ring
  · change inner ℝ (cuspidalLipsTmb q 1) (toLp 2 ![2 * q 1 ^ 2, 0, 0]) = 0
    rw [hw1, inner_toLp3]; ring
  · change inner ℝ (cuspidalLipsTmb q 1) (toLp 2 ![4 * q 0 * q 1, -2, 0]) = -2
    rw [hw1, inner_toLp3]; ring

/-- Relative Gaussian curvature `K_Ω` of `cuspidalLips`. -/
theorem cuspidalLips_tmbRelCurv (q : ℝ²) :
    tmbRelCurv cuspidalLipsTmb q =
      -4 * q 1 ^ 2 / (4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1) ^ 2 := by
  have hd_pos : 0 < 4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1 := by positivity
  have hdetI : (tmbFirstForm cuspidalLipsTmb q).det =
      4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1 := by
    have hw0 : cuspidalLipsTmb q 0 = (toLp 2 ![1, 2 * q 0 * q 1, 2 * q 0 * q 1 ^ 2] : ℝ³) := rfl
    have hw1 : cuspidalLipsTmb q 1 = (toLp 2 ![0, 1, 2 * q 1] : ℝ³) := rfl
    rw [Matrix.det_fin_two]
    change inner ℝ (cuspidalLipsTmb q 0) (cuspidalLipsTmb q 0) *
        inner ℝ (cuspidalLipsTmb q 1) (cuspidalLipsTmb q 1) -
      inner ℝ (cuspidalLipsTmb q 0) (cuspidalLipsTmb q 1) *
        inner ℝ (cuspidalLipsTmb q 1) (cuspidalLipsTmb q 0) = _
    simp only [hw0, hw1, inner_toLp3]; ring
  rw [tmbRelCurv_eq_det_tmbSecondForm_div cuspidalLips_isTmb (mem_univ q),
    cuspidalLips_tmbSecondForm, hdetI, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  change (-(√(4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1))⁻¹) ^ 2 *
      ((2 * q 1 ^ 2) * (-2) - 0 * 0) / (4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1) =
    -4 * q 1 ^ 2 / (4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1) ^ 2
  have hsq_ne : √(4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hd_pos
  field_simp [hd_pos.ne', hsq_ne]
  rw [Real.sq_sqrt (by positivity)]; ring

/-- Relative mean curvature `H_Ω(0) = 1` for `cuspidalLips`. -/
theorem cuspidalLips_tmbRelMeanCurv_zero :
    tmbRelMeanCurv cuspidalLips cuspidalLipsTmb 0 = 1 := by
  have hw := cuspidalLips_isTmb
  have hL0 : tmbLambda cuspidalLips cuspidalLipsTmb 0 = !![1, 0; 0, 0] := by
    obtain ⟨hu, hv⟩ := cuspidalLips_partials 0
    rw [tmbLambda_eq_of_partial_eq hw (mem_univ 0) 1 0 0 0 (by rw [hu]; module) (by rw [hv]; simp)]
  have hII0 : tmbSecondForm cuspidalLipsTmb 0 = (1 : ℝ) • !![0, 0; 0, 2] := by
    rw [cuspidalLips_tmbSecondForm]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hI0 : tmbFirstForm cuspidalLipsTmb 0 = 1 := by
    have hw0 : cuspidalLipsTmb 0 0 = (toLp 2 ![1, 0, 0] : ℝ³) := by
      apply toLp3_ext <;> simp [cuspidalLipsTmb]
    have hw1 : cuspidalLipsTmb 0 1 = (toLp 2 ![0, 1, 0] : ℝ³) := by
      apply toLp3_ext <;> simp [cuspidalLipsTmb]
    ext i j; fin_cases i <;> fin_cases j
    · change inner ℝ (cuspidalLipsTmb 0 0) (cuspidalLipsTmb 0 0) = 1
      rw [hw0, inner_toLp3]; ring
    · change inner ℝ (cuspidalLipsTmb 0 0) (cuspidalLipsTmb 0 1) = 0
      rw [hw0, hw1, inner_toLp3]; ring
    · change inner ℝ (cuspidalLipsTmb 0 1) (cuspidalLipsTmb 0 0) = 0
      rw [hw1, hw0, inner_toLp3]; ring
    · change inner ℝ (cuspidalLipsTmb 0 1) (cuspidalLipsTmb 0 1) = 1
      rw [hw1, inner_toLp3]; ring
  rw [tmbRelMeanCurv_of_diag hw (mem_univ 0) 1 0 1 0 2 hL0 hII0, hI0]
  simp

/-- `(cuspidalLips, cuspidalLipsTmb)` is a proper wavefront on `ℝ²` (`Set.univ`), and `0` is a
rank-1 singular point. -/
theorem cuspidalLips_isProperFrontOn_and_rankOne :
    IsProperFrontOn cuspidalLips cuspidalLipsTmb Set.univ ∧
      IsRankOneSingularPoint cuspidalLips 0 := by
  have hw := cuspidalLips_isTmb
  have hsing_iff : ∀ q : ℝ², q ∈ singularSet cuspidalLips ↔ q = 0 := by
    intro q
    rw [← not_iff_not]
    have hmem : q ∈ Set.univ \ singularSet cuspidalLips ↔ q ∉ singularSet cuspidalLips := by simp
    rw [← hmem, mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ q),
      cuspidalLips_tmbDensity]
    refine ⟨fun hne h0 ↦ hne (by subst h0; simp), fun hne h0 ↦ hne ?_⟩
    have hq0 : q 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)])
    have hq1 : q 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)])
    ext i; fin_cases i <;> assumption
  have hdense : (Set.univ : Set ℝ²) ⊆ closure (Set.univ \ singularSet cuspidalLips) := by
    intro q _
    by_cases hq0 : q = 0
    · subst hq0
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r : ℝ² := (toLp 2 ![ε / 2, 0] : ℝ²)
      have hr_ne : r ≠ 0 := fun h ↦ by
        have := congrArg (fun z : ℝ² ↦ z 0) h; simp [r] at this; linarith
      refine ⟨r, ⟨mem_univ r, (hsing_iff r).not.mpr hr_ne⟩, ?_⟩
      have hdiff : (0 : ℝ²) - r = (-ε / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [r]; ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
      simp; linarith
    · exact subset_closure ⟨mem_univ q, (hsing_iff q).not.mpr hq0⟩
  have hfront : IsFrontOn cuspidalLips (tmbNormal cuspidalLipsTmb) Set.univ := by
    rw [isFrontOn_iff_relCurvs_ne_zero hw]
    intro q ⟨_, hqsing⟩
    rw [(hsing_iff q).mp hqsing]
    exact Or.inr (by rw [cuspidalLips_tmbRelMeanCurv_zero]; norm_num)
  have hrk1 : IsRankOneSingularPoint cuspidalLips 0 := by
    refine ⟨(hsing_iff 0).mpr rfl, fun h0 ↦ ?_⟩
    have hL0 := (isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw (mem_univ 0)).mp h0
    have hH0 := cuspidalLips_tmbRelMeanCurv_zero
    simp [tmbRelMeanCurv_def, tmbWeingarten_def, hL0] at hH0
  exact ⟨⟨⟨hw, hdense⟩, hfront⟩, hrk1⟩

/-- **Example 4.1 (`\label{ex1}`)**: for `q ≠ 0`, the Gaussian curvature of `cuspidalLips` is
`K(q) = -4 v^2 / ((4 u^2 v^4 + 4 v^2 + 1)^2 * (u^2 + 6 v^2))`, with `|K(q)| ≤ 1`, and `K` does
not admit a continuous extension across `Σ(x) = {0}` on any open neighborhood `V` of `0`. -/
theorem cuspidalLips_gaussCurv_bounded_non_extendable :
    (∀ {q : ℝ²}, q ≠ 0 →
      tmbGaussCurv cuspidalLips cuspidalLipsTmb q =
        -4 * (q 1) ^ 2 /
          ((4 * (q 0) ^ 2 * (q 1) ^ 4 + 4 * (q 1) ^ 2 + 1) ^ 2 * ((q 0) ^ 2 + 6 * (q 1) ^ 2))) ∧
    (∀ {q : ℝ²}, q ≠ 0 → |tmbGaussCurv cuspidalLips cuspidalLipsTmb q| ≤ 1) ∧
    (∀ V : Set ℝ², IsOpen V → (0 : ℝ²) ∈ V →
      ¬HasContinuousExtensionOn (tmbGaussCurv cuspidalLips cuspidalLipsTmb)
        (singularSet cuspidalLips) V) := by
  have hlam_pos_of_ne : ∀ {q : ℝ²}, q ≠ 0 → 0 < (q 0) ^ 2 + 6 * (q 1) ^ 2 := by
    intro q hq
    by_contra hle; push Not at hle
    have h0 : q 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)])
    have h1 : q 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)])
    exact hq (by ext i; fin_cases i <;> assumption)
  have hK_eq : ∀ {q : ℝ²}, q ≠ 0 →
      tmbGaussCurv cuspidalLips cuspidalLipsTmb q =
        -4 * (q 1) ^ 2 /
          ((4 * (q 0) ^ 2 * (q 1) ^ 4 + 4 * (q 1) ^ 2 + 1) ^ 2 * ((q 0) ^ 2 + 6 * (q 1) ^ 2)) := by
    intro q hq
    have hlp : 0 < tmbDensity cuspidalLips cuspidalLipsTmb q := by
      rw [cuspidalLips_tmbDensity]; exact hlam_pos_of_ne hq
    have hrel := cuspidalLips_isTmb.tmbRelCurv_eq_mul_of_tmbDensity_ne_zero (mem_univ q) hlp.ne'
    rw [cuspidalLips_tmbRelCurv, cuspidalLips_tmbDensity] at hrel
    have hd1 : 0 < (4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1) ^ 2 := by positivity
    have hd2 : 0 < q 0 ^ 2 + 6 * q 1 ^ 2 := hlam_pos_of_ne hq
    rw [eq_div_iff (mul_pos hd1 hd2).ne']
    have hmul : -4 * q 1 ^ 2 = (q 0 ^ 2 + 6 * q 1 ^ 2) *
        tmbGaussCurv cuspidalLips cuspidalLipsTmb q *
        (4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1) ^ 2 := by
      rw [← hrel, div_mul_cancel₀ _ hd1.ne']
    linarith
  refine ⟨fun hq ↦ hK_eq hq, fun {q} hq ↦ ?_, fun V hV h0V ⟨g, hg_cont, hg_eq⟩ ↦ ?_⟩
  · rw [hK_eq hq, abs_div]
    have hd1 : 0 < (4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1) ^ 2 := by positivity
    have hd2 : 0 < q 0 ^ 2 + 6 * q 1 ^ 2 := hlam_pos_of_ne hq
    have hden_pos : 0 < (4 * (q 0) ^ 2 * (q 1) ^ 4 + 4 * (q 1) ^ 2 + 1) ^ 2 *
        ((q 0) ^ 2 + 6 * (q 1) ^ 2) := mul_pos hd1 hd2
    rw [abs_of_pos hden_pos, div_le_one hden_pos]
    have hnum : |-4 * (q 1) ^ 2| = 4 * (q 1) ^ 2 := by
      rw [abs_of_nonpos (by nlinarith [sq_nonneg (q 1)])]; ring
    rw [hnum]
    have hq1_4 : (q 1) ^ 4 = ((q 1) ^ 2) ^ 2 := by ring
    have h1 : 1 ≤ (4 * (q 0) ^ 2 * (q 1) ^ 4 + 4 * (q 1) ^ 2 + 1) ^ 2 := by
      rw [hq1_4]
      nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg ((q 1) ^ 2),
        mul_nonneg (sq_nonneg (q 0)) (sq_nonneg ((q 1) ^ 2))]
    have h2 : 4 * (q 1) ^ 2 ≤ (q 0) ^ 2 + 6 * (q 1) ^ 2 := by
      nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    nlinarith [sq_nonneg (q 1)]
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV 0 h0V
    have hreg : ∀ q : ℝ², q ≠ 0 → q ∉ singularSet cuspidalLips := by
      intro q hq hsing
      have h0 := (cuspidalLips_isTmb.isFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero
        (mem_univ q)).mp hsing
      rw [cuspidalLips_isTmb.signedAreaDensity_eq_zero_iff (mem_univ q),
        cuspidalLips_tmbDensity] at h0
      linarith [hlam_pos_of_ne hq]
    let γ₁ : ℝ → ℝ² := fun t ↦ (toLp 2 ![t, 0] : ℝ²)
    let γ₂ : ℝ → ℝ² := fun t ↦ (toLp 2 ![0, t] : ℝ²)
    have hγ₁_cont : Continuous γ₁ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> continuity)
    have hγ₂_cont : Continuous γ₂ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> continuity)
    have hγ₁0 : γ₁ 0 = 0 := by ext i; fin_cases i <;> simp [γ₁]
    have hγ₂0 : γ₂ 0 = 0 := by ext i; fin_cases i <;> simp [γ₂]
    have hg0_cont : ContinuousAt g (0 : ℝ²) := hg_cont.continuousAt (hV.mem_nhds h0V)
    have hlim1 : Tendsto (fun t ↦ g (γ₁ t)) (𝓝[≠] (0 : ℝ)) (𝓝 (g 0)) := by
      have hc : ContinuousAt (fun t ↦ g (γ₁ t)) (0 : ℝ) :=
        hg0_cont.comp_of_eq (hγ₁_cont.continuousAt (x := (0 : ℝ))) hγ₁0
      rw [← hγ₁0]
      exact hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))
    have hlim2 : Tendsto (fun t ↦ g (γ₂ t)) (𝓝[≠] (0 : ℝ)) (𝓝 (g 0)) := by
      have hc : ContinuousAt (fun t ↦ g (γ₂ t)) (0 : ℝ) :=
        hg0_cont.comp_of_eq (hγ₂_cont.continuousAt (x := (0 : ℝ))) hγ₂0
      rw [← hγ₂0]
      exact hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))
    have hlim1_zero : Tendsto (fun t ↦ g (γ₁ t)) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr_pos),
        self_mem_nhdsWithin] with t htB ht0
      have hne : γ₁ t ≠ 0 := fun h ↦ ht0 (by
        have := congrArg (fun z : ℝ² ↦ z 0) h; simpa [γ₁] using this)
      have hmemB : γ₁ t ∈ Metric.ball (0 : ℝ²) r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : γ₁ t - 0 = t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          ext i; fin_cases i <;> simp [γ₁]
        rw [hdiff, norm_smul, Real.norm_eq_abs]; simp
        simpa [Real.dist_eq] using htB
      rw [hg_eq (γ₁ t) ⟨hr_sub hmemB, hreg (γ₁ t) hne⟩, hK_eq hne]
      simp [γ₁]
    have hlim2_val : Tendsto (fun t ↦ g (γ₂ t)) (𝓝[≠] 0) (𝓝 (-2 / 3)) := by
      have hcont_f : ContinuousAt (fun t : ℝ ↦ -2 / (3 * (4 * t ^ 2 + 1) ^ 2)) 0 := by
        fun_prop (disch := norm_num)
      have hval0 : (-2 : ℝ) / (3 * (4 * (0 : ℝ) ^ 2 + 1) ^ 2) = -2 / 3 := by norm_num
      rw [← hval0]
      refine (hcont_f.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr_pos),
        self_mem_nhdsWithin] with t htB ht0
      have hne : γ₂ t ≠ 0 := fun h ↦ ht0 (by
        have := congrArg (fun z : ℝ² ↦ z 1) h; simpa [γ₂] using this)
      have hmemB : γ₂ t ∈ Metric.ball (0 : ℝ²) r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : γ₂ t - 0 = t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
          ext i; fin_cases i <;> simp [γ₂]
        rw [hdiff, norm_smul, Real.norm_eq_abs]; simp
        simpa [Real.dist_eq] using htB
      rw [hg_eq (γ₂ t) ⟨hr_sub hmemB, hreg (γ₂ t) hne⟩, hK_eq hne]
      have ht_ne : (t : ℝ) ≠ 0 := ht0
      have h0 : γ₂ t 0 = 0 := rfl
      have h1 : γ₂ t 1 = t := rfl
      rw [h0, h1]
      field_simp [ht_ne]; ring
    linarith [tendsto_nhds_unique hlim1 hlim1_zero, tendsto_nhds_unique hlim2 hlim2_val]

/-! ### 2. Example 4.2 (`\label{ex2}`): Extendable Gaussian Curvature & Ideal Membership -/

/-- Wavefront `x_k(u, v) = (u, sin(ku) v^{k+1}/(k+1), sin(ku) v^{k+2}/(k+2))` (Example 4.2). -/
def ex48Map (k : ℕ) (q : ℝ²) : ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![q 0, Real.sin ((k : ℝ) * q 0) * (q 1) ^ (k + 1) / ((k : ℝ) + 1),
      Real.sin ((k : ℝ) * q 0) * (q 1) ^ (k + 2) / ((k : ℝ) + 2)]

/-- Tangent moving base `Ω` of `ex48Map k`. -/
def ex48Tmb (k : ℕ) (q : ℝ²) : Fin 2 → ℝ³ :=
  ![(EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![1, Real.cos ((k : ℝ) * q 0) * (k : ℝ) * (q 1) ^ (k + 1) / ((k : ℝ) + 1),
        Real.cos ((k : ℝ) * q 0) * (k : ℝ) * (q 1) ^ (k + 2) / ((k : ℝ) + 2)],
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, q 1]]

private lemma ex48_partials (k : ℕ) (q : ℝ²) :
    partialU (ex48Map k) q = ex48Tmb k q 0 ∧
      partialV (ex48Map k) q = (Real.sin ((k : ℝ) * q 0) * q 1 ^ k) • ex48Tmb k q 1 := by
  have hku_diff : Differentiable ℝ (fun r : ℝ² ↦ (k : ℝ) * r 0) := by fun_prop
  have hsin_diff : Differentiable ℝ (fun r : ℝ² ↦ Real.sin ((k : ℝ) * r 0)) := by fun_prop
  have hd0 : Differentiable ℝ (fun r : ℝ² ↦ r 0) := diff_coord0
  have hd1 : Differentiable ℝ
      (fun r : ℝ² ↦ Real.sin ((k : ℝ) * r 0) * r 1 ^ (k + 1) / ((k : ℝ) + 1)) := by fun_prop
  have hd2 : Differentiable ℝ
      (fun r : ℝ² ↦ Real.sin ((k : ℝ) * r 0) * r 1 ^ (k + 2) / ((k : ℝ) + 2)) := by fun_prop
  have hsin_u : partialU (fun r : ℝ² ↦ Real.sin ((k : ℝ) * r 0)) q =
      Real.cos ((k : ℝ) * q 0) * (k : ℝ) := by
    rw [partialU_comp_real (Real.hasDerivAt_sin ((k : ℝ) * q 0)) (hku_diff q),
      partialU_mul (by fun_prop) (by fun_prop), partialU_const,
      partialU_coord0]; ring
  have hsin_v : partialV (fun r : ℝ² ↦ Real.sin ((k : ℝ) * r 0)) q = 0 := by
    rw [partialV_comp_real (Real.hasDerivAt_sin ((k : ℝ) * q 0)) (hku_diff q),
      partialV_mul (by fun_prop) (by fun_prop), partialV_const,
      partialV_coord0]; ring
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2_ne : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hmap : ex48Map k = fun r : ℝ² ↦ (toLp 2
      ![r 0, Real.sin ((k : ℝ) * r 0) * r 1 ^ (k + 1) / ((k : ℝ) + 1),
        Real.sin ((k : ℝ) * r 0) * r 1 ^ (k + 2) / ((k : ℝ) + 2)] : ℝ³) := rfl
  have hw0 : ex48Tmb k q 0 = (toLp 2
      ![1, Real.cos ((k : ℝ) * q 0) * (k : ℝ) * (q 1) ^ (k + 1) / ((k : ℝ) + 1),
        Real.cos ((k : ℝ) * q 0) * (k : ℝ) * (q 1) ^ (k + 2) / ((k : ℝ) + 2)] : ℝ³) := rfl
  have hw1 : ex48Tmb k q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
  refine ⟨?_, ?_⟩
  · rw [hmap, partialU_toLp3 hd0 hd1 hd2, hw0]
    apply toLp3_ext
    · change partialU (fun r : ℝ² ↦ r 0) q = 1
      exact partialU_coord0 q
    · change partialU (fun r : ℝ² ↦ Real.sin ((k : ℝ) * r 0) * r 1 ^ (k + 1) / ((k : ℝ) + 1)) q =
        Real.cos ((k : ℝ) * q 0) * (k : ℝ) * (q 1) ^ (k + 1) / ((k : ℝ) + 1)
      simp only [div_eq_mul_inv]
      rw [partialU_mul (by fun_prop) (by fun_prop),
        partialU_const,
        partialU_mul (by fun_prop) (by fun_prop), hsin_u,
        partialU_pow diff_coord1 (k + 1) q, partialU_coord1]
      field_simp [hk1_ne]; ring
    · change partialU (fun r : ℝ² ↦ Real.sin ((k : ℝ) * r 0) * r 1 ^ (k + 2) / ((k : ℝ) + 2)) q =
        Real.cos ((k : ℝ) * q 0) * (k : ℝ) * (q 1) ^ (k + 2) / ((k : ℝ) + 2)
      simp only [div_eq_mul_inv]
      rw [partialU_mul (by fun_prop) (by fun_prop),
        partialU_const,
        partialU_mul (by fun_prop) (by fun_prop), hsin_u,
        partialU_pow diff_coord1 (k + 2) q, partialU_coord1]
      field_simp [hk2_ne]; ring
  · rw [hmap, partialV_toLp3 hd0 hd1 hd2, hw1]
    apply toLp3_ext
    · change partialV (fun r : ℝ² ↦ r 0) q = (Real.sin ((k : ℝ) * q 0) * q 1 ^ k) * 0
      rw [partialV_coord0]; ring
    · change partialV (fun r : ℝ² ↦ Real.sin ((k : ℝ) * r 0) * r 1 ^ (k + 1) / ((k : ℝ) + 1)) q =
        (Real.sin ((k : ℝ) * q 0) * q 1 ^ k) * 1
      simp only [div_eq_mul_inv]
      rw [partialV_mul (by fun_prop) (by fun_prop),
        partialV_const,
        partialV_mul (by fun_prop) (by fun_prop), hsin_v,
        partialV_pow diff_coord1 (k + 1) q, partialV_coord1]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [hk1_ne]; ring
    · change partialV (fun r : ℝ² ↦ Real.sin ((k : ℝ) * r 0) * r 1 ^ (k + 2) / ((k : ℝ) + 2)) q =
        (Real.sin ((k : ℝ) * q 0) * q 1 ^ k) * q 1
      have hk2_sub : k + 2 - 1 = k + 1 := by omega
      simp only [div_eq_mul_inv]
      rw [partialV_mul (by fun_prop) (by fun_prop),
        partialV_const,
        partialV_mul (by fun_prop) (by fun_prop), hsin_v,
        partialV_pow diff_coord1 (k + 2) q, partialV_coord1, hk2_sub]
      simp only [Nat.cast_add]
      field_simp [hk2_ne]; ring

private lemma tmbCross_ex48Tmb (k : ℕ) (q : ℝ²) :
    tmbCross (ex48Tmb k) q = (toLp 2
      ![Real.cos ((k : ℝ) * q 0) * (k : ℝ) * q 1 ^ (k + 2) *
          (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)),
        -q 1, 1] : ℝ³) := by
  rw [tmbCross_def]
  have hw0 : ex48Tmb k q 0 = (toLp 2
      ![1, Real.cos ((k : ℝ) * q 0) * (k : ℝ) * (q 1) ^ (k + 1) / ((k : ℝ) + 1),
        Real.cos ((k : ℝ) * q 0) * (k : ℝ) * (q 1) ^ (k + 2) / ((k : ℝ) + 2)] : ℝ³) := rfl
  have hw1 : ex48Tmb k q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
  rw [hw0, hw1, cross3_toLp3]
  apply toLp3_ext
  · simp [pow_succ]; ring
  · simp
  · simp

private lemma ex48_isTmb (k : ℕ) :
    IsTangentMovingBaseOn (ex48Map k) (ex48Tmb k) Set.univ := by
  have hsin_cd : ContDiff ℝ ∞ (fun r : ℝ² ↦ Real.sin ((k : ℝ) * r 0)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_coord0)
  have hcos_cd : ContDiff ℝ ∞ (fun r : ℝ² ↦ Real.cos ((k : ℝ) * r 0)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_coord0)
  have hxd : ContDiff ℝ ∞ (ex48Map k) :=
    contDiff_toLp3 contDiff_coord0
      ((hsin_cd.mul (contDiff_coord1.pow (k + 1))).mul contDiff_const)
      ((hsin_cd.mul (contDiff_coord1.pow (k + 2))).mul contDiff_const)
  have hwd : ContDiff ℝ ∞ (ex48Tmb k) :=
    contDiff_frame2
      (contDiff_toLp3 contDiff_const
        (((hcos_cd.mul contDiff_const).mul (contDiff_coord1.pow (k + 1))).mul contDiff_const)
        (((hcos_cd.mul contDiff_const).mul (contDiff_coord1.pow (k + 2))).mul contDiff_const))
      (contDiff_toLp3 contDiff_const contDiff_const contDiff_coord1)
  refine ⟨isOpen_univ, hxd.contDiffOn, hwd.contDiffOn, fun q _ ↦ ?_⟩
  have hli : LinearIndependent ℝ (ex48Tmb k q) := by
    have heq : ex48Tmb k q = ![ex48Tmb k q 0, ex48Tmb k q 1] := by
      ext i; fin_cases i <;> rfl
    rw [heq]; refine linearIndependent_fin2_of_det2 (Or.inl ?_)
    simp [ex48Tmb]
  obtain ⟨hu, hv⟩ := ex48_partials k q
  exact ⟨hli,
    hu ▸ Submodule.subset_span ⟨0, rfl⟩,
    hv ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)⟩

/-- `tmbDensity (ex48Map k) (ex48Tmb k) q = sin(k u) v^k`. -/
theorem ex48_tmbDensity (k : ℕ) (q : ℝ²) :
    tmbDensity (ex48Map k) (ex48Tmb k) q = Real.sin ((k : ℝ) * q 0) * (q 1) ^ k := by
  obtain ⟨hu, hv⟩ := ex48_partials k q
  rw [tmbDensity_def, tmbLambda_eq_of_partial_eq (ex48_isTmb k) (mem_univ q)
    1 0 0 (Real.sin ((k : ℝ) * q 0) * q 1 ^ k) (by rw [hu]; module) (by rw [hv]; module),
    Matrix.det_fin_two]
  simp

private lemma ex48_tmbSecondForm (k : ℕ) (q : ℝ²) :
    tmbSecondForm (ex48Tmb k) q =
      -(√(‖tmbCross (ex48Tmb k) q‖ ^ 2))⁻¹ •
        !![-Real.sin ((k : ℝ) * q 0) * (k : ℝ) ^ 2 * q 1 ^ (k + 2) *
            (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)), 0;
           0, -1] := by
  let c : ℝ² → ℝ³ := tmbCross (ex48Tmb k)
  let d : ℝ² → ℝ := fun r ↦ ‖c r‖ ^ 2
  have hku_diff : Differentiable ℝ (fun r : ℝ² ↦ (k : ℝ) * r 0) := by fun_prop
  have hcos_u : partialU (fun r : ℝ² ↦ Real.cos ((k : ℝ) * r 0)) q =
      -Real.sin ((k : ℝ) * q 0) * (k : ℝ) := by
    rw [partialU_comp_real (Real.hasDerivAt_cos ((k : ℝ) * q 0)) (hku_diff q),
      partialU_mul (by fun_prop) (by fun_prop), partialU_const,
      partialU_coord0]; ring
  have hcos_v : partialV (fun r : ℝ² ↦ Real.cos ((k : ℝ) * r 0)) q = 0 := by
    rw [partialV_comp_real (Real.hasDerivAt_cos ((k : ℝ) * q 0)) (hku_diff q),
      partialV_mul (by fun_prop) (by fun_prop), partialV_const,
      partialV_coord0]; ring
  let α_c : ℝ := (k : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))
  have hc0 : Differentiable ℝ (fun r : ℝ² ↦ Real.cos ((k : ℝ) * r 0) * α_c * r 1 ^ (k + 2)) := by
    fun_prop
  have hc1 : Differentiable ℝ (fun r : ℝ² ↦ -r 1) := by fun_prop
  have hc_fun : c = fun r : ℝ² ↦ (toLp 2
      ![Real.cos ((k : ℝ) * r 0) * α_c * r 1 ^ (k + 2), -r 1, 1] : ℝ³) := by
    funext r
    change tmbCross (ex48Tmb k) r = _
    rw [tmbCross_ex48Tmb]
    apply toLp3_ext
    · simp [α_c]; ring
    · simp
    · simp
  have hc_diff : Differentiable ℝ c := by
    rw [hc_fun]; exact diff_toLp3 hc0 hc1 (differentiable_const _)
  have hd_fun : d = fun r ↦ (Real.cos ((k : ℝ) * r 0) * α_c * r 1 ^ (k + 2)) ^ 2 +
      (-r 1) ^ 2 + 1 ^ 2 := by
    funext r
    change ‖tmbCross (ex48Tmb k) r‖ ^ 2 = _
    rw [tmbCross_ex48Tmb, norm_toLp3_eq_sqrt, Real.sq_sqrt (by positivity)]; dsimp [α_c]; ring
  have hd_diff : Differentiable ℝ d := by
    rw [hd_fun]; fun_prop
  have hd_pos_q : 0 < d q := by
    rw [hd_fun]; positivity
  rw [tmbSecondForm_eq_of_cross (fun _ ↦ rfl) (hc_diff q) (fun _ ↦ rfl) (hd_diff q) hd_pos_q]
  have hcu : partialU c q = (toLp 2
      ![-Real.sin ((k : ℝ) * q 0) * (k : ℝ) * α_c * q 1 ^ (k + 2), 0, 0] : ℝ³) := by
    rw [hc_fun, partialU_toLp3 hc0 hc1 (differentiable_const _)]
    apply toLp3_ext
    · change partialU (fun r : ℝ² ↦ Real.cos ((k : ℝ) * r 0) * α_c * r 1 ^ (k + 2)) q =
        -Real.sin ((k : ℝ) * q 0) * (k : ℝ) * α_c * q 1 ^ (k + 2)
      rw [partialU_mul (by fun_prop) (by fun_prop),
        partialU_mul (by fun_prop) (by fun_prop),
        partialU_const, hcos_u, partialU_pow diff_coord1 (k + 2) q, partialU_coord1]; ring
    · change partialU (fun r : ℝ² ↦ -r 1) q = 0
      rw [partialU_neg, partialU_coord1]; ring
    · change partialU (fun _ : ℝ² ↦ (1 : ℝ)) q = 0
      exact partialU_const 1 q
  have hcv : partialV c q = (toLp 2
      ![Real.cos ((k : ℝ) * q 0) * α_c * ((k + 2 : ℕ) : ℝ) * q 1 ^ (k + 1), -1, 0] : ℝ³) := by
    rw [hc_fun, partialV_toLp3 hc0 hc1 (differentiable_const _)]
    apply toLp3_ext
    · change partialV (fun r : ℝ² ↦ Real.cos ((k : ℝ) * r 0) * α_c * r 1 ^ (k + 2)) q =
        Real.cos ((k : ℝ) * q 0) * α_c * ((k + 2 : ℕ) : ℝ) * q 1 ^ (k + 1)
      have hk2_sub : k + 2 - 1 = k + 1 := by omega
      rw [partialV_mul (by fun_prop) (by fun_prop),
        partialV_mul (by fun_prop) (by fun_prop),
        partialV_const, hcos_v, partialV_pow diff_coord1 (k + 2) q, partialV_coord1, hk2_sub]
      ring
    · change partialV (fun r : ℝ² ↦ -r 1) q = -1
      rw [partialV_neg, partialV_coord1]
    · change partialV (fun _ : ℝ² ↦ (1 : ℝ)) q = 0
      exact partialV_const 1 q
  have hw0 : ex48Tmb k q 0 = (toLp 2
      ![1, Real.cos ((k : ℝ) * q 0) * (k : ℝ) * (q 1) ^ (k + 1) / ((k : ℝ) + 1),
        Real.cos ((k : ℝ) * q 0) * (k : ℝ) * (q 1) ^ (k + 2) / ((k : ℝ) + 2)] : ℝ³) := rfl
  have hw1 : ex48Tmb k q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
  rw [hcu, hcv]
  congr 1; ext i j
  fin_cases i <;> fin_cases j
  · change inner ℝ (ex48Tmb k q 0)
        (toLp 2 ![-Real.sin ((k : ℝ) * q 0) * (k : ℝ) * α_c * q 1 ^ (k + 2), 0, 0]) =
      -Real.sin ((k : ℝ) * q 0) * (k : ℝ) ^ 2 * q 1 ^ (k + 2) *
        (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))
    rw [hw0, inner_toLp3]; dsimp [α_c]; ring
  · change inner ℝ (ex48Tmb k q 0)
        (toLp 2 ![Real.cos ((k : ℝ) * q 0) * α_c * ((k + 2 : ℕ) : ℝ) * q 1 ^ (k + 1), -1, 0]) = 0
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hw0, inner_toLp3]; dsimp [α_c]; field_simp [hk1, hk2]; push_cast; ring
  · change inner ℝ (ex48Tmb k q 1)
        (toLp 2 ![-Real.sin ((k : ℝ) * q 0) * (k : ℝ) * α_c * q 1 ^ (k + 2), 0, 0]) = 0
    rw [hw1, inner_toLp3]; ring
  · change inner ℝ (ex48Tmb k q 1)
        (toLp 2 ![Real.cos ((k : ℝ) * q 0) * α_c * ((k + 2 : ℕ) : ℝ) * q 1 ^ (k + 1), -1, 0]) = -1
    rw [hw1, inner_toLp3]; ring

/-- **Example 4.2 (`\label{ex2}`)**: for every `k ≥ 1`, `(ex48Map k, ex48Tmb k)` is a proper
wavefront on `ℝ²`, `K_Ω ∈ 𝔗_Ω(ℝ²)`, `II_{ij} ∈ 𝔗_Ω(ℝ²)` for all `i, j`, and `K` admits a
`C^∞` extension to `ℝ²` across `Σ(x_k)`. -/
theorem ex48_properties {k : ℕ} (hk : 1 ≤ k) :
    IsProperFrontOn (ex48Map k) (ex48Tmb k) Set.univ ∧
    InPrincipalIdealOn (tmbRelCurv (ex48Tmb k)) (tmbDensity (ex48Map k) (ex48Tmb k)) Set.univ ∧
    HasSmoothExtensionOn (tmbGaussCurv (ex48Map k) (ex48Tmb k)) (singularSet (ex48Map k))
      Set.univ ∧
    ∀ i j : Fin 2, InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm (ex48Map k) (ex48Tmb k) q i j)
      (tmbDensity (ex48Map k) (ex48Tmb k)) Set.univ := by
  have hw := ex48_isTmb k
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdense : (Set.univ : Set ℝ²) ⊆ closure (Set.univ \ singularSet (ex48Map k)) := by
    intro q _
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 4) (1 / (2 * (k : ℝ)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hsin_ne : Real.sin ((k : ℝ) * q 0) ≠ 0 ∨ Real.sin ((k : ℝ) * (q 0 + δ)) ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hsub := Real.sin_sub_sin ((k : ℝ) * (q 0 + δ)) ((k : ℝ) * q 0)
      rw [hboth.1, hboth.2, sub_zero] at hsub
      have harg1 : ((k : ℝ) * (q 0 + δ) - (k : ℝ) * q 0) / 2 = (k : ℝ) * δ / 2 := by ring
      have harg2 : ((k : ℝ) * (q 0 + δ) + (k : ℝ) * q 0) / 2 = (k : ℝ) * q 0 + (k : ℝ) * δ / 2 := by
        ring
      rw [harg1, harg2] at hsub
      rcases mul_eq_zero.mp hsub.symm with h1 | hcos0
      · rcases mul_eq_zero.mp h1 with h2 | hsin0
        · norm_num at h2
        · have hpos1 : 0 < (k : ℝ) * δ / 2 := by positivity
          have hlt1 : (k : ℝ) * δ / 2 < Real.pi := by
            have hm : δ ≤ 1 / (2 * (k : ℝ)) := min_le_right _ _
            have hle : (k : ℝ) * δ / 2 ≤ 1 / 4 := by
              calc
                (k : ℝ) * δ / 2 ≤ (k : ℝ) * (1 / (2 * (k : ℝ))) / 2 := by gcongr
                _ = 1 / 4 := by field_simp [hk_ne]; norm_num
            linarith [Real.two_le_pi]
          exact (Real.sin_pos_of_pos_of_lt_pi hpos1 hlt1).ne' hsin0
      · have hsin_sq : Real.sin ((k : ℝ) * q 0) ^ 2 + Real.cos ((k : ℝ) * q 0) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq _
        rw [hboth.1] at hsin_sq
        have hcos_ne : Real.cos ((k : ℝ) * q 0) ≠ 0 := fun hc0 ↦ by
          rw [hc0] at hsin_sq; norm_num at hsin_sq
        have hadd := Real.cos_add ((k : ℝ) * q 0) ((k : ℝ) * δ / 2)
        rw [hcos0] at hadd
        have hpos1 : 0 < (k : ℝ) * δ / 2 := by positivity
        have hlt1 : (k : ℝ) * δ / 2 < Real.pi / 2 := by
          have hm : δ ≤ 1 / (2 * (k : ℝ)) := min_le_right _ _
          have hle : (k : ℝ) * δ / 2 ≤ 1 / 4 := by
            calc
              (k : ℝ) * δ / 2 ≤ (k : ℝ) * (1 / (2 * (k : ℝ))) / 2 := by gcongr
              _ = 1 / 4 := by field_simp [hk_ne]; norm_num
          linarith [Real.two_le_pi]
        have hcos_p : 0 < Real.cos ((k : ℝ) * δ / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt1⟩
        have h1 : Real.cos ((k : ℝ) * q 0) * Real.cos ((k : ℝ) * δ / 2) =
            Real.sin ((k : ℝ) * q 0) * Real.sin ((k : ℝ) * δ / 2) := by linarith
        rw [hboth.1, zero_mul] at h1
        exact mul_ne_zero hcos_ne hcos_p.ne' h1
    let u₁ : ℝ := if Real.sin ((k : ℝ) * q 0) = 0 then q 0 + δ else q 0
    let v₁ : ℝ := if q 1 = 0 then ε / 4 else q 1
    let r : ℝ² := (toLp 2 ![u₁, v₁] : ℝ²)
    have hu₁_sin : Real.sin ((k : ℝ) * u₁) ≠ 0 := by
      dsimp [u₁]; split_ifs with h
      · exact hsin_ne.resolve_left (not_not.mpr h)
      · exact h
    have hv₁_ne : v₁ ≠ 0 := by dsimp [v₁]; split_ifs with h <;> simp [h, hε.ne']
    have hr_reg : r ∈ Set.univ \ singularSet (ex48Map k) := by
      rw [mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ r), ex48_tmbDensity]
      have hr0 : r 0 = u₁ := rfl
      have hr1 : r 1 = v₁ := rfl
      rw [hr0, hr1]
      exact mul_ne_zero hu₁_sin (pow_ne_zero k hv₁_ne)
    refine ⟨r, hr_reg, ?_⟩
    have hdiff : q - r = (q 0 - u₁) • EuclideanSpace.single 0 1 +
        (q 1 - v₁) • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp [r, u₁, v₁]
    have hq0 : |q 0 - u₁| ≤ ε / 4 := by
      dsimp [u₁]; split_ifs with h
      · rw [show q 0 - (q 0 + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
        exact min_le_left _ _
      · simp; linarith
    have hq1 : |q 1 - v₁| ≤ ε / 4 := by
      dsimp [v₁]; split_ifs with h
      · simp [h, abs_of_pos (by linarith : 0 < ε / 4)]
      · simp; linarith
    rw [dist_eq_norm, hdiff]
    calc
      ‖(q 0 - u₁) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (q 1 - v₁) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖
        ≤ ‖(q 0 - u₁) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ +
            ‖(q 1 - v₁) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ := norm_add_le _ _
      _ = |q 0 - u₁| + |q 1 - v₁| := by simp [norm_smul]
      _ ≤ ε / 4 + ε / 4 := add_le_add hq0 hq1
      _ < ε := by linarith
  have hfront : IsFrontOn (ex48Map k) (tmbNormal (ex48Tmb k)) Set.univ := by
    rw [isFrontOn_iff_relCurvs_ne_zero hw]
    intro q ⟨_, hqsing⟩
    right
    have hlam0 : tmbDensity (ex48Map k) (ex48Tmb k) q = 0 :=
      (hw.signedAreaDensity_eq_zero_iff (mem_univ q)).mp
        ((hw.isFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero (mem_univ q)).mp hqsing)
    have hL : tmbLambda (ex48Map k) (ex48Tmb k) q = !![1, 0; 0, 0] := by
      obtain ⟨hu, hv⟩ := ex48_partials k q
      rw [ex48_tmbDensity] at hlam0
      rw [tmbLambda_eq_of_partial_eq hw (mem_univ q) 1 0 0 0
        (by rw [hu]; module) (by rw [hv, hlam0]; simp)]
    have hdetI_pos : 0 < (tmbFirstForm (ex48Tmb k) q).det :=
      (hw.tmbFirstForm_posDef (mem_univ q)).det_pos
    have hI00_pos : 0 < tmbFirstForm (ex48Tmb k) q 0 0 := by
      have hw0_ne : ex48Tmb k q 0 ≠ 0 := fun h0 ↦ by
        have := congrArg (fun v : ℝ³ ↦ v 0) h0; simp [ex48Tmb] at this
      rw [tmbFirstForm_apply, real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw0_ne)
    have hd_pos : 0 < ‖tmbCross (ex48Tmb k) q‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hw.tmbCross_ne_zero (mem_univ q)))
    have hsq_pos : 0 < √(‖tmbCross (ex48Tmb k) q‖ ^ 2) := Real.sqrt_pos.mpr hd_pos
    rw [tmbRelMeanCurv_of_diag hw (mem_univ q) 1 0
      (-(√(‖tmbCross (ex48Tmb k) q‖ ^ 2))⁻¹)
      (-Real.sin ((k : ℝ) * q 0) * (k : ℝ) ^ 2 * q 1 ^ (k + 2) *
        (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) (-1) hL (ex48_tmbSecondForm k q)]
    have hval : (1 / 2) * -(√(‖tmbCross (ex48Tmb k) q‖ ^ 2))⁻¹ *
        (tmbFirstForm (ex48Tmb k) q).det⁻¹ *
        (-Real.sin ((k : ℝ) * q 0) * (k : ℝ) ^ 2 * q 1 ^ (k + 2) *
          (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) * tmbFirstForm (ex48Tmb k) q 1 1 * 0 +
          (-1) * tmbFirstForm (ex48Tmb k) q 0 0 * 1) =
        (1 / 2) * (√(‖tmbCross (ex48Tmb k) q‖ ^ 2))⁻¹ *
          (tmbFirstForm (ex48Tmb k) q).det⁻¹ * tmbFirstForm (ex48Tmb k) q 0 0 := by ring
    rw [hval]
    positivity
  let d : ℝ² → ℝ := fun q ↦
    (Real.cos ((k : ℝ) * q 0) * (k : ℝ) * q 1 ^ (k + 2) *
      (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) ^ 2 + (-q 1) ^ 2 + 1 ^ 2
  have hd_eq : ∀ q : ℝ², ‖tmbCross (ex48Tmb k) q‖ ^ 2 = d q := fun q ↦ by
    rw [tmbCross_ex48Tmb, norm_toLp3_eq_sqrt, Real.sq_sqrt (by positivity)]
  have hd_pos : ∀ q : ℝ², 0 < d q := fun q ↦ by dsimp [d]; positivity
  have hd_cd : ContDiff ℝ ∞ d := by
    have hcos_cd : ContDiff ℝ ∞ (fun r : ℝ² ↦ Real.cos ((k : ℝ) * r 0)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_coord0)
    dsimp [d]
    exact ((((hcos_cd.mul contDiff_const).mul (contDiff_coord1.pow (k + 2))).mul
      contDiff_const).pow 2).add (contDiff_coord1.neg.pow 2) |>.add contDiff_const
  let c₀ : ℝ := (k : ℝ) ^ 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))
  let φK : ℝ² → ℝ := fun q ↦ c₀ * q 1 ^ 2 / d q ^ 2
  have hφK_cd : ContDiffOn ℝ ∞ φK Set.univ :=
    (contDiff_const.mul (contDiff_coord1.pow 2)).contDiffOn.div
      (hd_cd.pow 2).contDiffOn (fun q _ ↦ pow_ne_zero 2 (hd_pos q).ne')
  have hKΩ_eq : ∀ q : ℝ², tmbRelCurv (ex48Tmb k) q =
      φK q * tmbDensity (ex48Map k) (ex48Tmb k) q := by
    intro q
    have hdetI : (tmbFirstForm (ex48Tmb k) q).det = d q := by
      have hw0 : ex48Tmb k q 0 = (toLp 2
          ![1, Real.cos ((k : ℝ) * q 0) * (k : ℝ) * (q 1) ^ (k + 1) / ((k : ℝ) + 1),
            Real.cos ((k : ℝ) * q 0) * (k : ℝ) * (q 1) ^ (k + 2) / ((k : ℝ) + 2)] : ℝ³) := rfl
      have hw1 : ex48Tmb k q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
      rw [Matrix.det_fin_two]; dsimp [d]
      change inner ℝ (ex48Tmb k q 0) (ex48Tmb k q 0) *
          inner ℝ (ex48Tmb k q 1) (ex48Tmb k q 1) -
        inner ℝ (ex48Tmb k q 0) (ex48Tmb k q 1) *
          inner ℝ (ex48Tmb k q 1) (ex48Tmb k q 0) = _
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      simp only [hw0, hw1, inner_toLp3, pow_succ]
      field_simp [hk1, hk2]; ring
    have hsq2 : √(d q) ^ 2 = d q := Real.sq_sqrt (hd_pos q).le
    have hsq_ne : √(d q) ≠ 0 := Real.sqrt_ne_zero'.mpr (hd_pos q)
    rw [tmbRelCurv_eq_det_tmbSecondForm_div hw (mem_univ q), ex48_tmbSecondForm, hd_eq,
      ex48_tmbDensity, hdetI, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
    change (-(√(d q))⁻¹) ^ 2 *
        ((-Real.sin ((k : ℝ) * q 0) * (k : ℝ) ^ 2 * q 1 ^ (k + 2) *
          (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) * (-1) - 0 * 0) / d q =
      c₀ * q 1 ^ 2 / d q ^ 2 * (Real.sin ((k : ℝ) * q 0) * q 1 ^ k)
    dsimp [c₀]
    rw [pow_add]
    field_simp [(hd_pos q).ne', hsq_ne]
    rw [hsq2]; ring
  have hK_ext : HasSmoothExtensionOn (tmbGaussCurv (ex48Map k) (ex48Tmb k))
      (singularSet (ex48Map k)) Set.univ := by
    refine ⟨φK, hφK_cd, fun q hq ↦ ?_⟩
    have hlam_ne : tmbDensity (ex48Map k) (ex48Tmb k) q ≠ 0 :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ q)).mp hq
    have hrel := hw.tmbRelCurv_eq_mul_of_tmbDensity_ne_zero (mem_univ q) hlam_ne
    rw [hKΩ_eq q] at hrel
    exact mul_left_cancel₀ hlam_ne ((mul_comm _ _).trans hrel)
  refine ⟨⟨⟨hw, hdense⟩, hfront⟩, ⟨φK, hφK_cd, fun q _ ↦ hKΩ_eq q⟩, hK_ext, fun i j ↦ ?_⟩
  have hL (q : ℝ²) : tmbLambda (ex48Map k) (ex48Tmb k) q =
      !![1, 0; 0, tmbDensity (ex48Map k) (ex48Tmb k) q] := by
    obtain ⟨hu, hv⟩ := ex48_partials k q
    rw [ex48_tmbDensity, tmbLambda_eq_of_partial_eq hw (mem_univ q)
      1 0 0 (Real.sin ((k : ℝ) * q 0) * q 1 ^ k) (by rw [hu]; module) (by rw [hv]; module)]
  have hsqrt_cd : ContDiffOn ℝ ∞ (fun q ↦ √(d q)) Set.univ := fun q _ ↦
    ((Real.contDiffAt_sqrt (hd_pos q).ne').comp q hd_cd.contDiffAt).contDiffWithinAt
  fin_cases i <;> fin_cases j
  · refine ⟨fun q ↦ c₀ * q 1 ^ 2 / √(d q),
      (contDiff_const.mul (contDiff_coord1.pow 2)).contDiffOn.div
        hsqrt_cd (fun q _ ↦ Real.sqrt_ne_zero'.mpr (hd_pos q)),
      fun q _ ↦ ?_⟩
    change tmbSurfaceSecondForm (ex48Map k) (ex48Tmb k) q 0 0 =
      (c₀ * q 1 ^ 2 / √(d q)) * tmbDensity (ex48Map k) (ex48Tmb k) q
    rw [(fundamentalForms_decomp hw (mem_univ q)).2, hL, ex48_tmbSecondForm, hd_eq,
      ex48_tmbDensity, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    dsimp [c₀]
    rw [pow_add]
    field_simp [Real.sqrt_ne_zero'.mpr (hd_pos q)]
    ring
  · refine ⟨fun _ ↦ 0, contDiffOn_const, fun q _ ↦ ?_⟩
    change tmbSurfaceSecondForm (ex48Map k) (ex48Tmb k) q 0 1 =
      0 * tmbDensity (ex48Map k) (ex48Tmb k) q
    rw [(fundamentalForms_decomp hw (mem_univ q)).2, hL, ex48_tmbSecondForm,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · refine ⟨fun _ ↦ 0, contDiffOn_const, fun q _ ↦ ?_⟩
    change tmbSurfaceSecondForm (ex48Map k) (ex48Tmb k) q 1 0 =
      0 * tmbDensity (ex48Map k) (ex48Tmb k) q
    rw [(fundamentalForms_decomp hw (mem_univ q)).2, hL, ex48_tmbSecondForm,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · refine ⟨fun q ↦ (√(d q))⁻¹,
      hsqrt_cd.inv (fun q _ ↦ Real.sqrt_ne_zero'.mpr (hd_pos q)),
      fun q _ ↦ ?_⟩
    change tmbSurfaceSecondForm (ex48Map k) (ex48Tmb k) q 1 1 =
      (√(d q))⁻¹ * tmbDensity (ex48Map k) (ex48Tmb k) q
    rw [(fundamentalForms_decomp hw (mem_univ q)).2, hL, ex48_tmbSecondForm, hd_eq,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    ring


end

end Papers.arxiv_2011_09511
