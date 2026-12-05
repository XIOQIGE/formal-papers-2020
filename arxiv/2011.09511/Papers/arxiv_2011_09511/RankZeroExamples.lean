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

public import Papers.arxiv_2011_09511.RankOneExamples
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Concrete Wavefront Examples for Rank-0 Singularities (`arXiv:2011.09511v2`)

Formalizes the concrete rank-0 wavefront examples from Section 5 of T. A. Medina-Tejeda,
*Extendibility and boundedness of invariants on singularities of wavefronts* (`arXiv:2011.09511v2`),
verified under standard Lean axioms:

1. **Example 5.1 (rank-0 singularities and sign-constancy insufficiency)**:
   For $k \ge 2$ and $s \in \{1, -1\}$, $\mathbf{x}(u, v) = (u^k, s v^k, \frac{k}{k+1} u^{k+1} +
   s \frac{k}{k+1} v^{k+1})$ has a rank-0 singularity at $(0, 0)$ with
   $\lambda_\Omega = s k^2 u^{k-1} v^{k-1}$ and $K_\Omega = (1 + u^2 + v^2)^{-2}$; it is
   parallelly smoothable at $(0, 0)$ when $k$ is odd and $s = 1$, and not parallelly smoothable
   when $k$ is even or $s = -1$ (including $k$ odd, $s = -1$, where $\lambda_\Omega \le 0$ does not
   change sign).
2. **Example 5.2 (rank-0 singularity with $C^\infty$-extendable zero mean curvature)**:
   $\mathbf{x}(u, v) = (\frac{1}{2}\log(v^2 + 1) - \frac{1}{2}\log(u^2 + 1), \frac{uv}{v^2 + 1},
   \frac{uv^2}{v^2 + 1} - u + \arctan u)$ has a rank-0 singularity at $(0, 0)$ with
   $\lambda_\Omega = -\frac{u^2 + v^2}{(1 + u^2)(1 + v^2)^2}$, $H_\Omega \equiv 0$, and mean
   curvature $H$ admitting the constant $0$ $C^\infty$ extension across $\Sigma(\mathbf{x})$.

## Main declarations

- `Papers.arxiv_2011_09511.ex54Map`, `Papers.arxiv_2011_09511.ex54Tmb`,
  `Papers.arxiv_2011_09511.ex54_tmbLambda`, `Papers.arxiv_2011_09511.ex54_tmbDensity`,
  `Papers.arxiv_2011_09511.ex54_tmbRelCurv`, `Papers.arxiv_2011_09511.ex54_properties`.
- `Papers.arxiv_2011_09511.ex59Map`, `Papers.arxiv_2011_09511.ex59Tmb`,
  `Papers.arxiv_2011_09511.ex59_tmbLambda`, `Papers.arxiv_2011_09511.ex59_tmbMu`,
  `Papers.arxiv_2011_09511.ex59_tmbDensity`, `Papers.arxiv_2011_09511.ex59_tmbRelMeanCurv`,
  `Papers.arxiv_2011_09511.ex59_properties`.
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix Set Topology WaveFront WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2011_09511

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private calculus helpers for rank-0 explicit surfaces -/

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

private lemma diff_ofLp0 : Differentiable ℝ (fun q : ℝ² ↦ q.ofLp 0) :=
  diff_coord0

private lemma diff_ofLp1 : Differentiable ℝ (fun q : ℝ² ↦ q.ofLp 1) :=
  diff_coord1

attribute [local fun_prop] diff_coord0 diff_coord1 diff_ofLp0 diff_ofLp1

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

/-! ### 4. Example 5.1: Rank-0 Singularities and Sign-Constancy Insufficiency -/

/-- Rank-0 family `x_{k,s}(u, v) = (u^k, s v^k, \frac{k}{k+1} u^{k+1} + s \frac{k}{k+1} v^{k+1})`
(Example 5.1). -/
def ex54Map (k : ℕ) (s : ℝ) (q : ℝ²) : ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![(q 0) ^ k, s * (q 1) ^ k,
      (k : ℝ) / ((k : ℝ) + 1) * (q 0) ^ (k + 1) +
        s * (k : ℝ) / ((k : ℝ) + 1) * (q 1) ^ (k + 1)]

/-- Tangent moving base `Ω(u, v) = ((1, 0, u), (0, 1, v))` for `ex54Map` and `ex59Map`. -/
def ex54Tmb (q : ℝ²) : Fin 2 → ℝ³ :=
  ![(EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, q 0],
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, q 1]]

private lemma ex54_partials (k : ℕ) (s : ℝ) (q : ℝ²) :
    partialU (ex54Map k s) q = ((k : ℝ) * q 0 ^ (k - 1)) • ex54Tmb q 0 ∧
      partialV (ex54Map k s) q = (s * (k : ℝ) * q 1 ^ (k - 1)) • ex54Tmb q 1 := by
  have hd0 : Differentiable ℝ (fun r : ℝ² ↦ r 0 ^ k) := by fun_prop
  have hd1 : Differentiable ℝ (fun r : ℝ² ↦ s * r 1 ^ k) := by fun_prop
  have hd2 : Differentiable ℝ (fun r : ℝ² ↦
      (k : ℝ) / ((k : ℝ) + 1) * r 0 ^ (k + 1) +
        s * (k : ℝ) / ((k : ℝ) + 1) * r 1 ^ (k + 1)) := by fun_prop
  have hmap : ex54Map k s = fun r : ℝ² ↦ (toLp 2
      ![r 0 ^ k, s * r 1 ^ k,
        (k : ℝ) / ((k : ℝ) + 1) * r 0 ^ (k + 1) +
          s * (k : ℝ) / ((k : ℝ) + 1) * r 1 ^ (k + 1)] : ℝ³) := rfl
  have hw0 : ex54Tmb q 0 = (toLp 2 ![1, 0, q 0] : ℝ³) := rfl
  have hw1 : ex54Tmb q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
  refine ⟨?_, ?_⟩
  · rw [hmap, partialU_toLp3 hd0 hd1 hd2, hw0]
    apply toLp3_ext
    · change partialU (fun r : ℝ² ↦ r 0 ^ k) q = (k : ℝ) * q 0 ^ (k - 1) * 1
      rw [partialU_pow diff_coord0 k q, partialU_coord0]
    · change partialU (fun r : ℝ² ↦ s * r 1 ^ k) q = (k : ℝ) * q 0 ^ (k - 1) * 0
      rw [partialU_mul (by fun_prop) (by fun_prop), partialU_const,
        partialU_pow diff_coord1 k q, partialU_coord1]; ring
    · change partialU (fun r : ℝ² ↦
          (k : ℝ) / ((k : ℝ) + 1) * r 0 ^ (k + 1) +
            s * (k : ℝ) / ((k : ℝ) + 1) * r 1 ^ (k + 1)) q =
        (k : ℝ) * q 0 ^ (k - 1) * q 0
      rw [partialU_add (by fun_prop) (by fun_prop),
        partialU_mul (by fun_prop) (by fun_prop), partialU_mul (by fun_prop) (by fun_prop),
        partialU_const, partialU_const,
        partialU_pow diff_coord0 (k + 1) q, partialU_pow diff_coord1 (k + 1) q,
        partialU_coord0, partialU_coord1]
      cases k with
      | zero => simp
      | succ m =>
        have hm1 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
        field_simp [hm1]; ring
  · rw [hmap, partialV_toLp3 hd0 hd1 hd2, hw1]
    apply toLp3_ext
    · change partialV (fun r : ℝ² ↦ r 0 ^ k) q = s * (k : ℝ) * q 1 ^ (k - 1) * 0
      rw [partialV_pow diff_coord0 k q, partialV_coord0]; ring
    · change partialV (fun r : ℝ² ↦ s * r 1 ^ k) q = s * (k : ℝ) * q 1 ^ (k - 1) * 1
      rw [partialV_mul (by fun_prop) (by fun_prop), partialV_const,
        partialV_pow diff_coord1 k q, partialV_coord1]; ring
    · change partialV (fun r : ℝ² ↦
          (k : ℝ) / ((k : ℝ) + 1) * r 0 ^ (k + 1) +
            s * (k : ℝ) / ((k : ℝ) + 1) * r 1 ^ (k + 1)) q =
        s * (k : ℝ) * q 1 ^ (k - 1) * q 1
      rw [partialV_add (by fun_prop) (by fun_prop),
        partialV_mul (by fun_prop) (by fun_prop), partialV_mul (by fun_prop) (by fun_prop),
        partialV_const, partialV_const,
        partialV_pow diff_coord0 (k + 1) q, partialV_pow diff_coord1 (k + 1) q,
        partialV_coord0, partialV_coord1]
      cases k with
      | zero => simp
      | succ m =>
        have hm1 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
        field_simp [hm1]; ring

private lemma tmbCross_ex54Tmb (q : ℝ²) :
    tmbCross ex54Tmb q = (toLp 2 ![-q 0, -q 1, 1] : ℝ³) := by
  rw [tmbCross_def]
  have hw0 : ex54Tmb q 0 = (toLp 2 ![1, 0, q 0] : ℝ³) := rfl
  have hw1 : ex54Tmb q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
  rw [hw0, hw1, cross3_toLp3]
  apply toLp3_ext <;> simp

private lemma ex54_isTmb (k : ℕ) (s : ℝ) :
    IsTangentMovingBaseOn (ex54Map k s) ex54Tmb Set.univ := by
  have hxd : ContDiff ℝ ∞ (ex54Map k s) :=
    contDiff_toLp3 (contDiff_coord0.pow k) (contDiff_const.mul (contDiff_coord1.pow k))
      ((contDiff_const.mul (contDiff_coord0.pow (k + 1))).add
        (contDiff_const.mul (contDiff_coord1.pow (k + 1))))
  have hwd : ContDiff ℝ ∞ ex54Tmb :=
    contDiff_frame2
      (contDiff_toLp3 contDiff_const contDiff_const contDiff_coord0)
      (contDiff_toLp3 contDiff_const contDiff_const contDiff_coord1)
  refine ⟨isOpen_univ, hxd.contDiffOn, hwd.contDiffOn, fun q _ ↦ ?_⟩
  have hli : LinearIndependent ℝ (ex54Tmb q) := by
    have heq : ex54Tmb q = ![ex54Tmb q 0, ex54Tmb q 1] := by
      ext i; fin_cases i <;> rfl
    rw [heq]; refine linearIndependent_fin2_of_det2 (Or.inl ?_)
    simp [ex54Tmb]
  obtain ⟨hu, hv⟩ := ex54_partials k s q
  exact ⟨hli,
    hu ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩),
    hv ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)⟩

/-- Matrix `Λ` of `ex54Map k s` with respect to `ex54Tmb` (Example 5.1). -/
theorem ex54_tmbLambda (k : ℕ) (s : ℝ) (q : ℝ²) :
    tmbLambda (ex54Map k s) ex54Tmb q =
      !![(k : ℝ) * (q 0) ^ (k - 1), 0; 0, s * (k : ℝ) * (q 1) ^ (k - 1)] := by
  obtain ⟨hu, hv⟩ := ex54_partials k s q
  exact tmbLambda_eq_of_partial_eq (ex54_isTmb k s) (mem_univ q)
    ((k : ℝ) * q 0 ^ (k - 1)) 0 0 (s * (k : ℝ) * q 1 ^ (k - 1))
    (by rw [hu]; module) (by rw [hv]; module)

/-- `tmbDensity (ex54Map k s) ex54Tmb q = s * k^2 * u^{k-1} * v^{k-1}`. -/
theorem ex54_tmbDensity (k : ℕ) (s : ℝ) (q : ℝ²) :
    tmbDensity (ex54Map k s) ex54Tmb q =
      s * (k : ℝ) ^ 2 * (q 0) ^ (k - 1) * (q 1) ^ (k - 1) := by
  rw [tmbDensity_def, ex54_tmbLambda, Matrix.det_fin_two]
  simp; ring

private lemma ex54Tmb_tmbSecondForm (q : ℝ²) :
    tmbSecondForm ex54Tmb q =
      -(√(1 + q 0 ^ 2 + q 1 ^ 2))⁻¹ • !![-1, 0; 0, -1] := by
  let c : ℝ² → ℝ³ := fun r ↦ (toLp 2 ![-r 0, -r 1, 1] : ℝ³)
  let d : ℝ² → ℝ := fun r ↦ 1 + r 0 ^ 2 + r 1 ^ 2
  have hc_diff : Differentiable ℝ c :=
    diff_toLp3 (by fun_prop) (by fun_prop) (by fun_prop)
  have hd_diff : Differentiable ℝ d := by dsimp [d]; fun_prop
  rw [tmbSecondForm_eq_of_cross tmbCross_ex54Tmb (hc_diff q)
    (fun r ↦ by rw [norm_toLp3_eq_sqrt, Real.sq_sqrt (by positivity)]; dsimp [d]; ring)
    (hd_diff q) (by dsimp [d]; positivity)]
  have hcu : partialU c q = (toLp 2 ![-1, 0, 0] : ℝ³) := by
    rw [partialU_toLp3 (by fun_prop) (by fun_prop) (by fun_prop)]
    apply toLp3_ext <;> simp [partialU_neg, partialU_coord0, partialU_coord1]
  have hcv : partialV c q = (toLp 2 ![0, -1, 0] : ℝ³) := by
    rw [partialV_toLp3 (by fun_prop) (by fun_prop) (by fun_prop)]
    apply toLp3_ext <;> simp [partialV_neg, partialV_coord0, partialV_coord1]
  have hw0 : ex54Tmb q 0 = (toLp 2 ![1, 0, q 0] : ℝ³) := rfl
  have hw1 : ex54Tmb q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
  rw [hcu, hcv]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [hw0, hw1, inner_toLp3]

private lemma ex54Tmb_tmbFirstForm (q : ℝ²) :
    tmbFirstForm ex54Tmb q = !![1 + q 0 ^ 2, q 0 * q 1; q 0 * q 1, 1 + q 1 ^ 2] := by
  have hw0 : ex54Tmb q 0 = (toLp 2 ![1, 0, q 0] : ℝ³) := rfl
  have hw1 : ex54Tmb q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
  ext i j
  fin_cases i <;> fin_cases j
  · change inner ℝ (ex54Tmb q 0) (ex54Tmb q 0) = 1 + q 0 ^ 2; rw [hw0, inner_toLp3]; ring
  · change inner ℝ (ex54Tmb q 0) (ex54Tmb q 1) = q 0 * q 1; rw [hw0, hw1, inner_toLp3]; ring
  · change inner ℝ (ex54Tmb q 1) (ex54Tmb q 0) = q 0 * q 1; rw [hw1, hw0, inner_toLp3]; ring
  · change inner ℝ (ex54Tmb q 1) (ex54Tmb q 1) = 1 + q 1 ^ 2; rw [hw1, inner_toLp3]; ring

private lemma ex54Tmb_tmbFirstForm_det (q : ℝ²) :
    (tmbFirstForm ex54Tmb q).det = 1 + q 0 ^ 2 + q 1 ^ 2 := by
  rw [ex54Tmb_tmbFirstForm, Matrix.det_fin_two]; simp; ring

/-- `tmbRelCurv ex54Tmb q = (1 + u^2 + v^2)⁻¹ ^ 2`. -/
theorem ex54_tmbRelCurv (q : ℝ²) :
    tmbRelCurv ex54Tmb q = (1 + (q 0) ^ 2 + (q 1) ^ 2)⁻¹ ^ 2 := by
  have hd_pos : 0 < 1 + q 0 ^ 2 + q 1 ^ 2 := by positivity
  have hsq2 : √(1 + q 0 ^ 2 + q 1 ^ 2) ^ 2 = 1 + q 0 ^ 2 + q 1 ^ 2 := Real.sq_sqrt hd_pos.le
  have hsq_ne : √(1 + q 0 ^ 2 + q 1 ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
  rw [tmbRelCurv_eq_det_tmbSecondForm_div (ex54_isTmb 2 1) (mem_univ q),
    ex54Tmb_tmbSecondForm, ex54Tmb_tmbFirstForm_det, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp [hd_pos.ne', hsq_ne]
  nlinarith [hsq2]

/-- **Example 5.1**: for `2 ≤ k` and `s ∈ {1, -1}`, `(ex54Map k s, ex54Tmb)` is a proper
wavefront on `ℝ²` with a rank-0 singularity at `0`, parallelly smoothable at `0` when `Odd k` and
`s = 1`, and NOT parallelly smoothable at `0` when `Even k ∨ s = -1` — even when `Odd k` and
`s = -1`, where `λ_Ω` does not change sign on `ℝ²`. -/
theorem ex54_properties {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsProperFrontOn (ex54Map k s) ex54Tmb Set.univ ∧
    IsRankZeroSingularPoint (ex54Map k s) 0 ∧
    (Odd k → IsParallellySmoothableAt (ex54Map k 1) ex54Tmb Set.univ 0) ∧
    (Even k ∨ s = -1 → ¬IsParallellySmoothableAt (ex54Map k s) ex54Tmb Set.univ 0) ∧
    (Odd k → DoesNotChangeSignOn (tmbDensity (ex54Map k (-1)) ex54Tmb) Set.univ) := by
  have hw := ex54_isTmb k s
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdense : (Set.univ : Set ℝ²) ⊆ closure (Set.univ \ singularSet (ex54Map k s)) := by
    intro q _
    rw [Metric.mem_closure_iff]
    intro ε hε
    let u₁ : ℝ := if q 0 = 0 then ε / 4 else q 0
    let v₁ : ℝ := if q 1 = 0 then ε / 4 else q 1
    let r : ℝ² := (toLp 2 ![u₁, v₁] : ℝ²)
    have hu₁_ne : u₁ ≠ 0 := by dsimp [u₁]; split_ifs with h <;> simp [h, hε.ne']
    have hv₁_ne : v₁ ≠ 0 := by dsimp [v₁]; split_ifs with h <;> simp [h, hε.ne']
    refine ⟨r, (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ r)).mpr (by
      rw [ex54_tmbDensity]
      have hr0 : r 0 = u₁ := rfl
      have hr1 : r 1 = v₁ := rfl
      rw [hr0, hr1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs_ne (pow_ne_zero 2 hk_ne))
        (pow_ne_zero (k - 1) hu₁_ne)) (pow_ne_zero (k - 1) hv₁_ne)), ?_⟩
    have hdiff : q - r = (q 0 - u₁) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (q 1 - v₁) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [r, u₁, v₁]
    have hq0 : |q 0 - u₁| ≤ ε / 4 := by
      dsimp [u₁]; split_ifs with h
      · simp [h, abs_of_pos (by linarith : 0 < ε / 4)]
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
  have hfront : IsFrontOn (ex54Map k s) (tmbNormal ex54Tmb) Set.univ := by
    rw [isFrontOn_iff_relCurvs_ne_zero hw]
    intro q _
    left; rw [ex54_tmbRelCurv]; positivity
  have hrk0 : IsRankZeroSingularPoint (ex54Map k s) 0 := by
    have hk1 : k - 1 ≠ 0 := by omega
    rw [isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw (mem_univ 0), ex54_tmbLambda]
    ext i j; fin_cases i <;> fin_cases j <;> simp [zero_pow hk1]
  refine ⟨⟨⟨hw, hdense⟩, hfront⟩, hrk0, fun hodd ↦ ?_, fun hcase ↦ ?_, fun hodd ↦ ?_⟩
  · have hw1 := ex54_isTmb k 1
    obtain ⟨m, hm⟩ : Even (k - 1) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    refine ⟨1, zero_lt_one, Set.univ, isOpen_univ, mem_univ 0, subset_rfl, Or.inr ?_⟩
    intro q _ l hl
    rw [show (fun r ↦ ex54Map k 1 r + l • tmbNormal ex54Tmb r) =
      parallelSurface (ex54Map k 1) ex54Tmb l from rfl,
      injective_fderiv_parallelSurface_iff hw1 l (mem_univ q)]
    have hpow0 : 0 ≤ q 0 ^ (k - 1) := by
      rw [hm, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) m
    have hpow1 : 0 ≤ q 1 ^ (k - 1) := by
      rw [hm, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) m
    have hlam_nn : 0 ≤ tmbDensity (ex54Map k 1) ex54Tmb q := by
      rw [ex54_tmbDensity]; positivity
    have hH_nn : 0 ≤ tmbRelMeanCurv (ex54Map k 1) ex54Tmb q := by
      have hL : tmbLambda (ex54Map k 1) ex54Tmb q =
          !![(k : ℝ) * q 0 ^ (k - 1), 0; 0, (k : ℝ) * q 1 ^ (k - 1)] := by
        simpa using ex54_tmbLambda k 1 q
      have hI00 : tmbFirstForm ex54Tmb q 0 0 = 1 + q 0 ^ 2 := by
        rw [ex54Tmb_tmbFirstForm]; simp
      have hI11 : tmbFirstForm ex54Tmb q 1 1 = 1 + q 1 ^ 2 := by
        rw [ex54Tmb_tmbFirstForm]; simp
      rw [tmbRelMeanCurv_of_diag hw1 (mem_univ q)
        ((k : ℝ) * q 0 ^ (k - 1)) ((k : ℝ) * q 1 ^ (k - 1))
        (-(√(1 + q 0 ^ 2 + q 1 ^ 2))⁻¹) (-1) (-1) hL (ex54Tmb_tmbSecondForm q),
        ex54Tmb_tmbFirstForm_det, hI00, hI11]
      have hval : (1 / 2) * -(√(1 + q 0 ^ 2 + q 1 ^ 2))⁻¹ *
          (1 + q 0 ^ 2 + q 1 ^ 2)⁻¹ *
          (-1 * (1 + q 1 ^ 2) * ((k : ℝ) * q 1 ^ (k - 1)) +
            -1 * (1 + q 0 ^ 2) * ((k : ℝ) * q 0 ^ (k - 1))) =
          (1 / 2) * (k : ℝ) * (√(1 + q 0 ^ 2 + q 1 ^ 2))⁻¹ *
            (1 + q 0 ^ 2 + q 1 ^ 2)⁻¹ *
            ((1 + q 1 ^ 2) * q 1 ^ (k - 1) + (1 + q 0 ^ 2) * q 0 ^ (k - 1)) := by ring
      rw [hval]; positivity
    have hK_pos : 0 < tmbRelCurv ex54Tmb q := by rw [ex54_tmbRelCurv]; positivity
    have hl_neg : l < 0 := hl.2
    have hterm2 : 0 ≤ -2 * l * tmbRelMeanCurv (ex54Map k 1) ex54Tmb q :=
      mul_nonneg (by linarith) hH_nn
    have hterm3 : 0 < l ^ 2 * tmbRelCurv ex54Tmb q :=
      mul_pos (sq_pos_of_ne_zero hl_neg.ne) hK_pos
    linarith
  · rintro ⟨ε, hε, V, hV_open, h0V, _, hcases⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    have hexists_neg : ∀ δ > 0, ∃ q ∈ Metric.ball (0 : ℝ²) δ,
        tmbDensity (ex54Map k s) ex54Tmb q < 0 := by
      intro δ hδ
      have hball_pt (a b : ℝ) (ha : |a| ≤ δ / 4) (hb : |b| ≤ δ / 4) :
          (toLp 2 ![a, b] : ℝ²) ∈ Metric.ball (0 : ℝ²) δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : (toLp 2 ![a, b] : ℝ²) - 0 =
            a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
          ext i; fin_cases i <;> simp
        rw [hdiff]
        calc
          ‖a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖
            ≤ ‖a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ +
                ‖b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ := norm_add_le _ _
          _ = |a| + |b| := by simp [norm_smul]
          _ ≤ δ / 4 + δ / 4 := add_le_add ha hb
          _ < δ := by linarith
      have hp1 : 0 < (δ / 4) ^ (k - 1) := pow_pos (by linarith) _
      have hk2 : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero hk_ne
      have hprod_pos : 0 < (k : ℝ) ^ 2 * (δ / 4) ^ (k - 1) * (δ / 4) ^ (k - 1) := by positivity
      have habs_pos : |δ / 4| ≤ δ / 4 := by rw [abs_of_pos (by linarith)]
      have habs_neg : |-(δ / 4)| ≤ δ / 4 := by rw [abs_neg]; exact habs_pos
      rcases hcase with heven | rfl
      · have hodd_m : Odd (k - 1) := by rcases heven with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
        rcases hs with rfl | rfl
        · refine ⟨(toLp 2 ![-(δ / 4), δ / 4] : ℝ²), hball_pt _ _ habs_neg habs_pos, ?_⟩
          rw [ex54_tmbDensity]
          have h0 : (toLp 2 ![-(δ / 4), δ / 4] : ℝ²) 0 = -(δ / 4) := rfl
          have h1 : (toLp 2 ![-(δ / 4), δ / 4] : ℝ²) 1 = δ / 4 := rfl
          rw [h0, h1, hodd_m.neg_pow]; linarith
        · refine ⟨(toLp 2 ![δ / 4, δ / 4] : ℝ²), hball_pt _ _ habs_pos habs_pos, ?_⟩
          rw [ex54_tmbDensity]
          have h0 : (toLp 2 ![δ / 4, δ / 4] : ℝ²) 0 = δ / 4 := rfl
          have h1 : (toLp 2 ![δ / 4, δ / 4] : ℝ²) 1 = δ / 4 := rfl
          rw [h0, h1]; linarith
      · refine ⟨(toLp 2 ![δ / 4, δ / 4] : ℝ²), hball_pt _ _ habs_pos habs_pos, ?_⟩
        rw [ex54_tmbDensity]
        have h0 : (toLp 2 ![δ / 4, δ / 4] : ℝ²) 0 = δ / 4 := rfl
        have h1 : (toLp 2 ![δ / 4, δ / 4] : ℝ²) 1 = δ / 4 := rfl
        rw [h0, h1]; linarith
    have hH0 : tmbRelMeanCurv (ex54Map k s) ex54Tmb 0 = 0 := by
      have hL0 := (isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw (mem_univ 0)).mp hrk0
      simp [tmbRelMeanCurv_def, tmbWeingarten_def, hL0]
    have hK0 : tmbRelCurv ex54Tmb 0 = 1 := by simp [ex54_tmbRelCurv]
    have hlam0 : tmbDensity (ex54Map k s) ex54Tmb 0 = 0 := by
      rw [ex54_tmbDensity]; simp [zero_pow (by omega : k - 1 ≠ 0)]
    let P : ℝ² → ℝ → ℝ := fun q l ↦
      tmbDensity (ex54Map k s) ex54Tmb q - 2 * l * tmbRelMeanCurv (ex54Map k s) ex54Tmb q +
        l ^ 2 * tmbRelCurv ex54Tmb q
    have hP_cont_q (l₁ : ℝ) : Continuous (fun q ↦ P q l₁) :=
      ((continuousOn_univ.mp hw.contDiffOn_tmbDensity.continuousOn).sub
        (continuous_const.mul
          (continuousOn_univ.mp hw.contDiffOn_tmbRelMeanCurv.continuousOn))).add
        (continuous_const.mul (continuousOn_univ.mp hw.contDiffOn_tmbRelCurv.continuousOn))
    have hP_cont_l (q : ℝ²) : Continuous (P q) := by dsimp [P]; fun_prop
    rcases hcases with hpos_l | hneg_l
    · let l₁ : ℝ := ε / 2
      have hl₁_pos : 0 < l₁ := by dsimp [l₁]; linarith
      have hP0_l₁ : P 0 l₁ = l₁ ^ 2 := by simp [P, hlam0, hH0, hK0]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hP_cont_q l₁).continuousAt
        (l₁ ^ 2) (sq_pos_of_ne_zero hl₁_pos.ne')
      obtain ⟨q, hqB, hlam_neg⟩ := hexists_neg (min r δ) (lt_min hr_pos hδ_pos)
      have hPq_l₁ : 0 < P q l₁ := by
        have h1 := hδ (Metric.ball_subset_ball (min_le_right _ _) hqB)
        rw [Real.dist_eq, hP0_l₁, abs_lt] at h1; linarith
      obtain ⟨l₀, hl₀, hPl0⟩ := intermediate_value_Icc hl₁_pos.le (hP_cont_l q).continuousOn
        ⟨by simpa [P] using hlam_neg.le, hPq_l₁.le⟩
      have hl₀_pos : 0 < l₀ := by
        rcases eq_or_lt_of_le hl₀.1 with rfl | hp
        · linarith [show P q 0 < 0 by simpa [P] using hlam_neg]
        · exact hp
      have hinj := hpos_l q (hr_sub (Metric.ball_subset_ball (min_le_left _ _) hqB)) l₀
        ⟨hl₀_pos, lt_of_le_of_lt hl₀.2 (by dsimp [l₁]; linarith)⟩
      rw [show (fun r ↦ ex54Map k s r + l₀ • tmbNormal ex54Tmb r) =
        parallelSurface (ex54Map k s) ex54Tmb l₀ from rfl,
        injective_fderiv_parallelSurface_iff hw l₀ (mem_univ q)] at hinj
      exact hinj hPl0
    · let l₁ : ℝ := -(ε / 2)
      have hl₁_neg : l₁ < 0 := by dsimp [l₁]; linarith
      have hP0_l₁ : P 0 l₁ = l₁ ^ 2 := by simp [P, hlam0, hH0, hK0]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hP_cont_q l₁).continuousAt
        (l₁ ^ 2) (sq_pos_of_ne_zero hl₁_neg.ne)
      obtain ⟨q, hqB, hlam_neg⟩ := hexists_neg (min r δ) (lt_min hr_pos hδ_pos)
      have hPq_l₁ : 0 < P q l₁ := by
        have h1 := hδ (Metric.ball_subset_ball (min_le_right _ _) hqB)
        rw [Real.dist_eq, hP0_l₁, abs_lt] at h1; linarith
      obtain ⟨l₀, hl₀, hPl0⟩ := intermediate_value_Icc' hl₁_neg.le (hP_cont_l q).continuousOn
        ⟨by simpa [P] using hlam_neg.le, hPq_l₁.le⟩
      have hl₀_neg : l₀ < 0 := by
        rcases eq_or_lt_of_le hl₀.2 with rfl | hn
        · linarith [show P q 0 < 0 by simpa [P] using hlam_neg]
        · exact hn
      have hinj := hneg_l q (hr_sub (Metric.ball_subset_ball (min_le_left _ _) hqB)) l₀
        ⟨lt_of_lt_of_le (by dsimp [l₁]; linarith) hl₀.1, hl₀_neg⟩
      rw [show (fun r ↦ ex54Map k s r + l₀ • tmbNormal ex54Tmb r) =
        parallelSurface (ex54Map k s) ex54Tmb l₀ from rfl,
        injective_fderiv_parallelSurface_iff hw l₀ (mem_univ q)] at hinj
      exact hinj hPl0
  · obtain ⟨m, hm⟩ : Even (k - 1) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    refine Or.inr fun q _ ↦ ?_
    have hpow0 : 0 ≤ q 0 ^ (k - 1) := by
      rw [hm, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) m
    have hpow1 : 0 ≤ q 1 ^ (k - 1) := by
      rw [hm, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) m
    have hnn : 0 ≤ (k : ℝ) ^ 2 * q 0 ^ (k - 1) * q 1 ^ (k - 1) := by positivity
    rw [ex54_tmbDensity]; linarith

/-! ### 5. Example 5.2: Rank-0 Singularity with Extendable Zero Mean Curvature -/

/-- Wavefront `x(u, v) = (\frac{1}{2}\log(v^2 + 1) - \frac{1}{2}\log(u^2 + 1), \frac{uv}{v^2 + 1},
\frac{uv^2}{v^2 + 1} - u + \arctan u)` (Example 5.2). -/
def ex59Map (q : ℝ²) : ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![(1 / 2) * Real.log ((q 1) ^ 2 + 1) - (1 / 2) * Real.log ((q 0) ^ 2 + 1),
      (q 0) * (q 1) / ((q 1) ^ 2 + 1),
      (q 0) * (q 1) ^ 2 / ((q 1) ^ 2 + 1) - q 0 + Real.arctan (q 0)]

/-- Tangent moving base `Ω(u, v) = ((1, 0, u), (0, 1, v))` of `ex59Map`. -/
def ex59Tmb : ℝ² → Fin 2 → ℝ³ :=
  ex54Tmb

private lemma contDiff_logu : ContDiff ℝ ∞ (fun r : ℝ² ↦ Real.log (r 0 ^ 2 + 1)) :=
  contDiff_iff_contDiffAt.mpr fun r ↦ by
    have hpos : (r 0 ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    change ContDiffAt ℝ ∞ (Real.log ∘ fun x : ℝ² ↦ x 0 ^ 2 + 1) r
    exact (Real.contDiffAt_log.mpr hpos).comp r
      ((contDiff_coord0.pow 2).add (contDiff_const (c := (1 : ℝ)))).contDiffAt

private lemma contDiff_logv : ContDiff ℝ ∞ (fun r : ℝ² ↦ Real.log (r 1 ^ 2 + 1)) :=
  contDiff_iff_contDiffAt.mpr fun r ↦ by
    have hpos : (r 1 ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    change ContDiffAt ℝ ∞ (Real.log ∘ fun x : ℝ² ↦ x 1 ^ 2 + 1) r
    exact (Real.contDiffAt_log.mpr hpos).comp r
      ((contDiff_coord1.pow 2).add (contDiff_const (c := (1 : ℝ)))).contDiffAt

private lemma ex59_partials (q : ℝ²) :
    partialU ex59Map q =
      (-(q 0) / (1 + q 0 ^ 2)) • ex59Tmb q 0 + (q 1 / (1 + q 1 ^ 2)) • ex59Tmb q 1 ∧
    partialV ex59Map q =
      (q 1 / (1 + q 1 ^ 2)) • ex59Tmb q 0 +
        (q 0 * (1 - q 1 ^ 2) / (1 + q 1 ^ 2) ^ 2) • ex59Tmb q 1 := by
  have hu1_pos : ∀ r : ℝ², 0 < r 0 ^ 2 + 1 := fun r ↦ by positivity
  have hv1_pos : ∀ r : ℝ², 0 < r 1 ^ 2 + 1 := fun r ↦ by positivity
  have hlogu : Differentiable ℝ (fun r : ℝ² ↦ Real.log (r 0 ^ 2 + 1)) :=
    contDiff_logu.differentiable (by simp)
  have hlogv : Differentiable ℝ (fun r : ℝ² ↦ Real.log (r 1 ^ 2 + 1)) :=
    contDiff_logv.differentiable (by simp)
  have hinvv : Differentiable ℝ (fun r : ℝ² ↦ (r 1 ^ 2 + 1)⁻¹) :=
    ((diff_coord1.pow 2).fun_add (differentiable_const 1)).inv fun r ↦ (hv1_pos r).ne'
  have hatan : Differentiable ℝ (fun r : ℝ² ↦ Real.arctan (r 0)) :=
    (Real.contDiff_arctan.comp contDiff_coord0).differentiable (by simp)
  have hlogu_u : partialU (fun r : ℝ² ↦ Real.log (r 0 ^ 2 + 1)) q =
      2 * q 0 / (q 0 ^ 2 + 1) := by
    rw [partialU_comp_real (Real.hasDerivAt_log (hu1_pos q).ne') (by fun_prop),
      partialU_add (by fun_prop) (by fun_prop), partialU_const,
      partialU_pow diff_coord0 2 q, partialU_coord0]
    simp; ring
  have hlogu_v : partialV (fun r : ℝ² ↦ Real.log (r 0 ^ 2 + 1)) q = 0 := by
    rw [partialV_comp_real (Real.hasDerivAt_log (hu1_pos q).ne') (by fun_prop),
      partialV_add (by fun_prop) (by fun_prop), partialV_const,
      partialV_pow diff_coord0 2 q, partialV_coord0]
    simp
  have hlogv_u : partialU (fun r : ℝ² ↦ Real.log (r 1 ^ 2 + 1)) q = 0 := by
    rw [partialU_comp_real (Real.hasDerivAt_log (hv1_pos q).ne') (by fun_prop),
      partialU_add (by fun_prop) (by fun_prop), partialU_const,
      partialU_pow diff_coord1 2 q, partialU_coord1]
    simp
  have hlogv_v : partialV (fun r : ℝ² ↦ Real.log (r 1 ^ 2 + 1)) q =
      2 * q 1 / (q 1 ^ 2 + 1) := by
    rw [partialV_comp_real (Real.hasDerivAt_log (hv1_pos q).ne') (by fun_prop),
      partialV_add (by fun_prop) (by fun_prop), partialV_const,
      partialV_pow diff_coord1 2 q, partialV_coord1]
    simp; ring
  have hinvv_u : partialU (fun r : ℝ² ↦ (r 1 ^ 2 + 1)⁻¹) q = 0 := by
    rw [partialU_comp_real (hasDerivAt_inv (hv1_pos q).ne') (by fun_prop),
      partialU_add (by fun_prop) (by fun_prop), partialU_const,
      partialU_pow diff_coord1 2 q, partialU_coord1]
    simp
  have hinvv_v : partialV (fun r : ℝ² ↦ (r 1 ^ 2 + 1)⁻¹) q =
      -2 * q 1 / (q 1 ^ 2 + 1) ^ 2 := by
    rw [partialV_comp_real (hasDerivAt_inv (hv1_pos q).ne') (by fun_prop),
      partialV_add (by fun_prop) (by fun_prop), partialV_const,
      partialV_pow diff_coord1 2 q, partialV_coord1]
    simp; ring
  have hatan_u : partialU (fun r : ℝ² ↦ Real.arctan (r 0)) q = (1 + q 0 ^ 2)⁻¹ := by
    rw [partialU_comp_real (Real.hasDerivAt_arctan (q 0)) (diff_coord0 q), partialU_coord0]; ring
  have hatan_v : partialV (fun r : ℝ² ↦ Real.arctan (r 0)) q = 0 := by
    rw [partialV_comp_real (Real.hasDerivAt_arctan (q 0)) (diff_coord0 q), partialV_coord0]; ring
  have hu_ne : 1 + q 0 ^ 2 ≠ 0 := by positivity
  have hv_ne : 1 + q 1 ^ 2 ≠ 0 := by positivity
  let f₀ : ℝ² → ℝ := fun r ↦
    (1 / 2) * Real.log (r 1 ^ 2 + 1) - (1 / 2) * Real.log (r 0 ^ 2 + 1)
  let f₁ : ℝ² → ℝ := fun r ↦ r 0 * r 1 * (r 1 ^ 2 + 1)⁻¹
  let f₂ : ℝ² → ℝ := fun r ↦ r 0 * r 1 ^ 2 * (r 1 ^ 2 + 1)⁻¹ - r 0 + Real.arctan (r 0)
  have hf₀ : Differentiable ℝ f₀ := (hlogv.const_mul (1 / 2)).fun_sub (hlogu.const_mul (1 / 2))
  have hprod01 : Differentiable ℝ (fun r : ℝ² ↦ r 0 * r 1) := diff_coord0.fun_mul diff_coord1
  have hprod012 : Differentiable ℝ (fun r : ℝ² ↦ r 0 * r 1 ^ 2) :=
    diff_coord0.fun_mul (diff_coord1.pow 2)
  have hf₁ : Differentiable ℝ f₁ := hprod01.fun_mul hinvv
  have hterm : Differentiable ℝ (fun r : ℝ² ↦ r 0 * r 1 ^ 2 * (r 1 ^ 2 + 1)⁻¹) :=
    hprod012.fun_mul hinvv
  have hf₂ : Differentiable ℝ f₂ := (hterm.fun_sub diff_coord0).fun_add hatan
  have hmap : ex59Map = fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³) := by
    ext r i; fin_cases i <;> simp [ex59Map, f₀, f₁, f₂, div_eq_mul_inv]
  have hw0 : ex59Tmb q 0 = (toLp 2 ![1, 0, q 0] : ℝ³) := rfl
  have hw1 : ex59Tmb q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
  refine ⟨?_, ?_⟩
  · rw [hmap, partialU_toLp3 hf₀ hf₁ hf₂, hw0, hw1]
    apply toLp3_ext
    · change partialU f₀ q = -(q 0) / (1 + q 0 ^ 2) * 1 + q 1 / (1 + q 1 ^ 2) * 0
      dsimp [f₀]
      rw [partialU_sub ((hlogv.const_mul _) q) ((hlogu.const_mul _) q),
        partialU_mul (differentiableAt_const _) (hlogv q),
        partialU_mul (differentiableAt_const _) (hlogu q),
        partialU_const, hlogv_u, hlogu_u]
      field_simp [hu_ne, (hu1_pos q).ne']; ring
    · change partialU f₁ q = -(q 0) / (1 + q 0 ^ 2) * 0 + q 1 / (1 + q 1 ^ 2) * 1
      dsimp [f₁]
      rw [partialU_mul (hprod01 q) (hinvv q), hinvv_u,
        partialU_mul (diff_coord0 q) (diff_coord1 q), partialU_coord0, partialU_coord1]
      field_simp [hv_ne, (hv1_pos q).ne']; ring
    · change partialU f₂ q = -(q 0) / (1 + q 0 ^ 2) * q 0 + q 1 / (1 + q 1 ^ 2) * q 1
      dsimp [f₂]
      rw [partialU_add ((hterm.fun_sub diff_coord0) q) (hatan q),
        partialU_sub (hterm q) (diff_coord0 q),
        partialU_mul (hprod012 q) (hinvv q), hinvv_u,
        partialU_mul (diff_coord0 q) (by fun_prop),
        partialU_pow diff_coord1 2 q, partialU_coord0, partialU_coord1, hatan_u]
      field_simp [hu_ne, hv_ne, (hu1_pos q).ne', (hv1_pos q).ne']; ring
  · rw [hmap, partialV_toLp3 hf₀ hf₁ hf₂, hw0, hw1]
    apply toLp3_ext
    · change partialV f₀ q =
        q 1 / (1 + q 1 ^ 2) * 1 + q 0 * (1 - q 1 ^ 2) / (1 + q 1 ^ 2) ^ 2 * 0
      dsimp [f₀]
      rw [partialV_sub ((hlogv.const_mul _) q) ((hlogu.const_mul _) q),
        partialV_mul (differentiableAt_const _) (hlogv q),
        partialV_mul (differentiableAt_const _) (hlogu q),
        partialV_const, hlogv_v, hlogu_v]
      field_simp [hv_ne, (hv1_pos q).ne']; ring
    · change partialV f₁ q =
        q 1 / (1 + q 1 ^ 2) * 0 + q 0 * (1 - q 1 ^ 2) / (1 + q 1 ^ 2) ^ 2 * 1
      dsimp [f₁]
      rw [partialV_mul (hprod01 q) (hinvv q), hinvv_v,
        partialV_mul (diff_coord0 q) (diff_coord1 q), partialV_coord0, partialV_coord1]
      field_simp [hv_ne, (hv1_pos q).ne']; ring
    · change partialV f₂ q =
        q 1 / (1 + q 1 ^ 2) * q 0 + q 0 * (1 - q 1 ^ 2) / (1 + q 1 ^ 2) ^ 2 * q 1
      dsimp [f₂]
      rw [partialV_add ((hterm.fun_sub diff_coord0) q) (hatan q),
        partialV_sub (hterm q) (diff_coord0 q),
        partialV_mul (hprod012 q) (hinvv q), hinvv_v,
        partialV_mul (diff_coord0 q) (by fun_prop),
        partialV_pow diff_coord1 2 q, partialV_coord0, partialV_coord1, hatan_v]
      field_simp [hv_ne, (hv1_pos q).ne']; ring

private lemma ex59_isTmb :
    IsTangentMovingBaseOn ex59Map ex59Tmb Set.univ := by
  have hv1_pos : ∀ r : ℝ², 0 < r 1 ^ 2 + 1 := fun r ↦ by positivity
  have hinvv_cd : ContDiff ℝ ∞ (fun r : ℝ² ↦ (r 1 ^ 2 + 1)⁻¹) :=
    ((contDiff_coord1.pow 2).add contDiff_const).inv (fun r ↦ (hv1_pos r).ne')
  have hatan_cd : ContDiff ℝ ∞ (fun r : ℝ² ↦ Real.arctan (r 0)) :=
    Real.contDiff_arctan.comp contDiff_coord0
  have hxd0 : ContDiff ℝ ∞ ex59Map := by
    have heq : ex59Map = fun r : ℝ² ↦ (toLp 2
        ![(1 / 2) * Real.log (r 1 ^ 2 + 1) - (1 / 2) * Real.log (r 0 ^ 2 + 1),
          r 0 * r 1 * (r 1 ^ 2 + 1)⁻¹,
          r 0 * r 1 ^ 2 * (r 1 ^ 2 + 1)⁻¹ - r 0 + Real.arctan (r 0)] : ℝ³) := by
      ext r i; fin_cases i <;> simp [ex59Map, div_eq_mul_inv]
    rw [heq]
    exact contDiff_toLp3
      ((contDiff_const.mul contDiff_logv).sub (contDiff_const.mul contDiff_logu))
      ((contDiff_coord0.mul contDiff_coord1).mul hinvv_cd)
      ((((contDiff_coord0.mul (contDiff_coord1.pow 2)).mul hinvv_cd).sub contDiff_coord0).add
        hatan_cd)
  have hwd : ContDiff ℝ ∞ ex59Tmb :=
    contDiff_frame2
      (contDiff_toLp3 contDiff_const contDiff_const contDiff_coord0)
      (contDiff_toLp3 contDiff_const contDiff_const contDiff_coord1)
  refine ⟨isOpen_univ, hxd0.contDiffOn, hwd.contDiffOn, fun q _ ↦ ?_⟩
  have hli : LinearIndependent ℝ (ex59Tmb q) := by
    have heq : ex59Tmb q = ![ex59Tmb q 0, ex59Tmb q 1] := by
      ext i; fin_cases i <;> rfl
    rw [heq]; refine linearIndependent_fin2_of_det2 (Or.inl ?_)
    simp [ex59Tmb, ex54Tmb]
  obtain ⟨hu, hv⟩ := ex59_partials q
  exact ⟨hli,
    hu ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)),
    hv ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))⟩

/-- Matrix `Λ` of `ex59Map` with respect to `ex59Tmb` (Example 5.2). -/
theorem ex59_tmbLambda (q : ℝ²) :
    tmbLambda ex59Map ex59Tmb q =
      !![-(q 0) / (1 + (q 0) ^ 2), (q 1) / (1 + (q 1) ^ 2);
         (q 1) / (1 + (q 1) ^ 2), (q 0) * (1 - (q 1) ^ 2) / (1 + (q 1) ^ 2) ^ 2] := by
  obtain ⟨hu, hv⟩ := ex59_partials q
  exact tmbLambda_eq_of_partial_eq ex59_isTmb (mem_univ q)
    (-(q 0) / (1 + q 0 ^ 2)) (q 1 / (1 + q 1 ^ 2))
    (q 1 / (1 + q 1 ^ 2)) (q 0 * (1 - q 1 ^ 2) / (1 + q 1 ^ 2) ^ 2) hu hv

/-- Matrix `μ` of `ex59Tmb` (Example 5.2). -/
theorem ex59_tmbMu (q : ℝ²) :
    tmbMu ex59Tmb q =
      -((1 + (q 0) ^ 2 + (q 1) ^ 2) * √(1 + (q 0) ^ 2 + (q 1) ^ 2))⁻¹ •
        !![1 + (q 1) ^ 2, -(q 0) * (q 1); -(q 0) * (q 1), 1 + (q 0) ^ 2] := by
  have hd_pos : 0 < 1 + q 0 ^ 2 + q 1 ^ 2 := by positivity
  have hsq_ne : √(1 + q 0 ^ 2 + q 1 ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
  rw [tmbMu_def, ex59Tmb, ex54Tmb_tmbSecondForm, Matrix.inv_def, Ring.inverse_eq_inv,
    ex54Tmb_tmbFirstForm_det, ex54Tmb_tmbFirstForm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Matrix.adjugate_fin_two]; field_simp [hd_pos.ne', hsq_ne])

/-- `tmbDensity ex59Map ex59Tmb q = -(u^2 + v^2) / ((1 + u^2) * (1 + v^2)^2)`. -/
theorem ex59_tmbDensity (q : ℝ²) :
    tmbDensity ex59Map ex59Tmb q =
      -((q 0) ^ 2 + (q 1) ^ 2) / ((1 + (q 0) ^ 2) * (1 + (q 1) ^ 2) ^ 2) := by
  have hu_ne : 1 + q 0 ^ 2 ≠ 0 := by positivity
  have hv_ne : 1 + q 1 ^ 2 ≠ 0 := by positivity
  rw [tmbDensity_def, ex59_tmbLambda, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp [hu_ne, hv_ne]; ring

/-- `tmbRelMeanCurv ex59Map ex59Tmb q = 0` everywhere on `ℝ²`. -/
theorem ex59_tmbRelMeanCurv (q : ℝ²) :
    tmbRelMeanCurv ex59Map ex59Tmb q = 0 := by
  have hu_ne : 1 + q 0 ^ 2 ≠ 0 := by positivity
  have hv_ne : 1 + q 1 ^ 2 ≠ 0 := by positivity
  rw [tmbRelMeanCurv_def, tmbWeingarten_def, ex59_tmbMu, ex59_tmbLambda,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_fin_two]
  simp only [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
    smul_eq_mul]
  field_simp [hu_ne, hv_ne]; ring

/-- **Example 5.2**: `(ex59Map, ex59Tmb)` is a proper wavefront on `ℝ²` with a rank-0 singularity
at `0`, `H_Ω ≡ 0`, and mean curvature `H` admitting the constant `0` `C^∞` extension across
`Σ(x)`. -/
theorem ex59_properties :
    IsProperFrontOn ex59Map ex59Tmb Set.univ ∧
    IsRankZeroSingularPoint ex59Map 0 ∧
    HasSmoothExtensionOn (tmbMeanCurv ex59Map ex59Tmb) (singularSet ex59Map) Set.univ ∧
    ∀ q ∈ Set.univ \ singularSet ex59Map, tmbMeanCurv ex59Map ex59Tmb q = 0 := by
  have hw := ex59_isTmb
  have hsing_iff : ∀ q : ℝ², q ∈ singularSet ex59Map ↔ q = 0 := by
    intro q
    rw [← not_iff_not]
    have hmem : q ∈ Set.univ \ singularSet ex59Map ↔ q ∉ singularSet ex59Map := by simp
    rw [← hmem, mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ q), ex59_tmbDensity]
    have hden_pos : 0 < (1 + q 0 ^ 2) * (1 + q 1 ^ 2) ^ 2 := by positivity
    refine ⟨fun hne h0 ↦ hne (by subst h0; simp), fun hne h0 ↦ hne ?_⟩
    rw [div_eq_zero_iff] at h0
    rcases h0 with hnum | hden
    · have hq0 : q 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (q 0), sq_nonneg (q 1)])
      have hq1 : q 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (q 0), sq_nonneg (q 1)])
      ext i; fin_cases i <;> assumption
    · exact absurd hden hden_pos.ne'
  have hdense : (Set.univ : Set ℝ²) ⊆ closure (Set.univ \ singularSet ex59Map) := by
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
  have hfront : IsFrontOn ex59Map (tmbNormal ex59Tmb) Set.univ := by
    rw [isFrontOn_iff_relCurvs_ne_zero hw]
    intro q _
    left; rw [ex59Tmb, ex54_tmbRelCurv]; positivity
  have hrk0 : IsRankZeroSingularPoint ex59Map 0 := by
    rw [isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw (mem_univ 0), ex59_tmbLambda]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hH_reg : ∀ q ∈ Set.univ \ singularSet ex59Map, tmbMeanCurv ex59Map ex59Tmb q = 0 := by
    intro q hq
    have hlam_ne : tmbDensity ex59Map ex59Tmb q ≠ 0 :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ q)).mp hq
    have hrel := hw.tmbRelMeanCurv_eq_mul_of_tmbDensity_ne_zero (mem_univ q) hlam_ne
    rw [ex59_tmbRelMeanCurv] at hrel
    exact (mul_eq_zero.mp hrel.symm).resolve_left hlam_ne
  exact ⟨⟨⟨hw, hdense⟩, hfront⟩, hrk0,
    ⟨fun _ ↦ 0, contDiffOn_const, fun q hq ↦ (hH_reg q hq).symm⟩, hH_reg⟩

end

end Papers.arxiv_2011_09511
