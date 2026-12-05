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

/-!
# Parallel Smoothability Examples at Rank-1 Singularities (`arXiv:2011.09511v2`)

Formalizes Example 4.3 from Section 4 of T. A. Medina-Tejeda,
*Extendibility and boundedness of invariants on singularities of wavefronts* (`arXiv:2011.09511v2`),
verified under standard Lean axioms:

- **Cuspidal lips** $\mathbf{x}(u, v) = (u, 2v^3 + u^2 v, 3v^4 + u^2 v^2)$ has an isolated rank-1
  singularity at $(0, 0)$ ($\Sigma(\mathbf{x}) = \{0\}$) and is parallelly smoothable at $(0, 0)$.
- **Cuspidal beaks** $\mathbf{x}(u, v) = (u, 2v^3 - u^2 v, 3v^4 - u^2 v^2)$
  ($\Lambda = \mathrm{diag}(1, 6v^2 - u^2)$, $\lambda_\Omega = 6v^2 - u^2$),
  **cuspidal edge** $\mathbf{x}(u, v) = (u, v^2, v^3)$ ($\lambda_\Omega = v$), and
  **swallowtail** $\mathbf{x}(u, v) = (3u^4 + u^2 v, 4u^3 + 2uv, v)$ ($\lambda_\Omega = 12u^2 + 2v$)
  are proper wavefronts with rank-1 singularities at $(0, 0)$ whose $\lambda_\Omega$ changes sign
  on every neighborhood of $(0, 0)$, and hence are not parallelly smoothable at $(0, 0)$.

## Main declarations

- `Papers.arxiv_2011_09511.cuspidalLips_singularSet`,
  `Papers.arxiv_2011_09511.cuspidalLips_isParallellySmoothableAt_zero`.
- `Papers.arxiv_2011_09511.cuspidalBeaks`, `Papers.arxiv_2011_09511.cuspidalBeaksTmb`,
  `Papers.arxiv_2011_09511.cuspidalBeaks_isTmb`,
  `Papers.arxiv_2011_09511.cuspidalBeaks_tmbLambda`,
  `Papers.arxiv_2011_09511.cuspidalBeaks_tmbDensity`,
  `Papers.arxiv_2011_09511.cuspidalBeaks_front_and_not_parallellySmoothable`,
  `Papers.arxiv_2011_09511.cuspidalBeaks_rankOne_zero`.
- `Papers.arxiv_2011_09511.cuspidalEdge`, `Papers.arxiv_2011_09511.cuspidalEdgeTmb`,
  `Papers.arxiv_2011_09511.cuspidalEdge_front_and_not_parallellySmoothable`,
  `Papers.arxiv_2011_09511.cuspidalEdge_rankOne_zero`.
- `Papers.arxiv_2011_09511.swallowtail`, `Papers.arxiv_2011_09511.swallowtailTmb`,
  `Papers.arxiv_2011_09511.swallowtail_front_and_not_parallellySmoothable`,
  `Papers.arxiv_2011_09511.swallowtail_rankOne_zero`.
-/

public section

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

private lemma diff_ofLp0 : Differentiable ℝ (fun q : ℝ² ↦ q.ofLp 0) := diff_coord0

private lemma diff_ofLp1 : Differentiable ℝ (fun q : ℝ² ↦ q.ofLp 1) := diff_coord1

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

private lemma inner_mat2_eq {w₀ w₁ u v : ℝ³} {m₀₀ m₀₁ m₁₀ m₁₁ : ℝ}
    (h00 : inner ℝ w₀ u = m₀₀) (h01 : inner ℝ w₀ v = m₀₁)
    (h10 : inner ℝ w₁ u = m₁₀) (h11 : inner ℝ w₁ v = m₁₁) :
    !![inner ℝ w₀ u, inner ℝ w₀ v; inner ℝ w₁ u, inner ℝ w₁ v] =
      !![m₀₀, m₀₁; m₁₀, m₁₁] := by
  rw [h00, h01, h10, h11]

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

private lemma not_isParallellySmoothableAt_of_sign_change {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} (hw : IsTangentMovingBaseOn x w Set.univ)
    (hsign : ∀ r > 0, ∃ q₁ ∈ Metric.ball (0 : ℝ²) r, ∃ q₂ ∈ Metric.ball (0 : ℝ²) r,
      0 < tmbDensity x w q₁ ∧ tmbDensity x w q₂ < 0) :
    ¬IsParallellySmoothableAt x w Set.univ 0 := by
  rintro ⟨ε, hε, V, hV_open, h0V, _, hcases⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  obtain ⟨q₁, hq₁B, q₂, hq₂B, hlam₁, hlam₂⟩ := hsign r hr_pos
  let P : ℝ² → ℝ → ℝ := fun q l ↦
    tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q + l ^ 2 * tmbRelCurv w q
  have hP_cont_l (q : ℝ²) : Continuous (P q) := by dsimp [P]; fun_prop
  have hP0_1 : P q₁ 0 = tmbDensity x w q₁ := by simp [P]
  have hP0_2 : P q₂ 0 = tmbDensity x w q₂ := by simp [P]
  have hP_cont_q (l₀ : ℝ) : Continuous (fun q ↦ P q l₀) :=
    (continuousOn_univ.mp hw.contDiffOn_tmbDensity.continuousOn).sub
      (continuous_const.mul (continuousOn_univ.mp hw.contDiffOn_tmbRelMeanCurv.continuousOn)) |>.add
      (continuous_const.mul (continuousOn_univ.mp hw.contDiffOn_tmbRelCurv.continuousOn))
  rcases hcases with hpos_l | hneg_l
  · obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hP_cont_l q₁).continuousAt
      (tmbDensity x w q₁) hlam₁
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hP_cont_l q₂).continuousAt
      (-tmbDensity x w q₂) (neg_pos.mpr hlam₂)
    let l₀ : ℝ := min (ε / 2) (min (δ₁ / 2) (δ₂ / 2))
    have hl₀_pos : 0 < l₀ := by
      dsimp [l₀]; exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hl₀_mem : l₀ ∈ Ioo (0 : ℝ) ε := ⟨hl₀_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hPq₁ : 0 < P q₁ l₀ := by
      have hdist : dist l₀ 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hl₀_pos]
        exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
      have h1 := hδ₁ hdist; rw [Real.dist_eq, hP0_1, abs_lt] at h1; linarith
    have hPq₂ : P q₂ l₀ < 0 := by
      have hdist : dist l₀ 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hl₀_pos]
        exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
      have h1 := hδ₂ hdist; rw [Real.dist_eq, hP0_2, abs_lt] at h1; linarith
    let γ : ℝ → ℝ² := fun t ↦ (1 - t) • q₁ + t • q₂
    have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
    obtain ⟨t₀, ht₀, hPγ0⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one
      ((hP_cont_q l₀).comp hγ_cont).continuousOn
      ⟨by simpa [γ] using hPq₂.le, by simpa [γ] using hPq₁.le⟩
    have hγV : γ t₀ ∈ V := hr_sub
      ((convex_ball (0 : ℝ²) r) hq₁B hq₂B (sub_nonneg.mpr ht₀.2) ht₀.1 (sub_add_cancel 1 t₀))
    have hinj := hpos_l (γ t₀) hγV l₀ hl₀_mem
    rw [show (fun r ↦ x r + l₀ • tmbNormal w r) = parallelSurface x w l₀ from rfl,
      injective_fderiv_parallelSurface_iff hw l₀ (mem_univ (γ t₀))] at hinj
    exact hinj hPγ0
  · obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hP_cont_l q₁).continuousAt
      (tmbDensity x w q₁) hlam₁
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hP_cont_l q₂).continuousAt
      (-tmbDensity x w q₂) (neg_pos.mpr hlam₂)
    let l₀ : ℝ := -min (ε / 2) (min (δ₁ / 2) (δ₂ / 2))
    have hl₀_neg : l₀ < 0 := by
      dsimp [l₀]; linarith [lt_min (by linarith : 0 < ε / 2)
        (lt_min (by linarith : 0 < δ₁ / 2) (by linarith : 0 < δ₂ / 2))]
    have hl₀_mem : l₀ ∈ Ioo (-ε) (0 : ℝ) := by
      refine ⟨?_, hl₀_neg⟩
      have hm : min (ε / 2) (min (δ₁ / 2) (δ₂ / 2)) ≤ ε / 2 := min_le_left _ _
      dsimp [l₀]; linarith
    have hPq₁ : 0 < P q₁ l₀ := by
      have hdist : dist l₀ 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hl₀_neg]
        have hm : min (ε / 2) (min (δ₁ / 2) (δ₂ / 2)) ≤ δ₁ / 2 :=
          (min_le_right _ _).trans (min_le_left _ _)
        dsimp [l₀]; linarith
      have h1 := hδ₁ hdist; rw [Real.dist_eq, hP0_1, abs_lt] at h1; linarith
    have hPq₂ : P q₂ l₀ < 0 := by
      have hdist : dist l₀ 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hl₀_neg]
        have hm : min (ε / 2) (min (δ₁ / 2) (δ₂ / 2)) ≤ δ₂ / 2 :=
          (min_le_right _ _).trans (min_le_right _ _)
        dsimp [l₀]; linarith
      have h1 := hδ₂ hdist; rw [Real.dist_eq, hP0_2, abs_lt] at h1; linarith
    let γ : ℝ → ℝ² := fun t ↦ (1 - t) • q₁ + t • q₂
    have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
    obtain ⟨t₀, ht₀, hPγ0⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one
      ((hP_cont_q l₀).comp hγ_cont).continuousOn
      ⟨by simpa [γ] using hPq₂.le, by simpa [γ] using hPq₁.le⟩
    have hγV : γ t₀ ∈ V := hr_sub
      ((convex_ball (0 : ℝ²) r) hq₁B hq₂B (sub_nonneg.mpr ht₀.2) ht₀.1 (sub_add_cancel 1 t₀))
    have hinj := hneg_l (γ t₀) hγV l₀ hl₀_mem
    rw [show (fun r ↦ x r + l₀ • tmbNormal w r) = parallelSurface x w l₀ from rfl,
      injective_fderiv_parallelSurface_iff hw l₀ (mem_univ (γ t₀))] at hinj
    exact hinj hPγ0

/-! ### Example 4.3: Parallel Smoothability at Rank-1 Singularities -/

/-- The singular set of `cuspidalLips` is `{0}`, so `0` is an isolated singularity (Example 4.3).
-/
theorem cuspidalLips_singularSet : singularSet cuspidalLips = {0} := by
  ext q
  rw [Set.mem_singleton_iff, ← not_iff_not]
  have hmem : q ∈ Set.univ \ singularSet cuspidalLips ↔ q ∉ singularSet cuspidalLips := by simp
  rw [← hmem, mem_diff_singularSet_iff_tmbDensity_ne_zero cuspidalLips_isTmb (mem_univ q),
    cuspidalLips_tmbDensity]
  refine ⟨fun hne h0 ↦ hne (by subst h0; simp), fun hne h0 ↦ hne ?_⟩
  have hq0 : q 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)])
  have hq1 : q 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)])
  ext i; fin_cases i <;> assumption

/-- **Example 4.3(1)**: `cuspidalLips` is parallelly smoothable at `0`. -/
theorem cuspidalLips_isParallellySmoothableAt_zero :
    IsParallellySmoothableAt cuspidalLips cuspidalLipsTmb Set.univ 0 := by
  have hw := cuspidalLips_isTmb
  have hH_cont : ContinuousAt (tmbRelMeanCurv cuspidalLips cuspidalLipsTmb) 0 :=
    (hw.contDiffOn_tmbRelMeanCurv.contDiffAt (isOpen_univ.mem_nhds (mem_univ 0))).continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hH_cont (1 / 2) (by norm_num)
  have hK_cont : ContinuousAt (tmbRelCurv cuspidalLipsTmb) 0 :=
    (hw.contDiffOn_tmbRelCurv.contDiffAt (isOpen_univ.mem_nhds (mem_univ 0))).continuousAt
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hK_cont 1 zero_lt_one
  let V := Metric.ball (0 : ℝ²) (min r₁ r₂)
  refine ⟨1 / 4, by norm_num, V, Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hr₁_pos hr₂_pos), subset_univ V, Or.inr ?_⟩
  intro q hqV l hl
  rw [show (fun r ↦ cuspidalLips r + l • tmbNormal cuspidalLipsTmb r) =
    parallelSurface cuspidalLips cuspidalLipsTmb l from rfl,
    injective_fderiv_parallelSurface_iff hw l (mem_univ q)]
  have hHq : 1 / 2 ≤ tmbRelMeanCurv cuspidalLips cuspidalLipsTmb q := by
    have h1 := hr₁ (lt_of_lt_of_le (Metric.mem_ball.mp hqV) (min_le_left _ _))
    rw [Real.dist_eq, cuspidalLips_tmbRelMeanCurv_zero, abs_lt] at h1
    linarith
  have hKq : -1 ≤ tmbRelCurv cuspidalLipsTmb q := by
    have hK0 : tmbRelCurv cuspidalLipsTmb 0 = 0 := by simp [cuspidalLips_tmbRelCurv]
    have h1 := hr₂ (lt_of_lt_of_le (Metric.mem_ball.mp hqV) (min_le_right _ _))
    rw [Real.dist_eq, hK0, sub_zero, abs_lt] at h1
    linarith
  have hlam_nn : 0 ≤ tmbDensity cuspidalLips cuspidalLipsTmb q := by
    rw [cuspidalLips_tmbDensity]; positivity
  have hl_neg : l < 0 := hl.2
  have hl_gt : -(1 / 4 : ℝ) < l := hl.1
  have h1 : -l ≤ -2 * l * tmbRelMeanCurv cuspidalLips cuspidalLipsTmb q := by nlinarith
  have h2 : -l ^ 2 ≤ l ^ 2 * tmbRelCurv cuspidalLipsTmb q := by nlinarith [sq_nonneg l]
  have h3 : l ^ 2 < -l / 2 := by nlinarith
  linarith

/-- Cuspidal beaks wavefront `x(u, v) = (u, 2 v^3 - u^2 v, 3 v^4 - u^2 v^2)` (Example 4.3). -/
def cuspidalBeaks (q : ℝ²) : ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![q 0, 2 * (q 1) ^ 3 - (q 0) ^ 2 * (q 1), 3 * (q 1) ^ 4 - (q 0) ^ 2 * (q 1) ^ 2]

/-- Tangent moving base `Ω(u, v) = ((1, -2uv, -2uv^2), (0, 1, 2v))` for `cuspidalBeaks`. -/
def cuspidalBeaksTmb (q : ℝ²) : Fin 2 → ℝ³ :=
  ![(EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, -2 * q 0 * q 1, -2 * q 0 * (q 1) ^ 2],
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, 2 * q 1]]

private lemma cuspidalBeaks_partials (q : ℝ²) :
    partialU cuspidalBeaks q = cuspidalBeaksTmb q 0 ∧
      partialV cuspidalBeaks q = (6 * q 1 ^ 2 - q 0 ^ 2) • cuspidalBeaksTmb q 1 := by
  have hd0 : Differentiable ℝ (fun r : ℝ² ↦ r 0) := diff_coord0
  have hd1 : Differentiable ℝ (fun r : ℝ² ↦ 2 * r 1 ^ 3 - r 0 ^ 2 * r 1) := by fun_prop
  have hd2 : Differentiable ℝ (fun r : ℝ² ↦ 3 * r 1 ^ 4 - r 0 ^ 2 * r 1 ^ 2) := by fun_prop
  have hmap : cuspidalBeaks = fun r : ℝ² ↦
      (toLp 2 ![r 0, 2 * r 1 ^ 3 - r 0 ^ 2 * r 1, 3 * r 1 ^ 4 - r 0 ^ 2 * r 1 ^ 2] : ℝ³) := rfl
  have hw0 : cuspidalBeaksTmb q 0 = (toLp 2 ![1, -2 * q 0 * q 1, -2 * q 0 * q 1 ^ 2] : ℝ³) := rfl
  have hw1 : cuspidalBeaksTmb q 1 = (toLp 2 ![0, 1, 2 * q 1] : ℝ³) := rfl
  refine ⟨?_, ?_⟩
  · rw [hmap, partialU_toLp3 hd0 hd1 hd2, hw0]
    apply toLp3_ext
    · change partialU (fun r : ℝ² ↦ r 0) q = 1
      exact partialU_coord0 q
    · change partialU (fun r : ℝ² ↦ 2 * r 1 ^ 3 - r 0 ^ 2 * r 1) q = -2 * q 0 * q 1
      rw [partialU_sub (by fun_prop) (by fun_prop),
        partialU_mul (by fun_prop) (by fun_prop),
        partialU_const, partialU_pow diff_coord1 3 q,
        partialU_mul (by fun_prop) (by fun_prop),
        partialU_pow diff_coord0 2 q, partialU_coord0, partialU_coord1]; ring
    · change partialU (fun r : ℝ² ↦ 3 * r 1 ^ 4 - r 0 ^ 2 * r 1 ^ 2) q = -2 * q 0 * q 1 ^ 2
      rw [partialU_sub (by fun_prop) (by fun_prop),
        partialU_mul (by fun_prop) (by fun_prop),
        partialU_const, partialU_pow diff_coord1 4 q,
        partialU_mul (by fun_prop) (by fun_prop),
        partialU_pow diff_coord0 2 q, partialU_pow diff_coord1 2 q, partialU_coord0,
        partialU_coord1]; ring
  · rw [hmap, partialV_toLp3 hd0 hd1 hd2, hw1]
    apply toLp3_ext
    · change partialV (fun r : ℝ² ↦ r 0) q = (6 * q 1 ^ 2 - q 0 ^ 2) * 0
      rw [partialV_coord0]; ring
    · change partialV (fun r : ℝ² ↦ 2 * r 1 ^ 3 - r 0 ^ 2 * r 1) q =
        (6 * q 1 ^ 2 - q 0 ^ 2) * 1
      rw [partialV_sub (by fun_prop) (by fun_prop),
        partialV_mul (by fun_prop) (by fun_prop),
        partialV_const, partialV_pow diff_coord1 3 q,
        partialV_mul (by fun_prop) (by fun_prop),
        partialV_pow diff_coord0 2 q, partialV_coord0, partialV_coord1]; ring
    · change partialV (fun r : ℝ² ↦ 3 * r 1 ^ 4 - r 0 ^ 2 * r 1 ^ 2) q =
        (6 * q 1 ^ 2 - q 0 ^ 2) * (2 * q 1)
      rw [partialV_sub (by fun_prop) (by fun_prop),
        partialV_mul (by fun_prop) (by fun_prop),
        partialV_const, partialV_pow diff_coord1 4 q,
        partialV_mul (by fun_prop) (by fun_prop),
        partialV_pow diff_coord0 2 q, partialV_pow diff_coord1 2 q, partialV_coord0,
        partialV_coord1]; ring

private lemma tmbCross_cuspidalBeaksTmb (q : ℝ²) :
    tmbCross cuspidalBeaksTmb q = (toLp 2 ![-2 * q 0 * q 1 ^ 2, -2 * q 1, 1] : ℝ³) := by
  rw [tmbCross_def]
  have hw0 : cuspidalBeaksTmb q 0 = (toLp 2 ![1, -2 * q 0 * q 1, -2 * q 0 * q 1 ^ 2] : ℝ³) := rfl
  have hw1 : cuspidalBeaksTmb q 1 = (toLp 2 ![0, 1, 2 * q 1] : ℝ³) := rfl
  rw [hw0, hw1, cross3_toLp3]
  apply toLp3_ext
  · simp; ring
  · simp
  · simp

/-- `cuspidalBeaksTmb` is a tangent moving base for `cuspidalBeaks` on `ℝ²`. -/
theorem cuspidalBeaks_isTmb :
    IsTangentMovingBaseOn cuspidalBeaks cuspidalBeaksTmb Set.univ := by
  have hxd : ContDiff ℝ ∞ cuspidalBeaks :=
    contDiff_toLp3 contDiff_coord0
      ((contDiff_const.mul (contDiff_coord1.pow 3)).sub
        ((contDiff_coord0.pow 2).mul contDiff_coord1))
      ((contDiff_const.mul (contDiff_coord1.pow 4)).sub
        ((contDiff_coord0.pow 2).mul (contDiff_coord1.pow 2)))
  have hwd : ContDiff ℝ ∞ cuspidalBeaksTmb :=
    contDiff_frame2
      (contDiff_toLp3 contDiff_const ((contDiff_const.mul contDiff_coord0).mul contDiff_coord1)
        ((contDiff_const.mul contDiff_coord0).mul (contDiff_coord1.pow 2)))
      (contDiff_toLp3 contDiff_const contDiff_const (contDiff_const.mul contDiff_coord1))
  refine ⟨isOpen_univ, hxd.contDiffOn, hwd.contDiffOn, fun q _ ↦ ?_⟩
  have hli : LinearIndependent ℝ (cuspidalBeaksTmb q) := by
    have heq : cuspidalBeaksTmb q = ![cuspidalBeaksTmb q 0, cuspidalBeaksTmb q 1] := by
      ext i; fin_cases i <;> rfl
    rw [heq]; refine linearIndependent_fin2_of_det2 (Or.inl ?_)
    simp [cuspidalBeaksTmb]
  obtain ⟨hu, hv⟩ := cuspidalBeaks_partials q
  exact ⟨hli,
    hu ▸ Submodule.subset_span ⟨0, rfl⟩,
    hv ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)⟩

/-- Coefficient matrix `Λ = diag(1, 6 v^2 - u^2)` of `cuspidalBeaks` (Example 4.3). -/
theorem cuspidalBeaks_tmbLambda (q : ℝ²) :
    tmbLambda cuspidalBeaks cuspidalBeaksTmb q = !![1, 0; 0, 6 * (q 1) ^ 2 - (q 0) ^ 2] := by
  obtain ⟨hu, hv⟩ := cuspidalBeaks_partials q
  exact tmbLambda_eq_of_partial_eq cuspidalBeaks_isTmb (mem_univ q)
    1 0 0 (6 * q 1 ^ 2 - q 0 ^ 2) (by rw [hu]; module) (by rw [hv]; module)

/-- `tmbDensity cuspidalBeaks cuspidalBeaksTmb q = 6 v^2 - u^2`. -/
theorem cuspidalBeaks_tmbDensity (q : ℝ²) :
    tmbDensity cuspidalBeaks cuspidalBeaksTmb q = 6 * (q 1) ^ 2 - (q 0) ^ 2 := by
  rw [tmbDensity_def, cuspidalBeaks_tmbLambda, Matrix.det_fin_two]
  simp

/-- **Example 4.3(2)**: `cuspidalBeaks` is a proper wavefront on `ℝ²`, and is NOT parallelly
smoothable at `0` because `λ_Ω = 6 v^2 - u^2` changes sign on every neighborhood of `0`. -/
theorem cuspidalBeaks_front_and_not_parallellySmoothable :
    IsProperFrontOn cuspidalBeaks cuspidalBeaksTmb Set.univ ∧
      ¬IsParallellySmoothableAt cuspidalBeaks cuspidalBeaksTmb Set.univ 0 := by
  have hw := cuspidalBeaks_isTmb
  have hdense : (Set.univ : Set ℝ²) ⊆ closure (Set.univ \ singularSet cuspidalBeaks) := by
    intro q _
    rw [Metric.mem_closure_iff]
    intro ε hε
    let u₁ : ℝ :=
      if 6 * q 1 ^ 2 - q 0 ^ 2 = 0 then (if 0 ≤ q 0 then q 0 + ε / 2 else q 0 - ε / 2) else q 0
    let r : ℝ² := (toLp 2 ![u₁, q 1] : ℝ²)
    have hlam_ne : 6 * q 1 ^ 2 - u₁ ^ 2 ≠ 0 := by
      dsimp [u₁]; split_ifs with h hq0
      · exact (by nlinarith [sq_nonneg (ε / 2)] : 6 * q 1 ^ 2 - (q 0 + ε / 2) ^ 2 < 0).ne
      · exact (by nlinarith [sq_nonneg (ε / 2)] : 6 * q 1 ^ 2 - (q 0 - ε / 2) ^ 2 < 0).ne
      · exact h
    refine ⟨r, (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ r)).mpr (by
      rw [cuspidalBeaks_tmbDensity]; exact hlam_ne), ?_⟩
    have hdiff : q - r = (q 0 - u₁) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [r, u₁]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      PiLp.norm_single, norm_one, mul_one]
    dsimp [u₁]; split_ifs with h hq0
    · rw [show q 0 - (q 0 + ε / 2) = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
    · rw [show q 0 - (q 0 - ε / 2) = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith
    · simp [hε]
  have hII (q : ℝ²) : tmbSecondForm cuspidalBeaksTmb q =
      -(√(4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1))⁻¹ • !![-2 * q 1 ^ 2, 0; 0, -2] := by
    let c : ℝ² → ℝ³ := fun r ↦ (toLp 2 ![-2 * r 0 * r 1 ^ 2, -2 * r 1, 1] : ℝ³)
    let d : ℝ² → ℝ := fun r ↦ 4 * r 0 ^ 2 * r 1 ^ 4 + 4 * r 1 ^ 2 + 1
    have hc0 : Differentiable ℝ (fun r : ℝ² ↦ -2 * r 0 * r 1 ^ 2) := by fun_prop
    have hc1 : Differentiable ℝ (fun r : ℝ² ↦ -2 * r 1) := by fun_prop
    have hc_diff : Differentiable ℝ c := diff_toLp3 hc0 hc1 (differentiable_const _)
    have hd_diff : Differentiable ℝ d := by dsimp [d]; fun_prop
    rw [tmbSecondForm_eq_of_cross tmbCross_cuspidalBeaksTmb (hc_diff q)
      (fun r ↦ by rw [norm_toLp3_eq_sqrt, Real.sq_sqrt (by positivity)]; dsimp [d]; ring)
      (hd_diff q) (by dsimp [d]; positivity)]
    have hcu : partialU c q = (toLp 2 ![-2 * q 1 ^ 2, 0, 0] : ℝ³) := by
      rw [partialU_toLp3 hc0 hc1 (differentiable_const _)]
      apply toLp3_ext
      · change partialU (fun r : ℝ² ↦ -2 * r 0 * r 1 ^ 2) q = -2 * q 1 ^ 2
        rw [partialU_mul (by fun_prop) (by fun_prop), partialU_mul (by fun_prop) (by fun_prop),
          partialU_const, partialU_pow diff_coord1 2 q, partialU_coord0, partialU_coord1]; ring
      · change partialU (fun r : ℝ² ↦ -2 * r 1) q = 0
        rw [partialU_mul (by fun_prop) (by fun_prop), partialU_const, partialU_coord1]; ring
      · change partialU (fun _ : ℝ² ↦ (1 : ℝ)) q = 0
        exact partialU_const 1 q
    have hcv : partialV c q = (toLp 2 ![-4 * q 0 * q 1, -2, 0] : ℝ³) := by
      rw [partialV_toLp3 hc0 hc1 (differentiable_const _)]
      apply toLp3_ext
      · change partialV (fun r : ℝ² ↦ -2 * r 0 * r 1 ^ 2) q = -4 * q 0 * q 1
        rw [partialV_mul (by fun_prop) (by fun_prop), partialV_mul (by fun_prop) (by fun_prop),
          partialV_const, partialV_pow diff_coord1 2 q, partialV_coord0, partialV_coord1]; ring
      · change partialV (fun r : ℝ² ↦ -2 * r 1) q = -2
        rw [partialV_mul (by fun_prop) (by fun_prop), partialV_const, partialV_coord1]; ring
      · change partialV (fun _ : ℝ² ↦ (1 : ℝ)) q = 0
        exact partialV_const 1 q
    have hw0 : cuspidalBeaksTmb q 0 = (toLp 2 ![1, -2 * q 0 * q 1, -2 * q 0 * q 1 ^ 2] : ℝ³) := rfl
    have hw1 : cuspidalBeaksTmb q 1 = (toLp 2 ![0, 1, 2 * q 1] : ℝ³) := rfl
    rw [hcu, hcv]; dsimp only [d]; congr 1
    exact inner_mat2_eq
      (by rw [hw0, inner_toLp3]; ring) (by rw [hw0, inner_toLp3]; ring)
      (by rw [hw1, inner_toLp3]; ring) (by rw [hw1, inner_toLp3]; ring)
  have hfront : IsFrontOn cuspidalBeaks (tmbNormal cuspidalBeaksTmb) Set.univ := by
    rw [isFrontOn_iff_relCurvs_ne_zero hw]
    intro q ⟨_, hqsing⟩
    right
    have hlam0 : tmbDensity cuspidalBeaks cuspidalBeaksTmb q = 0 :=
      (hw.signedAreaDensity_eq_zero_iff (mem_univ q)).mp
        ((hw.isFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero (mem_univ q)).mp hqsing)
    have hL : tmbLambda cuspidalBeaks cuspidalBeaksTmb q = !![1, 0; 0, 0] := by
      rw [cuspidalBeaks_tmbLambda, ← cuspidalBeaks_tmbDensity, hlam0]
    have hdetI_pos : 0 < (tmbFirstForm cuspidalBeaksTmb q).det :=
      (hw.tmbFirstForm_posDef (mem_univ q)).det_pos
    have hI00_pos : 0 < tmbFirstForm cuspidalBeaksTmb q 0 0 := by
      have hw0_ne : cuspidalBeaksTmb q 0 ≠ 0 := fun h0 ↦ by
        have := congrArg (fun v : ℝ³ ↦ v 0) h0; simp [cuspidalBeaksTmb] at this
      rw [tmbFirstForm_apply, real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw0_ne)
    have hsq_pos : 0 < √(4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1) := by positivity
    rw [tmbRelMeanCurv_of_diag hw (mem_univ q) 1 0
      (-(√(4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1))⁻¹) (-2 * q 1 ^ 2) (-2) hL (hII q)]
    have hval : (1 / 2) * -(√(4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1))⁻¹ *
        (tmbFirstForm cuspidalBeaksTmb q).det⁻¹ *
        (-2 * q 1 ^ 2 * tmbFirstForm cuspidalBeaksTmb q 1 1 * 0 +
          -2 * tmbFirstForm cuspidalBeaksTmb q 0 0 * 1) =
        (√(4 * q 0 ^ 2 * q 1 ^ 4 + 4 * q 1 ^ 2 + 1))⁻¹ *
          (tmbFirstForm cuspidalBeaksTmb q).det⁻¹ * tmbFirstForm cuspidalBeaksTmb q 0 0 := by ring
    rw [hval]
    exact (by positivity : (0 : ℝ) < _).ne'
  refine ⟨⟨⟨hw, hdense⟩, hfront⟩, not_isParallellySmoothableAt_of_sign_change hw fun r hr ↦ ?_⟩
  let q₁ : ℝ² := (toLp 2 ![0, r / 2] : ℝ²)
  let q₂ : ℝ² := (toLp 2 ![r / 2, 0] : ℝ²)
  refine ⟨q₁, ?_, q₂, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : q₁ - 0 = (r / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [q₁]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; simp; linarith
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : q₂ - 0 = (r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [q₂]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; simp; linarith
  · rw [cuspidalBeaks_tmbDensity]; simp [q₁]; nlinarith
  · rw [cuspidalBeaks_tmbDensity]; simp [q₂]; nlinarith

/-- `0` is a rank-1 singular point of `cuspidalBeaks` (Example 4.3). -/
theorem cuspidalBeaks_rankOne_zero : IsRankOneSingularPoint cuspidalBeaks 0 := by
  have hw := cuspidalBeaks_isTmb
  refine ⟨?_, fun h0 ↦ ?_⟩
  · by_contra hns
    have hne := (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ 0)).mp ⟨mem_univ 0, hns⟩
    simp [cuspidalBeaks_tmbDensity] at hne
  · have hL0 := (isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw (mem_univ 0)).mp h0
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hL0
    rw [cuspidalBeaks_tmbLambda] at h1
    simp at h1

/-- Cuspidal edge wavefront `x(u, v) = (u, v^2, v^3)` (Example 4.3). -/
def cuspidalEdge (q : ℝ²) : ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![q 0, (q 1) ^ 2, (q 1) ^ 3]

/-- Tangent moving base `Ω(u, v) = ((1, 0, 0), (0, 2, 3v))` for `cuspidalEdge`. -/
def cuspidalEdgeTmb (q : ℝ²) : Fin 2 → ℝ³ :=
  ![(EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0],
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 2, 3 * q 1]]

/-- **Example 4.3(3)**: `cuspidalEdge` is a proper wavefront on `ℝ²` with `λ_Ω(u, v) = v`, and
is NOT parallelly smoothable at `0`. -/
theorem cuspidalEdge_front_and_not_parallellySmoothable :
    IsProperFrontOn cuspidalEdge cuspidalEdgeTmb Set.univ ∧
      (∀ q : ℝ², tmbDensity cuspidalEdge cuspidalEdgeTmb q = q 1) ∧
      ¬IsParallellySmoothableAt cuspidalEdge cuspidalEdgeTmb Set.univ 0 := by
  have hmap : cuspidalEdge = fun r : ℝ² ↦ (toLp 2 ![r 0, r 1 ^ 2, r 1 ^ 3] : ℝ³) := rfl
  have hd0 : Differentiable ℝ (fun r : ℝ² ↦ r 0) := diff_coord0
  have hd1 : Differentiable ℝ (fun r : ℝ² ↦ r 1 ^ 2) := by fun_prop
  have hd2 : Differentiable ℝ (fun r : ℝ² ↦ r 1 ^ 3) := by fun_prop
  have hpart (q : ℝ²) : partialU cuspidalEdge q = cuspidalEdgeTmb q 0 ∧
      partialV cuspidalEdge q = (q 1) • cuspidalEdgeTmb q 1 := by
    have hw0 : cuspidalEdgeTmb q 0 = (toLp 2 ![1, 0, 0] : ℝ³) := rfl
    have hw1 : cuspidalEdgeTmb q 1 = (toLp 2 ![0, 2, 3 * q 1] : ℝ³) := rfl
    refine ⟨?_, ?_⟩
    · rw [hmap, partialU_toLp3 hd0 hd1 hd2, hw0]
      apply toLp3_ext
      · change partialU (fun r : ℝ² ↦ r 0) q = 1
        exact partialU_coord0 q
      · change partialU (fun r : ℝ² ↦ r 1 ^ 2) q = 0
        rw [partialU_pow diff_coord1 2 q, partialU_coord1]; ring
      · change partialU (fun r : ℝ² ↦ r 1 ^ 3) q = 0
        rw [partialU_pow diff_coord1 3 q, partialU_coord1]; ring
    · rw [hmap, partialV_toLp3 hd0 hd1 hd2, hw1]
      apply toLp3_ext
      · change partialV (fun r : ℝ² ↦ r 0) q = q 1 * 0
        rw [partialV_coord0]; ring
      · change partialV (fun r : ℝ² ↦ r 1 ^ 2) q = q 1 * 2
        rw [partialV_pow diff_coord1 2 q, partialV_coord1]; ring
      · change partialV (fun r : ℝ² ↦ r 1 ^ 3) q = q 1 * (3 * q 1)
        rw [partialV_pow diff_coord1 3 q, partialV_coord1]; ring
  have hcr_eq (q : ℝ²) : tmbCross cuspidalEdgeTmb q = (toLp 2 ![0, -3 * q 1, 2] : ℝ³) := by
    rw [tmbCross_def]
    have hw0 : cuspidalEdgeTmb q 0 = (toLp 2 ![1, 0, 0] : ℝ³) := rfl
    have hw1 : cuspidalEdgeTmb q 1 = (toLp 2 ![0, 2, 3 * q 1] : ℝ³) := rfl
    rw [hw0, hw1, cross3_toLp3]
    apply toLp3_ext <;> simp
  have hw : IsTangentMovingBaseOn cuspidalEdge cuspidalEdgeTmb Set.univ := by
    have hxd : ContDiff ℝ ∞ cuspidalEdge :=
      contDiff_toLp3 contDiff_coord0 (contDiff_coord1.pow 2) (contDiff_coord1.pow 3)
    have hwd : ContDiff ℝ ∞ cuspidalEdgeTmb :=
      contDiff_frame2 (contDiff_toLp3 contDiff_const contDiff_const contDiff_const)
        (contDiff_toLp3 contDiff_const contDiff_const (contDiff_const.mul contDiff_coord1))
    refine ⟨isOpen_univ, hxd.contDiffOn, hwd.contDiffOn, fun q _ ↦ ?_⟩
    have hli : LinearIndependent ℝ (cuspidalEdgeTmb q) := by
      have heq : cuspidalEdgeTmb q = ![cuspidalEdgeTmb q 0, cuspidalEdgeTmb q 1] := by
        ext i; fin_cases i <;> rfl
      rw [heq]; refine linearIndependent_fin2_of_det2 (Or.inl ?_)
      simp [cuspidalEdgeTmb]
    exact ⟨hli, (hpart q).1 ▸ Submodule.subset_span ⟨0, rfl⟩,
      (hpart q).2 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)⟩
  have hlam (q : ℝ²) : tmbDensity cuspidalEdge cuspidalEdgeTmb q = q 1 := by
    rw [tmbDensity_def, tmbLambda_eq_of_partial_eq hw (mem_univ q) 1 0 0 (q 1)
      (by rw [(hpart q).1]; module) (by rw [(hpart q).2]; module), Matrix.det_fin_two]
    simp
  have hdense : (Set.univ : Set ℝ²) ⊆ closure (Set.univ \ singularSet cuspidalEdge) := by
    intro q _
    rw [Metric.mem_closure_iff]
    intro ε hε
    let v₁ : ℝ := if q 1 = 0 then ε / 2 else q 1
    let r : ℝ² := (toLp 2 ![q 0, v₁] : ℝ²)
    have hv₁_ne : v₁ ≠ 0 := by
      dsimp [v₁]; split_ifs with h
      · linarith
      · exact h
    refine ⟨r, (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ r)).mpr (by
      rw [hlam]; exact hv₁_ne), ?_⟩
    have hdiff : q - r = (q 1 - v₁) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [r, v₁]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]; simp
    dsimp [v₁]; split_ifs with h
    · simp [h, abs_of_pos (by linarith : 0 < ε / 2), hε]
    · simp [hε]
  have hfront : IsFrontOn cuspidalEdge (tmbNormal cuspidalEdgeTmb) Set.univ := by
    rw [isFrontOn_iff_relCurvs_ne_zero hw]
    intro q ⟨_, hqsing⟩
    right
    have hq1 : q 1 = 0 := by
      rw [← hlam q]
      exact (hw.signedAreaDensity_eq_zero_iff (mem_univ q)).mp
        ((hw.isFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero (mem_univ q)).mp hqsing)
    have hL : tmbLambda cuspidalEdge cuspidalEdgeTmb q = !![1, 0; 0, 0] := by
      rw [tmbLambda_eq_of_partial_eq hw (mem_univ q) 1 0 0 0
        (by rw [(hpart q).1]; module) (by rw [(hpart q).2, hq1]; simp)]
    let c : ℝ² → ℝ³ := fun r ↦ (toLp 2 ![0, -3 * r 1, 2] : ℝ³)
    let d : ℝ² → ℝ := fun r ↦ 9 * r 1 ^ 2 + 4
    have hc1 : Differentiable ℝ (fun r : ℝ² ↦ -3 * r 1) := by fun_prop
    have hc_diff : Differentiable ℝ c :=
      diff_toLp3 (differentiable_const _) hc1 (differentiable_const _)
    have hd_diff : Differentiable ℝ d := by dsimp [d]; fun_prop
    have hII : tmbSecondForm cuspidalEdgeTmb q = -(√(d q))⁻¹ • !![0, 0; 0, -6] := by
      rw [tmbSecondForm_eq_of_cross hcr_eq (hc_diff q)
        (fun r ↦ by rw [norm_toLp3_eq_sqrt, Real.sq_sqrt (by positivity)]; dsimp [d]; ring)
        (hd_diff q) (by dsimp [d]; positivity)]
      have hcu : partialU c q = (toLp 2 ![0, 0, 0] : ℝ³) := by
        rw [partialU_toLp3 (differentiable_const _) hc1 (differentiable_const _)]
        apply toLp3_ext
        · change partialU (fun _ : ℝ² ↦ (0 : ℝ)) q = 0
          exact partialU_const 0 q
        · change partialU (fun r : ℝ² ↦ -3 * r 1) q = 0
          rw [partialU_mul (by fun_prop) (by fun_prop), partialU_const, partialU_coord1]; ring
        · change partialU (fun _ : ℝ² ↦ (2 : ℝ)) q = 0
          exact partialU_const 2 q
      have hcv : partialV c q = (toLp 2 ![0, -3, 0] : ℝ³) := by
        rw [partialV_toLp3 (differentiable_const _) hc1 (differentiable_const _)]
        apply toLp3_ext
        · change partialV (fun _ : ℝ² ↦ (0 : ℝ)) q = 0
          exact partialV_const 0 q
        · change partialV (fun r : ℝ² ↦ -3 * r 1) q = -3
          rw [partialV_mul (by fun_prop) (by fun_prop), partialV_const, partialV_coord1]; ring
        · change partialV (fun _ : ℝ² ↦ (2 : ℝ)) q = 0
          exact partialV_const 2 q
      have hw0 : cuspidalEdgeTmb q 0 = (toLp 2 ![1, 0, 0] : ℝ³) := rfl
      have hw1 : cuspidalEdgeTmb q 1 = (toLp 2 ![0, 2, 3 * q 1] : ℝ³) := rfl
      rw [hcu, hcv]; congr 1
      exact inner_mat2_eq
        (by rw [hw0, inner_toLp3]; ring) (by rw [hw0, inner_toLp3]; ring)
        (by rw [hw1, inner_toLp3]; ring) (by rw [hw1, inner_toLp3]; ring)
    have hdetI_pos : 0 < (tmbFirstForm cuspidalEdgeTmb q).det :=
      (hw.tmbFirstForm_posDef (mem_univ q)).det_pos
    have hI00_pos : 0 < tmbFirstForm cuspidalEdgeTmb q 0 0 := by
      have hw0_ne : cuspidalEdgeTmb q 0 ≠ 0 := fun h0 ↦ by
        have := congrArg (fun v : ℝ³ ↦ v 0) h0; simp [cuspidalEdgeTmb] at this
      rw [tmbFirstForm_apply, real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw0_ne)
    have hsq_pos : 0 < √(d q) := Real.sqrt_pos.mpr (by dsimp [d]; positivity)
    rw [tmbRelMeanCurv_of_diag hw (mem_univ q) 1 0 (-(√(d q))⁻¹) 0 (-6) hL hII]
    have hval : (1 / 2) * -(√(d q))⁻¹ * (tmbFirstForm cuspidalEdgeTmb q).det⁻¹ *
        (0 * tmbFirstForm cuspidalEdgeTmb q 1 1 * 0 + -6 * tmbFirstForm cuspidalEdgeTmb q 0 0 * 1) =
        3 * (√(d q))⁻¹ * (tmbFirstForm cuspidalEdgeTmb q).det⁻¹ *
          tmbFirstForm cuspidalEdgeTmb q 0 0 := by ring
    rw [hval]
    exact (by positivity : (0 : ℝ) < _).ne'
  refine ⟨⟨⟨hw, hdense⟩, hfront⟩, hlam,
    not_isParallellySmoothableAt_of_sign_change hw fun r hr ↦ ?_⟩
  let q₁ : ℝ² := (toLp 2 ![0, r / 2] : ℝ²)
  let q₂ : ℝ² := (toLp 2 ![0, -r / 2] : ℝ²)
  refine ⟨q₁, ?_, q₂, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : q₁ - 0 = (r / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [q₁]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; simp; linarith
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : q₂ - 0 = (-r / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [q₂]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]; simp; linarith
  · rw [hlam]; simp [q₁]; linarith
  · rw [hlam]; simp [q₂]; linarith

/-- `0` is a rank-1 singular point of `cuspidalEdge` (Example 4.3). -/
theorem cuspidalEdge_rankOne_zero : IsRankOneSingularPoint cuspidalEdge 0 := by
  obtain ⟨hpf, hlam, _⟩ := cuspidalEdge_front_and_not_parallellySmoothable
  have hw := hpf.1.1
  refine ⟨?_, fun h0 ↦ ?_⟩
  · by_contra hns
    have hne := (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ 0)).mp ⟨mem_univ 0, hns⟩
    simp [hlam] at hne
  · have hu : partialU cuspidalEdge 0 = cuspidalEdgeTmb 0 0 := by
      have hmap : cuspidalEdge = fun r : ℝ² ↦ (toLp 2 ![r 0, r 1 ^ 2, r 1 ^ 3] : ℝ³) := rfl
      rw [hmap, partialU_toLp3 diff_coord0 (by fun_prop) (by fun_prop)]
      apply toLp3_ext
      · change partialU (fun r : ℝ² ↦ r 0) 0 = 1; exact partialU_coord0 0
      · change partialU (fun r : ℝ² ↦ r 1 ^ 2) 0 = 0
        rw [partialU_pow diff_coord1 2 0, partialU_coord1]; ring
      · change partialU (fun r : ℝ² ↦ r 1 ^ 3) 0 = 0
        rw [partialU_pow diff_coord1 3 0, partialU_coord1]; ring
    have hL0 := (isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw (mem_univ 0)).mp h0
    have hsum := hw.paramTangent_eq_sum_base (mem_univ 0) 0
    rw [← partialU_eq_paramTangent, hu, hL0] at hsum
    have h1 := congrArg (fun v : ℝ³ ↦ v 0) hsum
    simp [cuspidalEdgeTmb] at h1

/-- Swallowtail wavefront `x(u, v) = (3 u^4 + u^2 v, 4 u^3 + 2 u v, v)` (Example 4.3). -/
def swallowtail (q : ℝ²) : ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![3 * (q 0) ^ 4 + (q 0) ^ 2 * (q 1), 4 * (q 0) ^ 3 + 2 * (q 0) * (q 1), q 1]

/-- Tangent moving base `Ω(u, v) = ((u, 1, 0), (u^2, 2u, 1))` for `swallowtail`. -/
def swallowtailTmb (q : ℝ²) : Fin 2 → ℝ³ :=
  ![(EuclideanSpace.equiv (Fin 3) ℝ).symm ![q 0, 1, 0],
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![(q 0) ^ 2, 2 * q 0, 1]]

/-- **Example 4.3(4)**: `swallowtail` is a proper wavefront on `ℝ²` with
`λ_Ω(u, v) = 12 u^2 + 2 v`, and is NOT parallelly smoothable at `0`. -/
theorem swallowtail_front_and_not_parallellySmoothable :
    IsProperFrontOn swallowtail swallowtailTmb Set.univ ∧
      (∀ q : ℝ², tmbDensity swallowtail swallowtailTmb q = 12 * (q 0) ^ 2 + 2 * (q 1)) ∧
      ¬IsParallellySmoothableAt swallowtail swallowtailTmb Set.univ 0 := by
  have hmap : swallowtail = fun r : ℝ² ↦ (toLp 2
      ![3 * r 0 ^ 4 + r 0 ^ 2 * r 1, 4 * r 0 ^ 3 + 2 * r 0 * r 1, r 1] : ℝ³) := rfl
  have hd0 : Differentiable ℝ (fun r : ℝ² ↦ 3 * r 0 ^ 4 + r 0 ^ 2 * r 1) := by fun_prop
  have hd1 : Differentiable ℝ (fun r : ℝ² ↦ 4 * r 0 ^ 3 + 2 * r 0 * r 1) := by fun_prop
  have hd2 : Differentiable ℝ (fun r : ℝ² ↦ r 1) := diff_coord1
  have hpart (q : ℝ²) :
      partialU swallowtail q = (12 * q 0 ^ 2 + 2 * q 1) • swallowtailTmb q 0 ∧
      partialV swallowtail q = swallowtailTmb q 1 := by
    have hw0 : swallowtailTmb q 0 = (toLp 2 ![q 0, 1, 0] : ℝ³) := rfl
    have hw1 : swallowtailTmb q 1 = (toLp 2 ![q 0 ^ 2, 2 * q 0, 1] : ℝ³) := rfl
    refine ⟨?_, ?_⟩
    · rw [hmap, partialU_toLp3 hd0 hd1 hd2, hw0]
      apply toLp3_ext
      · change partialU (fun r : ℝ² ↦ 3 * r 0 ^ 4 + r 0 ^ 2 * r 1) q =
          (12 * q 0 ^ 2 + 2 * q 1) * q 0
        rw [partialU_add (by fun_prop) (by fun_prop), partialU_mul (by fun_prop) (by fun_prop),
          partialU_const, partialU_pow diff_coord0 4 q, partialU_mul (by fun_prop) (by fun_prop),
          partialU_pow diff_coord0 2 q, partialU_coord0, partialU_coord1]; ring
      · change partialU (fun r : ℝ² ↦ 4 * r 0 ^ 3 + 2 * r 0 * r 1) q =
          (12 * q 0 ^ 2 + 2 * q 1) * 1
        rw [partialU_add (by fun_prop) (by fun_prop), partialU_mul (by fun_prop) (by fun_prop),
          partialU_const, partialU_pow diff_coord0 3 q, partialU_mul (by fun_prop) (by fun_prop),
          partialU_mul (by fun_prop) (by fun_prop), partialU_const, partialU_coord0,
          partialU_coord1]; ring
      · change partialU (fun r : ℝ² ↦ r 1) q = (12 * q 0 ^ 2 + 2 * q 1) * 0
        rw [partialU_coord1]; ring
    · rw [hmap, partialV_toLp3 hd0 hd1 hd2, hw1]
      apply toLp3_ext
      · change partialV (fun r : ℝ² ↦ 3 * r 0 ^ 4 + r 0 ^ 2 * r 1) q = q 0 ^ 2
        rw [partialV_add (by fun_prop) (by fun_prop), partialV_mul (by fun_prop) (by fun_prop),
          partialV_const, partialV_pow diff_coord0 4 q, partialV_mul (by fun_prop) (by fun_prop),
          partialV_pow diff_coord0 2 q, partialV_coord0, partialV_coord1]; ring
      · change partialV (fun r : ℝ² ↦ 4 * r 0 ^ 3 + 2 * r 0 * r 1) q = 2 * q 0
        rw [partialV_add (by fun_prop) (by fun_prop), partialV_mul (by fun_prop) (by fun_prop),
          partialV_const, partialV_pow diff_coord0 3 q, partialV_mul (by fun_prop) (by fun_prop),
          partialV_mul (by fun_prop) (by fun_prop), partialV_const, partialV_coord0,
          partialV_coord1]; ring
      · change partialV (fun r : ℝ² ↦ r 1) q = 1
        exact partialV_coord1 q
  have hcr_eq (q : ℝ²) : tmbCross swallowtailTmb q = (toLp 2 ![1, -q 0, q 0 ^ 2] : ℝ³) := by
    rw [tmbCross_def]
    have hw0 : swallowtailTmb q 0 = (toLp 2 ![q 0, 1, 0] : ℝ³) := rfl
    have hw1 : swallowtailTmb q 1 = (toLp 2 ![q 0 ^ 2, 2 * q 0, 1] : ℝ³) := rfl
    rw [hw0, hw1, cross3_toLp3]
    apply toLp3_ext
    · simp
    · simp
    · simp; ring
  have hw : IsTangentMovingBaseOn swallowtail swallowtailTmb Set.univ := by
    have hxd : ContDiff ℝ ∞ swallowtail :=
      contDiff_toLp3
        ((contDiff_const.mul (contDiff_coord0.pow 4)).add
          ((contDiff_coord0.pow 2).mul contDiff_coord1))
        ((contDiff_const.mul (contDiff_coord0.pow 3)).add
          ((contDiff_const.mul contDiff_coord0).mul contDiff_coord1))
        contDiff_coord1
    have hwd : ContDiff ℝ ∞ swallowtailTmb :=
      contDiff_frame2
        (contDiff_toLp3 contDiff_coord0 contDiff_const contDiff_const)
        (contDiff_toLp3 (contDiff_coord0.pow 2) (contDiff_const.mul contDiff_coord0) contDiff_const)
    refine ⟨isOpen_univ, hxd.contDiffOn, hwd.contDiffOn, fun q _ ↦ ?_⟩
    have hli : LinearIndependent ℝ (swallowtailTmb q) := by
      have heq : swallowtailTmb q = ![swallowtailTmb q 0, swallowtailTmb q 1] := by
        ext i; fin_cases i <;> rfl
      rw [heq]; refine linearIndependent_fin2_of_det2 (Or.inr (Or.inr ?_))
      simp [swallowtailTmb]
    exact ⟨hli, (hpart q).1 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩),
      (hpart q).2 ▸ Submodule.subset_span ⟨1, rfl⟩⟩
  have hlam (q : ℝ²) : tmbDensity swallowtail swallowtailTmb q = 12 * (q 0) ^ 2 + 2 * (q 1) := by
    rw [tmbDensity_def, tmbLambda_eq_of_partial_eq hw (mem_univ q)
      (12 * q 0 ^ 2 + 2 * q 1) 0 0 1 (by rw [(hpart q).1]; module) (by rw [(hpart q).2]; module),
      Matrix.det_fin_two]
    simp
  have hdense : (Set.univ : Set ℝ²) ⊆ closure (Set.univ \ singularSet swallowtail) := by
    intro q _
    rw [Metric.mem_closure_iff]
    intro ε hε
    let v₁ : ℝ := if 12 * q 0 ^ 2 + 2 * q 1 = 0 then q 1 + ε / 2 else q 1
    let r : ℝ² := (toLp 2 ![q 0, v₁] : ℝ²)
    have hlam_ne : 12 * q 0 ^ 2 + 2 * v₁ ≠ 0 := by
      dsimp [v₁]; split_ifs with h
      · linarith
      · exact h
    refine ⟨r, (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ r)).mpr (by
      rw [hlam]; exact hlam_ne), ?_⟩
    have hdiff : q - r = (q 1 - v₁) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [r, v₁]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      PiLp.norm_single, norm_one, mul_one]
    dsimp [v₁]; split_ifs with h
    · rw [show q 1 - (q 1 + ε / 2) = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
    · simp [hε]
  have hfront : IsFrontOn swallowtail (tmbNormal swallowtailTmb) Set.univ := by
    rw [isFrontOn_iff_relCurvs_ne_zero hw]
    intro q ⟨_, hqsing⟩
    right
    have hlam0 : tmbDensity swallowtail swallowtailTmb q = 0 :=
      (hw.signedAreaDensity_eq_zero_iff (mem_univ q)).mp
        ((hw.isFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero (mem_univ q)).mp hqsing)
    have hL : tmbLambda swallowtail swallowtailTmb q = !![0, 0; 0, 1] := by
      rw [hlam] at hlam0
      rw [tmbLambda_eq_of_partial_eq hw (mem_univ q) 0 0 0 1
        (by rw [(hpart q).1, hlam0]; simp) (by rw [(hpart q).2]; module)]
    let c : ℝ² → ℝ³ := fun r ↦ (toLp 2 ![1, -r 0, r 0 ^ 2] : ℝ³)
    let d : ℝ² → ℝ := fun r ↦ 1 + r 0 ^ 2 + r 0 ^ 4
    have hc1 : Differentiable ℝ (fun r : ℝ² ↦ -r 0) := by fun_prop
    have hc2 : Differentiable ℝ (fun r : ℝ² ↦ r 0 ^ 2) := by fun_prop
    have hc_diff : Differentiable ℝ c := diff_toLp3 (differentiable_const _) hc1 hc2
    have hd_diff : Differentiable ℝ d := by dsimp [d]; fun_prop
    have hII : tmbSecondForm swallowtailTmb q = -(√(d q))⁻¹ • !![-1, 0; 0, 0] := by
      rw [tmbSecondForm_eq_of_cross hcr_eq (hc_diff q)
        (fun r ↦ by rw [norm_toLp3_eq_sqrt, Real.sq_sqrt (by positivity)]; dsimp [d]; ring)
        (hd_diff q) (by dsimp [d]; positivity)]
      have hcu : partialU c q = (toLp 2 ![0, -1, 2 * q 0] : ℝ³) := by
        rw [partialU_toLp3 (differentiable_const _) hc1 hc2]
        apply toLp3_ext
        · change partialU (fun _ : ℝ² ↦ (1 : ℝ)) q = 0
          exact partialU_const 1 q
        · change partialU (fun r : ℝ² ↦ -r 0) q = -1
          rw [partialU_neg, partialU_coord0]
        · change partialU (fun r : ℝ² ↦ r 0 ^ 2) q = 2 * q 0
          rw [partialU_pow diff_coord0 2 q, partialU_coord0]; ring
      have hcv : partialV c q = (toLp 2 ![0, 0, 0] : ℝ³) := by
        rw [partialV_toLp3 (differentiable_const _) hc1 hc2]
        apply toLp3_ext
        · change partialV (fun _ : ℝ² ↦ (1 : ℝ)) q = 0
          exact partialV_const 1 q
        · change partialV (fun r : ℝ² ↦ -r 0) q = 0
          rw [partialV_neg, partialV_coord0, neg_zero]
        · change partialV (fun r : ℝ² ↦ r 0 ^ 2) q = 0
          rw [partialV_pow diff_coord0 2 q, partialV_coord0]; ring
      have hw0 : swallowtailTmb q 0 = (toLp 2 ![q 0, 1, 0] : ℝ³) := rfl
      have hw1 : swallowtailTmb q 1 = (toLp 2 ![q 0 ^ 2, 2 * q 0, 1] : ℝ³) := rfl
      rw [hcu, hcv]; congr 1
      exact inner_mat2_eq
        (by rw [hw0, inner_toLp3]; ring) (by rw [hw0, inner_toLp3]; ring)
        (by rw [hw1, inner_toLp3]; ring) (by rw [hw1, inner_toLp3]; ring)
    have hdetI_pos : 0 < (tmbFirstForm swallowtailTmb q).det :=
      (hw.tmbFirstForm_posDef (mem_univ q)).det_pos
    have hI11_pos : 0 < tmbFirstForm swallowtailTmb q 1 1 := by
      have hw1_ne : swallowtailTmb q 1 ≠ 0 := fun h0 ↦ by
        have := congrArg (fun v : ℝ³ ↦ v 2) h0; simp [swallowtailTmb] at this
      rw [tmbFirstForm_apply, real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw1_ne)
    have hsq_pos : 0 < √(d q) := Real.sqrt_pos.mpr (by dsimp [d]; positivity)
    rw [tmbRelMeanCurv_of_diag hw (mem_univ q) 0 1 (-(√(d q))⁻¹) (-1) 0 hL hII]
    have hval : (1 / 2) * -(√(d q))⁻¹ * (tmbFirstForm swallowtailTmb q).det⁻¹ *
        (-1 * tmbFirstForm swallowtailTmb q 1 1 * 1 + 0 * tmbFirstForm swallowtailTmb q 0 0 * 0) =
        (1 / 2) * (√(d q))⁻¹ * (tmbFirstForm swallowtailTmb q).det⁻¹ *
          tmbFirstForm swallowtailTmb q 1 1 := by ring
    rw [hval]
    exact (by positivity : (0 : ℝ) < _).ne'
  refine ⟨⟨⟨hw, hdense⟩, hfront⟩, hlam,
    not_isParallellySmoothableAt_of_sign_change hw fun r hr ↦ ?_⟩
  let q₁ : ℝ² := (toLp 2 ![0, r / 2] : ℝ²)
  let q₂ : ℝ² := (toLp 2 ![0, -r / 2] : ℝ²)
  refine ⟨q₁, ?_, q₂, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : q₁ - 0 = (r / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [q₁]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; simp; linarith
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : q₂ - 0 = (-r / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [q₂]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]; simp; linarith
  · rw [hlam]; simp [q₁]; linarith
  · rw [hlam]; simp [q₂]; linarith

/-- `0` is a rank-1 singular point of `swallowtail` (Example 4.3). -/
theorem swallowtail_rankOne_zero : IsRankOneSingularPoint swallowtail 0 := by
  obtain ⟨hpf, hlam, _⟩ := swallowtail_front_and_not_parallellySmoothable
  have hw := hpf.1.1
  refine ⟨?_, fun h0 ↦ ?_⟩
  · by_contra hns
    have hne := (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ 0)).mp ⟨mem_univ 0, hns⟩
    simp [hlam] at hne
  · have hL0 := (isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw (mem_univ 0)).mp h0
    have hsum := hw.paramTangent_eq_sum_base (mem_univ 0) 1
    rw [← partialV_eq_paramTangent, hL0] at hsum
    have h1 := congrArg (fun v : ℝ³ ↦ v 2) hsum
    have hmap : swallowtail = fun r : ℝ² ↦ (toLp 2
        ![3 * r 0 ^ 4 + r 0 ^ 2 * r 1, 4 * r 0 ^ 3 + 2 * r 0 * r 1, r 1] : ℝ³) := rfl
    rw [hmap, partialV_toLp3 (by fun_prop) (by fun_prop) diff_coord1] at h1
    have h2 : partialV (fun r : ℝ² ↦ r 1) 0 = 0 := by simpa using h1
    rw [partialV_coord1] at h2
    exact one_ne_zero h2

end

end Papers.arxiv_2011_09511
