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
# Source Discrepancies, Counterexamples, and Repaired Theorems (`arXiv:2011.09511v2`)

Formalizes concrete counterexamples on genuine proper wavefronts and sharp repaired statements for
two statement discrepancies in T. A. Medina-Tejeda, *Extendibility and boundedness of invariants on
singularities of wavefronts* (`arXiv:2011.09511v2`), verified under standard Lean axioms (see
`Papers/arxiv_2011_09511/ErrataLemma36.lean` for the third discrepancy, in Lemma 3.1):

1. **Proposition 3.3 (orientation-reversing coordinate invariance)**: the source states
   $H_{\Omega^h} = H_\Omega \circ h$ and $k_{i\Omega^h} = k_{i\Omega} \circ h$ for any
   diffeomorphism $h : V \to U$. When $\det(Dh) < 0$, the pullback frame $\Omega^h = (\Omega \circ
   h) Dh$ reverses the orientation of the induced unit normal, flipping the sign:
   $H_{\Omega^h} = -(H_\Omega \circ h)$. On $\mathbf{x}(u,v) = (u, v, \frac{1}{2}(u^2 + v^2))$
   with $h(u,v) = (v, u)$ ($\det Dh(0) = -1$), we prove $H_{\Omega^h}(0) = -1 \neq 1 =
   H_\Omega(h(0))$ and $k_{1\Omega^h}(0) = -1 \neq 1 = k_{1\Omega}(h(0))$.
2. **Corollary 5.2(1) (index assignment of smoothly extendable principal curvature)**: at a
   parallelly smoothable rank-0 singularity $p$ with $H_\Omega \ge 0$ (resp. $H_\Omega \le 0$) on a
   neighborhood $V$, the source states that $k_2$ (resp. $k_1$) admits a $C^\infty$ extension to
   $V \setminus \Sigma(\mathbf{x})_0$. By Proposition 4.1(1)–(2), $H_\Omega > 0$ at a rank-1
   singular point forces $k_{2\Omega} = 2 H_\Omega > 0$ and $k_{1\Omega} = 0$, so $k_1$ extends
   smoothly while $|k_2| \to \infty$. On $\mathbf{x}(u,v) = (u^3, v^3, \frac{3}{4}(u^4 + v^4))$
   with $\Omega = ((1,0,u), (0,1,v))$, we prove $H_\Omega \ge 0$ everywhere and show that on
   every open neighborhood $V$ of $0$, $k_2$ fails to extend smoothly across $V \setminus
   \Sigma(\mathbf{x})_0$, whereas $k_1$ extends smoothly to $\mathbb{R}^2 \setminus \{0\}$. We
   also establish the repaired local extension theorem.

## Main declarations

- `Papers.arxiv_2011_09511.errataProp35Map`, `Papers.arxiv_2011_09511.errataProp35Tmb`,
  `Papers.arxiv_2011_09511.errataProp35Swap`,
  `Papers.arxiv_2011_09511.errataProp35_relMeanCurv_and_principalCurv_counterexample`.
- `Papers.arxiv_2011_09511.errataCor55Map`, `Papers.arxiv_2011_09511.errataCor55Tmb`,
  `Papers.arxiv_2011_09511.errataCor55_not_hasSmoothExtensionOn_principalCurv2`,
  `Papers.arxiv_2011_09511.errataCor55_hasSmoothExtensionOn_principalCurv1`,
  `Papers.arxiv_2011_09511.exists_nhds_smooth_extension_principalCurv_of_rankOne_off_rankZero`.
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix Set Topology WaveFront WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2011_09511

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private calculus helpers for explicit surfaces `ℝ² → ℝ³` -/

private lemma toLp3_ext {x y : ℝ³} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i; fin_cases i <;> assumption

private lemma toLp3_eq_toLp3 {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (h0 : a₀ = b₀) (h1 : a₁ = b₁) (h2 : a₂ = b₂) :
    (toLp 2 ![a₀, a₁, a₂] : ℝ³) = (toLp 2 ![b₀, b₁, b₂] : ℝ³) := by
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
  contDiff_coord0.differentiable (by simp)

private lemma diff_coord1 : Differentiable ℝ (fun q : ℝ² ↦ q 1) :=
  contDiff_coord1.differentiable (by simp)

private lemma diff_neg_coord0 : Differentiable ℝ (fun q : ℝ² ↦ -q 0) := diff_coord0.neg

private lemma diff_neg_coord1 : Differentiable ℝ (fun q : ℝ² ↦ -q 1) := diff_coord1.neg

private lemma diff_sq_coord0 : Differentiable ℝ (fun q : ℝ² ↦ q 0 ^ 2) := diff_coord0.pow 2

private lemma diff_sq_coord1 : Differentiable ℝ (fun q : ℝ² ↦ q 1 ^ 2) := diff_coord1.pow 2

private lemma diff_cube_coord0 : Differentiable ℝ (fun q : ℝ² ↦ q 0 ^ 3) := diff_coord0.pow 3

private lemma diff_cube_coord1 : Differentiable ℝ (fun q : ℝ² ↦ q 1 ^ 3) := diff_coord1.pow 3

private lemma diff_fourth_coord0 : Differentiable ℝ (fun q : ℝ² ↦ q 0 ^ 4) := diff_coord0.pow 4

private lemma diff_fourth_coord1 : Differentiable ℝ (fun q : ℝ² ↦ q 1 ^ 4) := diff_coord1.pow 4

private lemma contDiff_toLp3 {f₀ f₁ f₂ : ℝ² → ℝ}
    (h0 : ContDiff ℝ ∞ f₀) (h1 : ContDiff ℝ ∞ f₁) (h2 : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun q : ℝ² ↦ (toLp 2 ![f₀ q, f₁ q, f₂ q] : ℝ³)) := by
  have hpi : ContDiff ℝ ∞ (fun q : ℝ² ↦ (![f₀ q, f₁ q, f₂ q] : Fin 3 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp hpi

private lemma contDiff_frame2 {w₀ w₁ : ℝ² → ℝ³}
    (h0 : ContDiff ℝ ∞ w₀) (h1 : ContDiff ℝ ∞ w₁) :
    ContDiff ℝ ∞ (fun q : ℝ² ↦ (![w₀ q, w₁ q] : Fin 2 → ℝ³)) :=
  contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption

private lemma partialU_coord0 (q : ℝ²) : partialU (fun r : ℝ² ↦ r 0) q = 1 := by
  change partialU (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) q = 1
  rw [partialU_def, (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.fderiv]
  simp [PiLp.proj_apply]

private lemma partialV_coord0 (q : ℝ²) : partialV (fun r : ℝ² ↦ r 0) q = 0 := by
  change partialV (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) q = 0
  rw [partialV_def, (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.fderiv]
  simp [PiLp.proj_apply]

private lemma partialU_coord1 (q : ℝ²) : partialU (fun r : ℝ² ↦ r 1) q = 0 := by
  change partialU (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) q = 0
  rw [partialU_def, (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.fderiv]
  simp [PiLp.proj_apply]

private lemma partialV_coord1 (q : ℝ²) : partialV (fun r : ℝ² ↦ r 1) q = 1 := by
  change partialV (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) q = 1
  rw [partialV_def, (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.fderiv]
  simp [PiLp.proj_apply]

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
  have h := (hg.comp_hasFDerivAt q hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun r ↦ g (f r)) q = _ at h
  rw [partialU_def, h]
  simp [partialU_def]

private lemma partialV_comp_real {g : ℝ → ℝ} {f : ℝ² → ℝ} {g' : ℝ} {q : ℝ²}
    (hg : HasDerivAt g g' (f q)) (hf : DifferentiableAt ℝ f q) :
    partialV (fun r ↦ g (f r)) q = g' * partialV f q := by
  have h := (hg.comp_hasFDerivAt q hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun r ↦ g (f r)) q = _ at h
  rw [partialV_def, h]
  simp [partialV_def]

private lemma partialU_toLp3 {f₀ f₁ f₂ : ℝ² → ℝ}
    (h0 : Differentiable ℝ f₀) (h1 : Differentiable ℝ f₁) (h2 : Differentiable ℝ f₂) (q : ℝ²) :
    partialU (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) q =
      (toLp 2 ![partialU f₀ q, partialU f₁ q, partialU f₂ q] : ℝ³) := by
  have hpi : Differentiable ℝ (fun r : ℝ² ↦ (![f₀ r, f₁ r, f₂ r] : Fin 3 → ℝ)) :=
    differentiable_pi.mpr fun i ↦ by fin_cases i <;> assumption
  have hf : Differentiable ℝ (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiable.comp hpi
  have hcomp (i : Fin 3) :
      (partialU (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) q) i =
        partialU (fun r : ℝ² ↦ (![f₀ r, f₁ r, f₂ r] : Fin 3 → ℝ) i) q := by
    have h := ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp q
      (hf q).hasFDerivAt).fderiv
    exact (congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single 0 1)) h).symm
  apply toLp3_ext <;> simp [hcomp]

private lemma partialV_toLp3 {f₀ f₁ f₂ : ℝ² → ℝ}
    (h0 : Differentiable ℝ f₀) (h1 : Differentiable ℝ f₁) (h2 : Differentiable ℝ f₂) (q : ℝ²) :
    partialV (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) q =
      (toLp 2 ![partialV f₀ q, partialV f₁ q, partialV f₂ q] : ℝ³) := by
  have hpi : Differentiable ℝ (fun r : ℝ² ↦ (![f₀ r, f₁ r, f₂ r] : Fin 3 → ℝ)) :=
    differentiable_pi.mpr fun i ↦ by fin_cases i <;> assumption
  have hf : Differentiable ℝ (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiable.comp hpi
  have hcomp (i : Fin 3) :
      (partialV (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) q) i =
        partialV (fun r : ℝ² ↦ (![f₀ r, f₁ r, f₂ r] : Fin 3 → ℝ) i) q := by
    have h := ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp q
      (hf q).hasFDerivAt).fderiv
    exact (congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single 1 1)) h).symm
  apply toLp3_ext <;> simp [hcomp]

private lemma linearIndependent_fin2_of_det2 {v₀ v₁ : ℝ³}
    (h : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0 ∨
         v₀ 0 * v₁ 2 - v₀ 2 * v₁ 0 ≠ 0 ∨
         v₀ 1 * v₁ 2 - v₀ 2 * v₁ 1 ≠ 0) :
    LinearIndependent ℝ ![v₀, v₁] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • v₀ + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
  have e0 : c 0 * v₀ 0 + c 1 * v₁ 0 = 0 := by
    simpa using congrArg (fun z : ℝ³ ↦ z 0) hsum
  have e1 : c 0 * v₀ 1 + c 1 * v₁ 1 = 0 := by
    simpa using congrArg (fun z : ℝ³ ↦ z 1) hsum
  have e2 : c 0 * v₀ 2 + c 1 * v₁ 2 = 0 := by
    simpa using congrArg (fun z : ℝ³ ↦ z 2) hsum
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
      rw [sub_add_sub_comm]
      exact sub_eq_zero.mpr h0.symm)
    fin_cases j
    · exact sub_eq_zero.mp (hc 0)
    · exact sub_eq_zero.mp (hc 1)
  · have h1 := hw.paramTangent_eq_sum_base hq 1
    rw [← partialV_eq_paramTangent, hv] at h1
    have hc := hli ![tmbLambda x w q 1 0 - a₁₀, tmbLambda x w q 1 1 - a₁₁] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
      rw [sub_add_sub_comm]
      exact sub_eq_zero.mpr h1.symm)
    fin_cases j
    · exact sub_eq_zero.mp (hc 0)
    · exact sub_eq_zero.mp (hc 1)

private lemma tmbMu_eq_of_partial_tmbNormal_eq {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U)
    (b₀₀ b₀₁ b₁₀ b₁₁ : ℝ)
    (hu : partialU (tmbNormal w) q = b₀₀ • w q 0 + b₀₁ • w q 1)
    (hv : partialV (tmbNormal w) q = b₁₀ • w q 0 + b₁₁ • w q 1) :
    tmbMu w q = !![b₀₀, b₀₁; b₁₀, b₁₁] := by
  have hli := Fintype.linearIndependent_iff.mp (hw.linearIndependent hq)
  ext i j
  fin_cases i
  · have h0 := hw.paramTangent_tmbNormal_eq_sum_base hq 0
    rw [← partialU_eq_paramTangent, hu] at h0
    have hc := hli ![tmbMu w q 0 0 - b₀₀, tmbMu w q 0 1 - b₀₁] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
      rw [sub_add_sub_comm]
      exact sub_eq_zero.mpr h0.symm)
    fin_cases j
    · exact sub_eq_zero.mp (hc 0)
    · exact sub_eq_zero.mp (hc 1)
  · have h1 := hw.paramTangent_tmbNormal_eq_sum_base hq 1
    rw [← partialV_eq_paramTangent, hv] at h1
    have hc := hli ![tmbMu w q 1 0 - b₁₀, tmbMu w q 1 1 - b₁₁] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
      rw [sub_add_sub_comm]
      exact sub_eq_zero.mpr h1.symm)
    fin_cases j
    · exact sub_eq_zero.mp (hc 0)
    · exact sub_eq_zero.mp (hc 1)

/-! ### 1. Discrepancy 1: Proposition 3.3 — Orientation-Reversing Reparametrization -/

/-- Paraboloid wavefront `x(u, v) = (u, v, (1/2)(u^2 + v^2))` for Proposition 3.3
(`\label{inv}`). -/
def errataProp35Map (q : ℝ²) : ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![q 0, q 1, (1 / 2) * (q 0 ^ 2 + q 1 ^ 2)]

/-- Coordinate tangent moving base `Ω(u, v) = ((1, 0, u), (0, 1, v))`. -/
def errataProp35Tmb (q : ℝ²) : Fin 2 → ℝ³ :=
  ![(EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, q 0],
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, q 1]]

/-- Orientation-reversing coordinate swap `h(u, v) = (v, u)` with `det Dh = -1`. -/
def errataProp35Swap (q : ℝ²) : ℝ² :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q 1, q 0]

private lemma errataProp35_partials (q : ℝ²) :
    partialU errataProp35Map q = errataProp35Tmb q 0 ∧
      partialV errataProp35Map q = errataProp35Tmb q 1 := by
  have hmap : errataProp35Map = fun r : ℝ² ↦
      (toLp 2 ![r 0, r 1, (1 / 2) * (r 0 ^ 2 + r 1 ^ 2)] : ℝ³) := rfl
  have hw0 : errataProp35Tmb q 0 = (toLp 2 ![1, 0, q 0] : ℝ³) := rfl
  have hw1 : errataProp35Tmb q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
  have hsum : Differentiable ℝ (fun r : ℝ² ↦ r 0 ^ 2 + r 1 ^ 2) :=
    diff_sq_coord0.add diff_sq_coord1
  have hd2 : Differentiable ℝ (fun r : ℝ² ↦ (1 / 2) * (r 0 ^ 2 + r 1 ^ 2)) :=
    hsum.const_mul (1 / 2)
  refine ⟨?_, ?_⟩
  · rw [hmap, hw0, partialU_toLp3 diff_coord0 diff_coord1 hd2]
    apply toLp3_eq_toLp3
    · exact partialU_coord0 q
    · exact partialU_coord1 q
    · rw [partialU_mul (differentiableAt_const _) (hsum q),
        partialU_const,
        partialU_add diff_sq_coord0.differentiableAt diff_sq_coord1.differentiableAt,
        partialU_pow diff_coord0, partialU_pow diff_coord1, partialU_coord0, partialU_coord1]; ring
  · rw [hmap, hw1, partialV_toLp3 diff_coord0 diff_coord1 hd2]
    apply toLp3_eq_toLp3
    · exact partialV_coord0 q
    · exact partialV_coord1 q
    · rw [partialV_mul (differentiableAt_const _) (hsum q),
        partialV_const,
        partialV_add diff_sq_coord0.differentiableAt diff_sq_coord1.differentiableAt,
        partialV_pow diff_coord0, partialV_pow diff_coord1, partialV_coord0, partialV_coord1]; ring

private lemma tmbCross_errataProp35Tmb (q : ℝ²) :
    tmbCross errataProp35Tmb q = (toLp 2 ![-q 0, -q 1, 1] : ℝ³) := by
  rw [tmbCross_def]
  have hw0 : errataProp35Tmb q 0 = (toLp 2 ![1, 0, q 0] : ℝ³) := rfl
  have hw1 : errataProp35Tmb q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
  rw [hw0, hw1, cross3_toLp3]
  apply toLp3_ext <;> simp

private lemma tmbMu_errataProp35Tmb_zero :
    tmbMu errataProp35Tmb 0 = -1 := by
  have hwd : ContDiff ℝ ∞ errataProp35Tmb :=
    contDiff_frame2
      (contDiff_toLp3 contDiff_const contDiff_const contDiff_coord0)
      (contDiff_toLp3 contDiff_const contDiff_const contDiff_coord1)
  have hxd : ContDiff ℝ ∞ errataProp35Map :=
    contDiff_toLp3 contDiff_coord0 contDiff_coord1
      (contDiff_const.mul ((contDiff_coord0.pow 2).add (contDiff_coord1.pow 2)))
  have hw : IsTangentMovingBaseOn errataProp35Map errataProp35Tmb Set.univ := by
    refine ⟨isOpen_univ, hxd.contDiffOn, hwd.contDiffOn, fun q _ ↦ ?_⟩
    have hli : LinearIndependent ℝ (errataProp35Tmb q) := by
      have heq : errataProp35Tmb q = ![errataProp35Tmb q 0, errataProp35Tmb q 1] := by
        ext i; fin_cases i <;> rfl
      rw [heq]; refine linearIndependent_fin2_of_det2 (Or.inl ?_)
      simp [errataProp35Tmb]
    obtain ⟨hu, hv⟩ := errataProp35_partials q
    exact ⟨hli, hu ▸ Submodule.subset_span ⟨0, rfl⟩, hv ▸ Submodule.subset_span ⟨1, rfl⟩⟩
  let d : ℝ² → ℝ := fun q ↦ (-q 0) ^ 2 + (-q 1) ^ 2 + 1
  have hd_pos : ∀ q : ℝ², 0 < d q := fun q ↦ by dsimp [d]; positivity
  have hd_cd : ContDiff ℝ ∞ d := by
    dsimp [d]
    exact (((contDiff_coord0.neg).pow 2).add ((contDiff_coord1.neg).pow 2)).add contDiff_const
  have hn_eq : tmbNormal errataProp35Tmb = fun q ↦
      (√(d q))⁻¹ • (toLp 2 ![-q 0, -q 1, 1] : ℝ³) := by
    funext q
    rw [tmbNormal_def, tmbCross_errataProp35Tmb, norm_toLp3_eq_sqrt]
    congr 1; congr 1; congr 1; dsimp [d]; ring
  have hd0 : d 0 = 1 := by simp [d]
  have hn0_sq : Differentiable ℝ (fun q : ℝ² ↦ (-q 0) ^ 2) := diff_neg_coord0.pow 2
  have hn1_sq : Differentiable ℝ (fun q : ℝ² ↦ (-q 1) ^ 2) := diff_neg_coord1.pow 2
  have hn01_sq : Differentiable ℝ (fun q : ℝ² ↦ (-q 0) ^ 2 + (-q 1) ^ 2) :=
    hn0_sq.add hn1_sq
  have hdu0 : partialU d 0 = 0 := by
    dsimp [d]
    rw [partialU_add (hn01_sq 0) (differentiableAt_const _),
      partialU_add (hn0_sq 0) (hn1_sq 0),
      partialU_const, partialU_pow diff_neg_coord0, partialU_pow diff_neg_coord1,
      partialU_neg, partialU_neg, partialU_coord0, partialU_coord1]
    simp
  have hdv0 : partialV d 0 = 0 := by
    dsimp [d]
    rw [partialV_add (hn01_sq 0) (differentiableAt_const _),
      partialV_add (hn0_sq 0) (hn1_sq 0),
      partialV_const, partialV_pow diff_neg_coord0, partialV_pow diff_neg_coord1,
      partialV_neg, partialV_neg, partialV_coord0, partialV_coord1]
    simp
  have hsq : HasFDerivAt (fun q ↦ √(d q)) _ 0 :=
    (hd_cd.differentiable (by simp) 0).hasFDerivAt.sqrt (hd_pos 0).ne'
  have hsinv_diff : DifferentiableAt ℝ (fun q ↦ (√(d q))⁻¹) 0 :=
    ((hasDerivAt_inv (Real.sqrt_ne_zero'.mpr (hd_pos 0))).comp_hasFDerivAt 0 hsq).differentiableAt
  have hsinv_u0 : partialU (fun q ↦ (√(d q))⁻¹) 0 = 0 := by
    have hd_diff0 := hd_cd.differentiable (by simp) 0
    rw [partialU_comp_real (hasDerivAt_inv (Real.sqrt_ne_zero'.mpr (hd_pos 0)))
        hsq.differentiableAt,
      partialU_comp_real (Real.hasDerivAt_sqrt (hd_pos 0).ne') hd_diff0,
      hdu0, mul_zero, mul_zero]
  have hsinv_v0 : partialV (fun q ↦ (√(d q))⁻¹) 0 = 0 := by
    have hd_diff0 := hd_cd.differentiable (by simp) 0
    rw [partialV_comp_real (hasDerivAt_inv (Real.sqrt_ne_zero'.mpr (hd_pos 0)))
        hsq.differentiableAt,
      partialV_comp_real (Real.hasDerivAt_sqrt (hd_pos 0).ne') hd_diff0,
      hdv0, mul_zero, mul_zero]
  let c : ℝ² → ℝ³ := fun q ↦ (toLp 2 ![-q 0, -q 1, 1] : ℝ³)
  have hc_pi : Differentiable ℝ (fun q : ℝ² ↦ (![-q 0, -q 1, 1] : Fin 3 → ℝ)) :=
    differentiable_pi.mpr fun i ↦ by
      fin_cases i <;> [exact diff_neg_coord0; exact diff_neg_coord1; exact differentiable_const _]
  have hc_diff : Differentiable ℝ c :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiable.comp hc_pi
  have hcu0 : partialU c 0 = (toLp 2 ![-1, 0, 0] : ℝ³) := by
    rw [partialU_toLp3 diff_neg_coord0 diff_neg_coord1 (differentiable_const _)]
    apply toLp3_eq_toLp3 <;> simp [partialU_neg, partialU_coord0, partialU_coord1]
  have hcv0 : partialV c 0 = (toLp 2 ![0, -1, 0] : ℝ³) := by
    rw [partialV_toLp3 diff_neg_coord0 diff_neg_coord1 (differentiable_const _)]
    apply toLp3_eq_toLp3 <;> simp [partialV_neg, partialV_coord0, partialV_coord1]
  have hw0 : errataProp35Tmb 0 0 = (toLp 2 ![1, 0, 0] : ℝ³) := by
    apply toLp3_ext <;> simp [errataProp35Tmb]
  have hw1 : errataProp35Tmb 0 1 = (toLp 2 ![0, 1, 0] : ℝ³) := by
    apply toLp3_ext <;> simp [errataProp35Tmb]
  have hnu0 : partialU (tmbNormal errataProp35Tmb) 0 =
      (-1 : ℝ) • errataProp35Tmb 0 0 + (0 : ℝ) • errataProp35Tmb 0 1 := by
    rw [hn_eq, partialU_smul hsinv_diff (hc_diff 0), hsinv_u0, zero_smul, zero_add, hd0,
      Real.sqrt_one, inv_one, one_smul, hcu0, hw0, hw1]
    apply toLp3_ext <;> simp
  have hnv0 : partialV (tmbNormal errataProp35Tmb) 0 =
      (0 : ℝ) • errataProp35Tmb 0 0 + (-1 : ℝ) • errataProp35Tmb 0 1 := by
    rw [hn_eq, partialV_smul hsinv_diff (hc_diff 0), hsinv_v0, zero_smul, zero_add, hd0,
      Real.sqrt_one, inv_one, one_smul, hcv0, hw0, hw1]
    apply toLp3_ext <;> simp
  rw [tmbMu_eq_of_partial_tmbNormal_eq hw (mem_univ 0) (-1) 0 0 (-1) hnu0 hnv0]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `(errataProp35Map, errataProp35Tmb)` is a proper wavefront on `ℝ²`. -/
theorem errataProp35_isProperFrontOn :
    IsProperFrontOn errataProp35Map errataProp35Tmb Set.univ := by
  have hxd : ContDiff ℝ ∞ errataProp35Map :=
    contDiff_toLp3 contDiff_coord0 contDiff_coord1
      (contDiff_const.mul ((contDiff_coord0.pow 2).add (contDiff_coord1.pow 2)))
  have hwd : ContDiff ℝ ∞ errataProp35Tmb :=
    contDiff_frame2
      (contDiff_toLp3 contDiff_const contDiff_const contDiff_coord0)
      (contDiff_toLp3 contDiff_const contDiff_const contDiff_coord1)
  have hw : IsTangentMovingBaseOn errataProp35Map errataProp35Tmb Set.univ := by
    refine ⟨isOpen_univ, hxd.contDiffOn, hwd.contDiffOn, fun q _ ↦ ?_⟩
    have hli : LinearIndependent ℝ (errataProp35Tmb q) := by
      have heq : errataProp35Tmb q = ![errataProp35Tmb q 0, errataProp35Tmb q 1] := by
        ext i; fin_cases i <;> rfl
      rw [heq]; refine linearIndependent_fin2_of_det2 (Or.inl ?_)
      simp [errataProp35Tmb]
    obtain ⟨hu, hv⟩ := errataProp35_partials q
    exact ⟨hli, hu ▸ Submodule.subset_span ⟨0, rfl⟩, hv ▸ Submodule.subset_span ⟨1, rfl⟩⟩
  have hlam1 : ∀ q : ℝ², tmbLambda errataProp35Map errataProp35Tmb q = 1 := by
    intro q
    obtain ⟨hu, hv⟩ := errataProp35_partials q
    rw [tmbLambda_eq_of_partial_eq hw (mem_univ q) 1 0 0 1
      (by rw [hu]; module) (by rw [hv]; module)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hreg : ∀ q : ℝ², q ∉ singularSet errataProp35Map := by
    intro q
    exact ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ q)).mpr
      (by simp [tmbDensity_def, hlam1 q])).2
  refine ⟨⟨hw, fun q _ ↦ subset_closure ⟨mem_univ q, hreg q⟩⟩, ?_⟩
  rw [isFrontOn_iff_relCurvs_ne_zero hw]
  intro q hq
  exact absurd hq.2 (hreg q)

/-- The coordinate swap `h(u, v) = (v, u)` has Jacobian determinant `-1` everywhere. -/
theorem errataProp35_jacobian_det (q : ℝ²) :
    (jacobianMat errataProp35Swap q).det = -1 := by
  have hh_pi : Differentiable ℝ (fun q : ℝ² ↦ (![q 1, q 0] : Fin 2 → ℝ)) :=
    differentiable_pi.mpr fun i ↦ by fin_cases i <;> [exact diff_coord1; exact diff_coord0]
  have hh_diff : Differentiable ℝ errataProp35Swap :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.differentiable.comp hh_pi
  have hcomp (i j : Fin 2) :
      jacobianMat errataProp35Swap q i j =
        fderiv ℝ (fun r ↦ errataProp35Swap r i) q (EuclideanSpace.single j 1) := by
    have h := ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp q
      (hh_diff q).hasFDerivAt).fderiv
    have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) h
    simpa [jacobianMat_apply, PiLp.proj_apply, Function.comp_def] using hval.symm
  have h00 : jacobianMat errataProp35Swap q 0 0 = 0 := by
    rw [hcomp]; exact partialU_coord1 q
  have h01 : jacobianMat errataProp35Swap q 0 1 = 1 := by
    rw [hcomp]; exact partialV_coord1 q
  have h10 : jacobianMat errataProp35Swap q 1 0 = 1 := by
    rw [hcomp]; exact partialU_coord0 q
  have h11 : jacobianMat errataProp35Swap q 1 1 = 0 := by
    rw [hcomp]; exact partialV_coord0 q
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  norm_num

/-- **Counterexample to Proposition 3.3 (`\label{inv}`)**: under the orientation-reversing swap
`h(u, v) = (v, u)`, `H_{Ω^h}(0) = -1 ≠ 1 = H_Ω(h(0))` and
`k_{1Ω^h}(0) = -1 ≠ 1 = k_{1Ω}(h(0))`, while `H_{Ω^h}(0) = -H_Ω(h(0))`. -/
theorem errataProp35_relMeanCurv_and_principalCurv_counterexample :
    tmbRelMeanCurv errataProp35Map errataProp35Tmb 0 = 1 ∧
    tmbRelMeanCurv (errataProp35Map ∘ errataProp35Swap)
      (tmbPullback errataProp35Tmb errataProp35Swap) 0 = -1 ∧
    tmbRelMeanCurv (errataProp35Map ∘ errataProp35Swap)
      (tmbPullback errataProp35Tmb errataProp35Swap) 0 ≠
      tmbRelMeanCurv errataProp35Map errataProp35Tmb (errataProp35Swap 0) ∧
    tmbRelPrincipalCurv1 (errataProp35Map ∘ errataProp35Swap)
      (tmbPullback errataProp35Tmb errataProp35Swap) 0 ≠
      tmbRelPrincipalCurv1 errataProp35Map errataProp35Tmb (errataProp35Swap 0) ∧
    tmbRelMeanCurv (errataProp35Map ∘ errataProp35Swap)
      (tmbPullback errataProp35Tmb errataProp35Swap) 0 =
      -tmbRelMeanCurv errataProp35Map errataProp35Tmb (errataProp35Swap 0) := by
  have hw := errataProp35_isProperFrontOn.1.1
  have hh_pi_cd : ContDiff ℝ ∞ (fun q : ℝ² ↦ (![q 1, q 0] : Fin 2 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact contDiff_coord1; exact contDiff_coord0]
  have hh_cd : ContDiff ℝ ∞ errataProp35Swap :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hh_pi_cd
  have hh0 : errataProp35Swap 0 = 0 := by
    ext i; fin_cases i <;> simp [errataProp35Swap]
  have hlam0 : tmbLambda errataProp35Map errataProp35Tmb 0 = 1 := by
    obtain ⟨hu, hv⟩ := errataProp35_partials 0
    rw [tmbLambda_eq_of_partial_eq hw (mem_univ 0) 1 0 0 1
      (by rw [hu]; module) (by rw [hv]; module)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hH0 : tmbRelMeanCurv errataProp35Map errataProp35Tmb 0 = 1 := by
    rw [tmbRelMeanCurv_def, tmbWeingarten_def, tmbMu_errataProp35Tmb_zero, hlam0,
      Matrix.adjugate_one, Matrix.mul_one, Matrix.trace_neg, Matrix.trace_fin_two]
    simp; norm_num
  have hK0 : tmbRelCurv errataProp35Tmb 0 = 1 := by
    rw [tmbRelCurv_def, tmbMu_errataProp35Tmb_zero, Matrix.det_neg, Fintype.card_fin,
      Matrix.det_one]
    norm_num
  have hd0 : tmbDensity errataProp35Map errataProp35Tmb 0 = 1 := by
    rw [tmbDensity_def, hlam0, Matrix.det_one]
  have hH_pull : tmbRelMeanCurv (errataProp35Map ∘ errataProp35Swap)
      (tmbPullback errataProp35Tmb errataProp35Swap) 0 = -1 := by
    rw [tmbRelMeanCurv_tmbPullback hw isOpen_univ hh_cd.contDiffOn (mapsTo_univ _ _)
      (fun q _ ↦ by rw [errataProp35_jacobian_det]; norm_num) (mem_univ 0),
      errataProp35_jacobian_det, hh0, hH0]
    norm_num
  have hK_pull : tmbRelCurv (tmbPullback errataProp35Tmb errataProp35Swap) 0 = 1 := by
    rw [tmbRelCurv_tmbPullback hw isOpen_univ hh_cd.contDiffOn (mapsTo_univ _ _)
      (fun q _ ↦ by rw [errataProp35_jacobian_det]; norm_num) (mem_univ 0), hh0, hK0]
  have hd_pull : tmbDensity (errataProp35Map ∘ errataProp35Swap)
      (tmbPullback errataProp35Tmb errataProp35Swap) 0 = 1 := by
    rw [tmbDensity_tmbPullback hw isOpen_univ hh_cd.contDiffOn (mapsTo_univ _ _)
      (fun q _ ↦ by rw [errataProp35_jacobian_det]; norm_num) (mem_univ 0), hh0, hd0]
  have hk1_0 : tmbRelPrincipalCurv1 errataProp35Map errataProp35Tmb 0 = 1 := by
    rw [tmbRelPrincipalCurv1_def, hH0, hd0, hK0]; norm_num
  have hk1_pull : tmbRelPrincipalCurv1 (errataProp35Map ∘ errataProp35Swap)
      (tmbPullback errataProp35Tmb errataProp35Swap) 0 = -1 := by
    rw [tmbRelPrincipalCurv1_def, hH_pull, hd_pull, hK_pull]; norm_num
  refine ⟨hH0, hH_pull, ?_, ?_, ?_⟩
  · rw [hh0, hH0, hH_pull]; norm_num
  · rw [hh0, hk1_0, hk1_pull]; norm_num
  · rw [hh0, hH0, hH_pull]

/-! ### 2. Discrepancy 2: Corollary 5.2(1) — Principal Curvature Extendibility Off Rank-0 Locus -/

/-- Parallelly smoothable rank-0 proper wavefront
`x(u, v) = (u^3, v^3, (3/4)(u^4 + v^4))` (`Example 5.1` with `k = 3`, `+`). -/
def errataCor55Map (q : ℝ²) : ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![q 0 ^ 3, q 1 ^ 3, (3 / 4) * (q 0 ^ 4 + q 1 ^ 4)]

/-- Tangent moving base `Ω(u, v) = ((1, 0, u), (0, 1, v))` of `errataCor55Map`. -/
def errataCor55Tmb : ℝ² → Fin 2 → ℝ³ :=
  errataProp35Tmb

private lemma errataCor55_partials (q : ℝ²) :
    partialU errataCor55Map q = (3 * q 0 ^ 2) • errataCor55Tmb q 0 ∧
      partialV errataCor55Map q = (3 * q 1 ^ 2) • errataCor55Tmb q 1 := by
  have hmap : errataCor55Map = fun r : ℝ² ↦
      (toLp 2 ![r 0 ^ 3, r 1 ^ 3, (3 / 4) * (r 0 ^ 4 + r 1 ^ 4)] : ℝ³) := rfl
  have hw0 : errataCor55Tmb q 0 = (toLp 2 ![1, 0, q 0] : ℝ³) := rfl
  have hw1 : errataCor55Tmb q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
  have hsum4 : Differentiable ℝ (fun r : ℝ² ↦ r 0 ^ 4 + r 1 ^ 4) :=
    diff_fourth_coord0.add diff_fourth_coord1
  have hd2 : Differentiable ℝ (fun r : ℝ² ↦ (3 / 4) * (r 0 ^ 4 + r 1 ^ 4)) :=
    hsum4.const_mul (3 / 4)
  refine ⟨?_, ?_⟩
  · rw [hmap, hw0, partialU_toLp3 diff_cube_coord0 diff_cube_coord1 hd2]
    apply toLp3_ext
    · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [partialU_pow diff_coord0, partialU_coord0]; ring
    · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [partialU_pow diff_coord1, partialU_coord1]; ring
    · simp only [Fin.isValue, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul]
      rw [partialU_mul (differentiableAt_const _) (hsum4 q),
        partialU_const,
        partialU_add (diff_fourth_coord0 q) (diff_fourth_coord1 q),
        partialU_pow diff_coord0, partialU_pow diff_coord1, partialU_coord0, partialU_coord1]; ring
  · rw [hmap, hw1, partialV_toLp3 diff_cube_coord0 diff_cube_coord1 hd2]
    apply toLp3_ext
    · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [partialV_pow diff_coord0, partialV_coord0]; ring
    · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [partialV_pow diff_coord1, partialV_coord1]; ring
    · simp only [Fin.isValue, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul]
      rw [partialV_mul (differentiableAt_const _) (hsum4 q),
        partialV_const,
        partialV_add (diff_fourth_coord0 q) (diff_fourth_coord1 q),
        partialV_pow diff_coord0, partialV_pow diff_coord1, partialV_coord0, partialV_coord1]; ring

private lemma errataCor55_isTmb :
    IsTangentMovingBaseOn errataCor55Map errataCor55Tmb Set.univ := by
  have hxd : ContDiff ℝ ∞ errataCor55Map :=
    contDiff_toLp3 (contDiff_coord0.pow 3) (contDiff_coord1.pow 3)
      (contDiff_const.mul ((contDiff_coord0.pow 4).add (contDiff_coord1.pow 4)))
  have hwd : ContDiff ℝ ∞ errataCor55Tmb :=
    contDiff_frame2
      (contDiff_toLp3 contDiff_const contDiff_const contDiff_coord0)
      (contDiff_toLp3 contDiff_const contDiff_const contDiff_coord1)
  refine ⟨isOpen_univ, hxd.contDiffOn, hwd.contDiffOn, fun q _ ↦ ?_⟩
  have hli : LinearIndependent ℝ (errataCor55Tmb q) := by
    have heq : errataCor55Tmb q = ![errataCor55Tmb q 0, errataCor55Tmb q 1] := by
      ext i; fin_cases i <;> rfl
    rw [heq]; refine linearIndependent_fin2_of_det2 (Or.inl ?_)
    simp [errataCor55Tmb, errataProp35Tmb]
  obtain ⟨hu, hv⟩ := errataCor55_partials q
  exact ⟨hli,
    hu ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩),
    hv ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)⟩

private lemma errataCor55_tmbLambda (q : ℝ²) :
    tmbLambda errataCor55Map errataCor55Tmb q =
      !![3 * q 0 ^ 2, 0; 0, 3 * q 1 ^ 2] := by
  obtain ⟨hu, hv⟩ := errataCor55_partials q
  exact tmbLambda_eq_of_partial_eq errataCor55_isTmb (mem_univ q)
    (3 * q 0 ^ 2) 0 0 (3 * q 1 ^ 2)
    (by rw [hu]; module) (by rw [hv]; module)

private lemma errataCor55_tmbMu (q : ℝ²) :
    tmbMu errataCor55Tmb q =
      -((1 + q 0 ^ 2 + q 1 ^ 2) * √(1 + q 0 ^ 2 + q 1 ^ 2))⁻¹ •
        !![1 + q 1 ^ 2, -q 0 * q 1; -q 0 * q 1, 1 + q 0 ^ 2] := by
  let d : ℝ² → ℝ := fun r ↦ 1 + r 0 ^ 2 + r 1 ^ 2
  have hw0 : errataCor55Tmb q 0 = (toLp 2 ![1, 0, q 0] : ℝ³) := rfl
  have hw1 : errataCor55Tmb q 1 = (toLp 2 ![0, 1, q 1] : ℝ³) := rfl
  have hd_pos : ∀ r : ℝ², 0 < d r := fun r ↦ by dsimp [d]; positivity
  have hd_diff : Differentiable ℝ d :=
    (diff_sq_coord0.const_add 1).add diff_sq_coord1
  have hn_eq : tmbNormal errataCor55Tmb = fun r ↦
      (√(d r))⁻¹ • (toLp 2 ![-r 0, -r 1, 1] : ℝ³) := by
    funext r
    rw [tmbNormal_def, errataCor55Tmb, tmbCross_errataProp35Tmb, norm_toLp3_eq_sqrt]
    congr 1; congr 1; congr 1; dsimp [d]; ring
  have hdu : partialU d q = 2 * q 0 := by
    dsimp [d]
    rw [partialU_add (diff_sq_coord0.const_add 1).differentiableAt
          diff_sq_coord1.differentiableAt,
      partialU_add (differentiableAt_const _) diff_sq_coord0.differentiableAt,
      partialU_const, partialU_pow diff_coord0, partialU_pow diff_coord1,
      partialU_coord0, partialU_coord1]; ring
  have hdv : partialV d q = 2 * q 1 := by
    dsimp [d]
    rw [partialV_add (diff_sq_coord0.const_add 1).differentiableAt
          diff_sq_coord1.differentiableAt,
      partialV_add (differentiableAt_const _) diff_sq_coord0.differentiableAt,
      partialV_const, partialV_pow diff_coord0, partialV_pow diff_coord1,
      partialV_coord0, partialV_coord1]; ring
  have hsq_ne : √(d q) ≠ 0 := Real.sqrt_ne_zero'.mpr (hd_pos q)
  have hsq2 : √(d q) ^ 2 = d q := Real.sq_sqrt (hd_pos q).le
  have hsq_diff : DifferentiableAt ℝ (fun r ↦ √(d r)) q := (hd_diff q).sqrt (hd_pos q).ne'
  have hsq_u : partialU (fun r ↦ √(d r)) q = q 0 * (√(d q))⁻¹ := by
    rw [partialU_comp_real (Real.hasDerivAt_sqrt (hd_pos q).ne') (hd_diff q), hdu]; ring
  have hsq_v : partialV (fun r ↦ √(d r)) q = q 1 * (√(d q))⁻¹ := by
    rw [partialV_comp_real (Real.hasDerivAt_sqrt (hd_pos q).ne') (hd_diff q), hdv]; ring
  have hsinv_diff : DifferentiableAt ℝ (fun r ↦ (√(d r))⁻¹) q := hsq_diff.inv hsq_ne
  have hsinv_u : partialU (fun r ↦ (√(d r))⁻¹) q = -q 0 * (d q * √(d q))⁻¹ := by
    rw [partialU_comp_real (hasDerivAt_inv hsq_ne) hsq_diff, hsq_u]
    field_simp [hsq_ne, (hd_pos q).ne']; rw [hsq2]; ring
  have hsinv_v : partialV (fun r ↦ (√(d r))⁻¹) q = -q 1 * (d q * √(d q))⁻¹ := by
    rw [partialV_comp_real (hasDerivAt_inv hsq_ne) hsq_diff, hsq_v]
    field_simp [hsq_ne, (hd_pos q).ne']; rw [hsq2]; ring
  let c : ℝ² → ℝ³ := fun r ↦ (toLp 2 ![-r 0, -r 1, 1] : ℝ³)
  have hc_pi : Differentiable ℝ (fun r : ℝ² ↦ (![-r 0, -r 1, 1] : Fin 3 → ℝ)) :=
    differentiable_pi.mpr fun i ↦ by
      fin_cases i <;> [exact diff_neg_coord0; exact diff_neg_coord1; exact differentiable_const _]
  have hc_diff : Differentiable ℝ c :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiable.comp hc_pi
  have hcu : partialU c q = (toLp 2 ![-1, 0, 0] : ℝ³) := by
    rw [partialU_toLp3 diff_neg_coord0 diff_neg_coord1 (differentiable_const _)]
    apply toLp3_eq_toLp3 <;> simp [partialU_neg, partialU_coord0, partialU_coord1]
  have hcv : partialV c q = (toLp 2 ![0, -1, 0] : ℝ³) := by
    rw [partialV_toLp3 diff_neg_coord0 diff_neg_coord1 (differentiable_const _)]
    apply toLp3_eq_toLp3 <;> simp [partialV_neg, partialV_coord0, partialV_coord1]
  have hnu : partialU (tmbNormal errataCor55Tmb) q =
      (-(d q * √(d q))⁻¹ * (1 + q 1 ^ 2)) • errataCor55Tmb q 0 +
      (-(d q * √(d q))⁻¹ * (-q 0 * q 1)) • errataCor55Tmb q 1 := by
    rw [hn_eq, hw0, hw1, partialU_smul hsinv_diff (hc_diff q), hsinv_u, hcu]
    apply toLp3_ext <;> simp [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · field_simp [hsq_ne, (hd_pos q).ne']; dsimp [d]; ring
    · field_simp [hsq_ne, (hd_pos q).ne']
    · field_simp [hsq_ne, (hd_pos q).ne']; ring
  have hnv : partialV (tmbNormal errataCor55Tmb) q =
      (-(d q * √(d q))⁻¹ * (-q 0 * q 1)) • errataCor55Tmb q 0 +
      (-(d q * √(d q))⁻¹ * (1 + q 0 ^ 2)) • errataCor55Tmb q 1 := by
    rw [hn_eq, hw0, hw1, partialV_smul hsinv_diff (hc_diff q), hsinv_v, hcv]
    apply toLp3_ext <;> simp [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · field_simp [hsq_ne, (hd_pos q).ne']
    · field_simp [hsq_ne, (hd_pos q).ne']; dsimp [d]; ring
    · field_simp [hsq_ne, (hd_pos q).ne']; ring
  rw [tmbMu_eq_of_partial_tmbNormal_eq errataCor55_isTmb (mem_univ q) _ _ _ _ hnu hnv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [d]

private lemma errataCor55_curvatures (q : ℝ²) :
    tmbDensity errataCor55Map errataCor55Tmb q = 9 * q 0 ^ 2 * q 1 ^ 2 ∧
    tmbRelCurv errataCor55Tmb q = ((1 + q 0 ^ 2 + q 1 ^ 2) ^ 2)⁻¹ ∧
    tmbRelMeanCurv errataCor55Map errataCor55Tmb q =
      (3 / 2) * (q 1 ^ 2 * (1 + q 1 ^ 2) + q 0 ^ 2 * (1 + q 0 ^ 2)) *
        ((1 + q 0 ^ 2 + q 1 ^ 2) * √(1 + q 0 ^ 2 + q 1 ^ 2))⁻¹ := by
  let d : ℝ := 1 + q 0 ^ 2 + q 1 ^ 2
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hsq_ne : √d ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
  have hsq2 : √d ^ 2 = d := Real.sq_sqrt hd_pos.le
  refine ⟨?_, ?_, ?_⟩
  · rw [tmbDensity_def, errataCor55_tmbLambda, Matrix.det_fin_two]
    simp; ring
  · rw [tmbRelCurv_def, errataCor55_tmbMu, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
    change (-(d * √d)⁻¹) ^ 2 * ((1 + q 1 ^ 2) * (1 + q 0 ^ 2) - (-q 0 * q 1) * (-q 0 * q 1)) =
      (d ^ 2)⁻¹
    have hnum : (1 + q 1 ^ 2) * (1 + q 0 ^ 2) - (-q 0 * q 1) * (-q 0 * q 1) = d := by
      dsimp [d]; ring
    rw [hnum]
    field_simp [hd_pos.ne', hsq_ne]
    nlinarith [hsq2]
  · rw [tmbRelMeanCurv_def, tmbWeingarten_def, errataCor55_tmbMu, errataCor55_tmbLambda,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_fin_two, Matrix.mul_apply,
      Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    ring

/-- `(errataCor55Map, errataCor55Tmb)` is a proper wavefront on `ℝ²` with a rank-0 singularity
at `0`, is parallelly smoothable at `0`, and satisfies `H_Ω ≥ 0` everywhere on `ℝ²`. -/
theorem errataCor55_wavefront_and_relMeanCurv_nonneg :
    IsProperFrontOn errataCor55Map errataCor55Tmb Set.univ ∧
    IsRankZeroSingularPoint errataCor55Map 0 ∧
    IsParallellySmoothableAt errataCor55Map errataCor55Tmb Set.univ 0 ∧
    ∀ q : ℝ², 0 ≤ tmbRelMeanCurv errataCor55Map errataCor55Tmb q := by
  have hw := errataCor55_isTmb
  have hK_pos : ∀ q : ℝ², 0 < tmbRelCurv errataCor55Tmb q := fun q ↦ by
    rw [(errataCor55_curvatures q).2.1]; positivity
  have hH_nonneg : ∀ q : ℝ², 0 ≤ tmbRelMeanCurv errataCor55Map errataCor55Tmb q := fun q ↦ by
    rw [(errataCor55_curvatures q).2.2]; positivity
  have hdense : (Set.univ : Set ℝ²) ⊆ closure (Set.univ \ singularSet errataCor55Map) := by
    intro q _
    rw [Metric.mem_closure_iff]
    intro ε hε
    let u₁ : ℝ := if q 0 = 0 then ε / 4 else q 0
    let v₁ : ℝ := if q 1 = 0 then ε / 4 else q 1
    let r : ℝ² := (toLp 2 ![u₁, v₁] : ℝ²)
    have hu₁_ne : u₁ ≠ 0 := by dsimp [u₁]; split_ifs with h <;> simp [h, hε.ne']
    have hv₁_ne : v₁ ≠ 0 := by dsimp [v₁]; split_ifs with h <;> simp [h, hε.ne']
    have hr_reg : r ∈ Set.univ \ singularSet errataCor55Map := by
      rw [mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ r),
        (errataCor55_curvatures r).1]
      have hr0 : r 0 = u₁ := rfl
      have hr1 : r 1 = v₁ := rfl
      rw [hr0, hr1]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu₁_ne)) (pow_ne_zero 2 hv₁_ne)
    refine ⟨r, hr_reg, ?_⟩
    have hdiff : q - r = (q 0 - u₁) • EuclideanSpace.single 0 1 +
        (q 1 - v₁) • EuclideanSpace.single 1 1 := by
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
  have hfront : IsFrontOn errataCor55Map (tmbNormal errataCor55Tmb) Set.univ := by
    rw [isFrontOn_iff_relCurvs_ne_zero hw]
    intro q _
    exact Or.inl (hK_pos q).ne'
  have hrk0 : IsRankZeroSingularPoint errataCor55Map 0 := by
    rw [isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw (mem_univ 0), errataCor55_tmbLambda]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsmooth : IsParallellySmoothableAt errataCor55Map errataCor55Tmb Set.univ 0 := by
    refine ⟨1, zero_lt_one, Set.univ, isOpen_univ, mem_univ 0, subset_rfl, Or.inr ?_⟩
    intro q _ l hl
    rw [show (fun r ↦ errataCor55Map r + l • tmbNormal errataCor55Tmb r) =
      parallelSurface errataCor55Map errataCor55Tmb l from rfl,
      injective_fderiv_parallelSurface_iff hw l (mem_univ q)]
    have hlam_nn : 0 ≤ tmbDensity errataCor55Map errataCor55Tmb q := by
      rw [(errataCor55_curvatures q).1]; positivity
    have hH_nn : 0 ≤ tmbRelMeanCurv errataCor55Map errataCor55Tmb q := hH_nonneg q
    have hK_p : 0 < tmbRelCurv errataCor55Tmb q := hK_pos q
    have hl_neg : l < 0 := hl.2
    have hterm2 : 0 ≤ -2 * l * tmbRelMeanCurv errataCor55Map errataCor55Tmb q :=
      mul_nonneg (by linarith) hH_nn
    have hterm3 : 0 < l ^ 2 * tmbRelCurv errataCor55Tmb q :=
      mul_pos (sq_pos_of_ne_zero hl_neg.ne) hK_p
    linarith
  exact ⟨⟨⟨hw, hdense⟩, hfront⟩, hrk0, hsmooth, hH_nonneg⟩

private lemma errataCor55_isRankZero_iff (q : ℝ²) :
    IsRankZeroSingularPoint errataCor55Map q ↔ q = 0 := by
  rw [isRankZeroSingularPoint_iff_tmbLambda_eq_zero errataCor55_isTmb (mem_univ q),
    errataCor55_tmbLambda]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have h00 : 3 * q 0 ^ 2 = 0 := by simpa using congrFun (congrFun h 0) 0
  have h11 : 3 * q 1 ^ 2 = 0 := by simpa using congrFun (congrFun h 1) 1
  have hq0 : q 0 = 0 := eq_zero_of_pow_eq_zero (by linarith : q 0 ^ 2 = 0)
  have hq1 : q 1 = 0 := eq_zero_of_pow_eq_zero (by linarith : q 1 ^ 2 = 0)
  ext i; fin_cases i <;> assumption

/-- **Counterexample to Corollary 5.2(1)**: on the parallelly smoothable rank-0 wavefront
`errataCor55Map` (`H_Ω ≥ 0` everywhere), for EVERY open neighborhood `V` of `0`, `k₂` fails to
admit a `C^∞` extension to `V \ {q | IsRankZeroSingularPoint x q}` because `V` contains rank-1
singular points `(r/2, 0)` along which `|k₂(r/2, t)| → ∞` as `t → 0`. -/
theorem errataCor55_not_hasSmoothExtensionOn_principalCurv2 (V : Set ℝ²)
    (hV : IsOpen V) (h0V : (0 : ℝ²) ∈ V) :
    ¬HasSmoothExtensionOn (tmbPrincipalCurv2 errataCor55Map errataCor55Tmb)
      (singularSet errataCor55Map) (V \ {q | IsRankZeroSingularPoint errataCor55Map q}) := by
  intro ⟨g, hg_cd, hg_eq⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV 0 h0V
  let p₁ : ℝ² := (toLp 2 ![r / 2, 0] : ℝ²)
  have hp₁0 : p₁ 0 = r / 2 := rfl
  have hp₁1 : p₁ 1 = 0 := rfl
  have hp₁_ne : p₁ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun z : ℝ² ↦ z 0) h0
    simp [hp₁0] at this; linarith
  have hp₁V : p₁ ∈ V := by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : p₁ - 0 = (r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [p₁]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    simp; linarith
  have hp₁_not_rk0 : ¬IsRankZeroSingularPoint errataCor55Map p₁ := by
    rw [errataCor55_isRankZero_iff]; exact hp₁_ne
  let V₀ := V \ {q | IsRankZeroSingularPoint errataCor55Map q}
  have hV₀_open : IsOpen V₀ := by
    have heq : {q | IsRankZeroSingularPoint errataCor55Map q} = ({0} : Set ℝ²) := by
      ext q; exact errataCor55_isRankZero_iff q
    rw [show V₀ = V \ {0} by dsimp [V₀]; rw [heq]]
    exact hV.sdiff isClosed_singleton
  have hp₁V₀ : p₁ ∈ V₀ := ⟨hp₁V, hp₁_not_rk0⟩
  let γ : ℝ → ℝ² := fun t ↦ (toLp 2 ![r / 2, t] : ℝ²)
  have hγ_pi : Continuous (fun t : ℝ ↦ (![r / 2, t] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
  have hγ_cont : Continuous γ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp hγ_pi
  have hγ0 : γ 0 = p₁ := by ext i; fin_cases i <;> simp [γ, p₁]
  have hg_cont : ContinuousAt (fun q ↦ |g q|) p₁ :=
    (hg_cd.continuousOn.continuousAt (hV₀_open.mem_nhds hp₁V₀)).norm
  have hfin : Tendsto (fun t ↦ |g (γ t)|) (𝓝[≠] 0) (𝓝 |g p₁|) := by
    have hg_at0 : ContinuousAt (fun q ↦ |g q|) (γ 0) := by rw [hγ0]; exact hg_cont
    have hcomp : ContinuousAt ((fun q ↦ |g q|) ∘ γ) 0 := hg_at0.comp hγ_cont.continuousAt
    exact hcomp.tendsto.mono_left nhdsWithin_le_nhds
  have hHp₁_pos : 0 < tmbRelMeanCurv errataCor55Map errataCor55Tmb p₁ := by
    rw [(errataCor55_curvatures p₁).2.2, hp₁0, hp₁1]; positivity
  let c₀ : ℝ := tmbRelMeanCurv errataCor55Map errataCor55Tmb p₁ / (9 * (r / 2) ^ 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hH_cont : ContinuousAt (tmbRelMeanCurv errataCor55Map errataCor55Tmb) p₁ :=
    (errataCor55_isTmb.contDiffOn_tmbRelMeanCurv.contDiffAt
      (isOpen_univ.mem_nhds (mem_univ p₁))).continuousAt
  have hH_nhds : ∀ᶠ t in 𝓝 (0 : ℝ),
      tmbRelMeanCurv errataCor55Map errataCor55Tmb p₁ / 2 ≤
        tmbRelMeanCurv errataCor55Map errataCor55Tmb (γ t) := by
    have hcomp : ContinuousAt (fun t ↦ tmbRelMeanCurv errataCor55Map errataCor55Tmb (γ t)) 0 :=
      ContinuousAt.comp (g := tmbRelMeanCurv errataCor55Map errataCor55Tmb) (f := γ)
        (hγ0 ▸ hH_cont) hγ_cont.continuousAt
    have hlt : tmbRelMeanCurv errataCor55Map errataCor55Tmb p₁ / 2 <
        tmbRelMeanCurv errataCor55Map errataCor55Tmb (γ 0) := by
      rw [hγ0]; exact half_lt_self hHp₁_pos
    exact hcomp.eventually (le_mem_nhds hlt)
  have hV₀_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ V₀ :=
    hγ_cont.continuousAt.eventually (hγ0 ▸ hV₀_open.mem_nhds hp₁V₀)
  have hinv_t2 : Tendsto (fun t : ℝ ↦ (c₀ / 2) * (t ^ 2)⁻¹) (𝓝[≠] 0) atTop := by
    have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun t : ℝ ↦ t ^ 2) 0 := (continuous_pow 2).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sq_pos_of_ne_zero ht
    exact Filter.Tendsto.const_mul_atTop (by linarith) (tendsto_inv_nhdsGT_zero.comp ht2)
  have hdiv_t : Tendsto (fun t ↦ |g (γ t)|) (𝓝[≠] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[≠] 0) ?_ hinv_t2
    filter_upwards [nhdsWithin_le_nhds hV₀_nhds, nhdsWithin_le_nhds hH_nhds,
      self_mem_nhdsWithin] with t htV₀ htH ht0
    have hγ0_eq : γ t 0 = r / 2 := rfl
    have hγ1_eq : γ t 1 = t := rfl
    have hlam_pos : 0 < tmbDensity errataCor55Map errataCor55Tmb (γ t) := by
      rw [(errataCor55_curvatures (γ t)).1, hγ0_eq, hγ1_eq]
      have ht_sq : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
      positivity
    have hreg : γ t ∉ singularSet errataCor55Map :=
      ((mem_diff_singularSet_iff_tmbDensity_ne_zero errataCor55_isTmb
        (mem_univ (γ t))).mpr hlam_pos.ne').2
    rw [hg_eq (γ t) ⟨htV₀, hreg⟩]
    have hk2_rel := (errataCor55_isTmb.tmbRelPrincipalCurv_eq_mul
      (mem_univ (γ t)) hlam_pos.ne').2
    have hk2Ω_ge : tmbRelMeanCurv errataCor55Map errataCor55Tmb (γ t) ≤
        tmbRelPrincipalCurv2 errataCor55Map errataCor55Tmb (γ t) := by
      rw [tmbRelPrincipalCurv2_def]
      linarith [Real.sqrt_nonneg (tmbRelMeanCurv errataCor55Map errataCor55Tmb (γ t) ^ 2 -
        tmbDensity errataCor55Map errataCor55Tmb (γ t) * tmbRelCurv errataCor55Tmb (γ t))]
    have hk2_pos : 0 < tmbPrincipalCurv2 errataCor55Map errataCor55Tmb (γ t) := by
      have hH_gt : 0 < tmbRelMeanCurv errataCor55Map errataCor55Tmb (γ t) :=
        lt_of_lt_of_le (by linarith) htH
      have hprod : 0 < tmbDensity errataCor55Map errataCor55Tmb (γ t) *
          tmbPrincipalCurv2 errataCor55Map errataCor55Tmb (γ t) := by linarith
      exact pos_of_mul_pos_right hprod hlam_pos.le
    rw [abs_of_pos hk2_pos]
    have hmul_le : (c₀ / 2 * (t ^ 2)⁻¹) * tmbDensity errataCor55Map errataCor55Tmb (γ t) ≤
        tmbPrincipalCurv2 errataCor55Map errataCor55Tmb (γ t) *
          tmbDensity errataCor55Map errataCor55Tmb (γ t) := by
      rw [(errataCor55_curvatures (γ t)).1, hγ0_eq, hγ1_eq]
      have ht_ne : (t : ℝ) ≠ 0 := ht0
      have hr_ne : r / 2 ≠ 0 := by linarith
      have hlhs : c₀ / 2 * (t ^ 2)⁻¹ * (9 * (r / 2) ^ 2 * t ^ 2) =
          tmbRelMeanCurv errataCor55Map errataCor55Tmb p₁ / 2 := by
        dsimp [c₀]; field_simp [ht_ne, hr_ne]
      have hrhs : tmbPrincipalCurv2 errataCor55Map errataCor55Tmb (γ t) *
          (9 * (r / 2) ^ 2 * t ^ 2) =
          tmbRelPrincipalCurv2 errataCor55Map errataCor55Tmb (γ t) := by
        calc
          tmbPrincipalCurv2 errataCor55Map errataCor55Tmb (γ t) * (9 * (r / 2) ^ 2 * t ^ 2)
            = (9 * γ t 0 ^ 2 * γ t 1 ^ 2) *
                tmbPrincipalCurv2 errataCor55Map errataCor55Tmb (γ t) := by
              rw [hγ0_eq, hγ1_eq]; ring
          _ = tmbDensity errataCor55Map errataCor55Tmb (γ t) *
                tmbPrincipalCurv2 errataCor55Map errataCor55Tmb (γ t) := by
              rw [(errataCor55_curvatures (γ t)).1]
          _ = tmbRelPrincipalCurv2 errataCor55Map errataCor55Tmb (γ t) := hk2_rel.symm
      rw [hlhs, hrhs]
      exact htH.trans hk2Ω_ge
    exact le_of_mul_le_mul_right hmul_le hlam_pos
  exact not_tendsto_atTop_of_tendsto_nhds hfin hdiv_t

/-- On `errataCor55Map` (`H_Ω ≥ 0`), `k₁` (not `k₂`) admits a global `C^∞` extension off the
rank-0 singular locus `ℝ² \ {0}`. -/
theorem errataCor55_hasSmoothExtensionOn_principalCurv1 :
    HasSmoothExtensionOn (tmbPrincipalCurv1 errataCor55Map errataCor55Tmb)
      (singularSet errataCor55Map) {q | ¬IsRankZeroSingularPoint errataCor55Map q} := by
  let V₀ := {q : ℝ² | ¬IsRankZeroSingularPoint errataCor55Map q}
  have hV₀_open : IsOpen V₀ := by
    have heq : V₀ = ({0} : Set ℝ²)ᶜ := by
      ext q; simp [V₀, errataCor55_isRankZero_iff]
    rw [heq]; exact isOpen_compl_singleton
  have hdisc_pos : ∀ q ∈ V₀,
      0 < tmbRelMeanCurv errataCor55Map errataCor55Tmb q ^ 2 -
        tmbDensity errataCor55Map errataCor55Tmb q * tmbRelCurv errataCor55Tmb q := by
    intro q hqV₀
    have hq_ne : q ≠ 0 := by rwa [Set.mem_ofPred_eq, errataCor55_isRankZero_iff] at hqV₀
    have hq_sq_pos : 0 < q 0 ^ 4 + q 1 ^ 4 := by
      by_contra hle; push Not at hle
      have h0 : q 0 = 0 := eq_zero_of_pow_eq_zero
        (by nlinarith [sq_nonneg (q 0 ^ 2), sq_nonneg (q 1 ^ 2)] : q 0 ^ 4 = 0)
      have h1 : q 1 = 0 := eq_zero_of_pow_eq_zero
        (by nlinarith [sq_nonneg (q 0 ^ 2), sq_nonneg (q 1 ^ 2)] : q 1 ^ 4 = 0)
      exact hq_ne (by ext i; fin_cases i <;> assumption)
    obtain ⟨hlam, hK, hH⟩ := errataCor55_curvatures q
    rw [hlam, hK, hH]
    let d : ℝ := 1 + q 0 ^ 2 + q 1 ^ 2
    have hd_pos : 0 < d := by dsimp [d]; positivity
    have hsq2 : √d ^ 2 = d := Real.sq_sqrt hd_pos.le
    have hsq_ne : √d ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
    have hid : ((3 / 2) * (q 1 ^ 2 * (1 + q 1 ^ 2) + q 0 ^ 2 * (1 + q 0 ^ 2)) *
        (d * √d)⁻¹) ^ 2 - 9 * q 0 ^ 2 * q 1 ^ 2 * (d ^ 2)⁻¹ =
        (9 / 4) * ((q 0 ^ 2 - q 1 ^ 2) ^ 2 + 2 * (q 0 ^ 2 + q 1 ^ 2) * (q 0 ^ 2 - q 1 ^ 2) ^ 2 +
          (q 0 ^ 4 + q 1 ^ 4) ^ 2) * (d ^ 3)⁻¹ := by
      have hpow : (d * √d) ^ 2 = d ^ 3 := by
        calc
          (d * √d) ^ 2 = d ^ 2 * √d ^ 2 := by ring
          _ = d ^ 2 * d := by rw [hsq2]
          _ = d ^ 3 := by ring
      rw [mul_pow, inv_pow, hpow]
      field_simp [hd_pos.ne']
      dsimp [d]
      ring
    rw [hid]
    have hnum_pos : 0 < (q 0 ^ 2 - q 1 ^ 2) ^ 2 +
        2 * (q 0 ^ 2 + q 1 ^ 2) * (q 0 ^ 2 - q 1 ^ 2) ^ 2 + (q 0 ^ 4 + q 1 ^ 4) ^ 2 := by
      have h1 : 0 ≤ (q 0 ^ 2 - q 1 ^ 2) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 2 * (q 0 ^ 2 + q 1 ^ 2) * (q 0 ^ 2 - q 1 ^ 2) ^ 2 := by positivity
      have h3 : 0 < (q 0 ^ 4 + q 1 ^ 4) ^ 2 := sq_pos_of_pos hq_sq_pos
      linarith
    positivity
  have hk2_pos : ∀ q ∈ V₀, 0 < tmbRelPrincipalCurv2 errataCor55Map errataCor55Tmb q := by
    intro q hqV₀
    rw [tmbRelPrincipalCurv2_def]
    have hH_nn := errataCor55_wavefront_and_relMeanCurv_nonneg.2.2.2 q
    have hsq_pos : 0 < √(tmbRelMeanCurv errataCor55Map errataCor55Tmb q ^ 2 -
        tmbDensity errataCor55Map errataCor55Tmb q * tmbRelCurv errataCor55Tmb q) :=
      Real.sqrt_pos.mpr (hdisc_pos q hqV₀)
    linarith
  have hk2_cd : ContDiffOn ℝ ∞ (tmbRelPrincipalCurv2 errataCor55Map errataCor55Tmb) V₀ := by
    have hw := errataCor55_isTmb
    have hdisc_cd : ContDiffOn ℝ ∞ (fun q ↦ tmbRelMeanCurv errataCor55Map errataCor55Tmb q ^ 2 -
        tmbDensity errataCor55Map errataCor55Tmb q * tmbRelCurv errataCor55Tmb q) V₀ :=
      ((hw.contDiffOn_tmbRelMeanCurv.mono (subset_univ V₀)).pow 2).sub
        ((hw.contDiffOn_tmbDensity.mono (subset_univ V₀)).mul
          (hw.contDiffOn_tmbRelCurv.mono (subset_univ V₀)))
    exact (hw.contDiffOn_tmbRelMeanCurv.mono (subset_univ V₀)).add
      (fun q hq ↦ ((hdisc_cd.contDiffAt (hV₀_open.mem_nhds hq)).sqrt
        (hdisc_pos q hq).ne').contDiffWithinAt)
  refine ⟨fun q ↦
      tmbRelCurv errataCor55Tmb q / tmbRelPrincipalCurv2 errataCor55Map errataCor55Tmb q,
    (errataCor55_isTmb.contDiffOn_tmbRelCurv.mono (subset_univ V₀)).div hk2_cd
      (fun q hq ↦ (hk2_pos q hq).ne'),
    fun q ⟨hqV₀, hqreg⟩ ↦ ?_⟩
  have hlam_ne : tmbDensity errataCor55Map errataCor55Tmb q ≠ 0 :=
    ((mem_diff_singularSet_iff_tmbDensity_ne_zero errataCor55_isTmb (mem_univ q)).mp
      ⟨mem_univ q, hqreg⟩)
  have hprod : tmbRelPrincipalCurv1 errataCor55Map errataCor55Tmb q *
      tmbRelPrincipalCurv2 errataCor55Map errataCor55Tmb q =
      tmbDensity errataCor55Map errataCor55Tmb q * tmbRelCurv errataCor55Tmb q := by
    rw [tmbRelPrincipalCurv1_def, tmbRelPrincipalCurv2_def]
    have hsq : √(tmbRelMeanCurv errataCor55Map errataCor55Tmb q ^ 2 -
        tmbDensity errataCor55Map errataCor55Tmb q * tmbRelCurv errataCor55Tmb q) ^ 2 =
        tmbRelMeanCurv errataCor55Map errataCor55Tmb q ^ 2 -
          tmbDensity errataCor55Map errataCor55Tmb q * tmbRelCurv errataCor55Tmb q :=
      Real.sq_sqrt (errataCor55_isTmb.sq_tmbRelMeanCurv_sub_nonneg (mem_univ q))
    linear_combination -hsq
  have hk1_rel := (relPrincipalCurv_eq_mul_on_regular errataCor55_isTmb ⟨mem_univ q, hqreg⟩).1
  rw [hk1_rel] at hprod
  have hmul : tmbPrincipalCurv1 errataCor55Map errataCor55Tmb q *
      tmbRelPrincipalCurv2 errataCor55Map errataCor55Tmb q = tmbRelCurv errataCor55Tmb q :=
    mul_left_cancel₀ hlam_ne (by linear_combination hprod)
  dsimp only
  rw [div_eq_iff (hk2_pos q hqV₀).ne']
  exact hmul.symm

/-- **Repaired Corollary 5.2(1) (local rank-1 extension off rank-0 singularities)**: on a proper
wavefront `(x, w)` on `U`, if `H_Ω ≥ 0` (resp. `H_Ω ≤ 0`) on an open set `V ⊆ U`, then around
every rank-1 singular point `p ∈ V \ Σ(x)₀` there is an open neighborhood `W ⊆ V \ Σ(x)₀` on which
`k₁` (resp. `k₂`) admits a `C^∞` extension (whereas `|k₂| → ∞`, resp. `|k₁| → ∞`). -/
theorem exists_nhds_smooth_extension_principalCurv_of_rankOne_off_rankZero
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U V : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    (hV : IsOpen V) (hVU : V ⊆ U) :
    ((∀ q ∈ V, 0 ≤ tmbRelMeanCurv x w q) →
      ∀ p ∈ (V \ {q | IsRankZeroSingularPoint x q}) ∩ singularSet x,
        ∃ W : Set ℝ², IsOpen W ∧ p ∈ W ∧ W ⊆ V \ {q | IsRankZeroSingularPoint x q} ∧
          HasSmoothExtensionOn (tmbPrincipalCurv1 x w) (singularSet x) W) ∧
    ((∀ q ∈ V, tmbRelMeanCurv x w q ≤ 0) →
      ∀ p ∈ (V \ {q | IsRankZeroSingularPoint x q}) ∩ singularSet x,
        ∃ W : Set ℝ², IsOpen W ∧ p ∈ W ∧ W ⊆ V \ {q | IsRankZeroSingularPoint x q} ∧
          HasSmoothExtensionOn (tmbPrincipalCurv2 x w) (singularSet x) W) := by
  have hV₀_open : IsOpen (V \ {q | IsRankZeroSingularPoint x q}) := by
    have heq : V \ {q | IsRankZeroSingularPoint x q} =
        {q ∈ V | tmbLambda x w q ≠ 0} := by
      ext q
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, and_congr_right_iff]
      intro hqV
      exact (isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw (hVU hqV)).not
    rw [heq]
    have hsub : {q ∈ V | tmbLambda x w q ≠ 0} =
        {q ∈ V | tmbLambda x w q 0 0 ≠ 0} ∪ {q ∈ V | tmbLambda x w q 0 1 ≠ 0} ∪
        {q ∈ V | tmbLambda x w q 1 0 ≠ 0} ∪ {q ∈ V | tmbLambda x w q 1 1 ≠ 0} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      refine ⟨fun ⟨hqV, hne⟩ ↦ ?_, fun hor ↦ ?_⟩
      · by_cases h00 : tmbLambda x w q 0 0 ≠ 0
        · exact Or.inl (Or.inl (Or.inl ⟨hqV, h00⟩))
        · by_cases h01 : tmbLambda x w q 0 1 ≠ 0
          · exact Or.inl (Or.inl (Or.inr ⟨hqV, h01⟩))
          · by_cases h10 : tmbLambda x w q 1 0 ≠ 0
            · exact Or.inl (Or.inr ⟨hqV, h10⟩)
            · by_cases h11 : tmbLambda x w q 1 1 ≠ 0
              · exact Or.inr ⟨hqV, h11⟩
              · push Not at h00 h01 h10 h11
                exfalso; apply hne
                ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
      · rcases hor with ((⟨hqV, h00⟩ | ⟨hqV, h01⟩) | ⟨hqV, h10⟩) | ⟨hqV, h11⟩
        · exact ⟨hqV, fun h ↦ h00 (by simp [h])⟩
        · exact ⟨hqV, fun h ↦ h01 (by simp [h])⟩
        · exact ⟨hqV, fun h ↦ h10 (by simp [h])⟩
        · exact ⟨hqV, fun h ↦ h11 (by simp [h])⟩
    rw [hsub]
    refine (((((hw.contDiffOn_tmbLambda_entry 0 0).continuousOn.mono hVU).isOpen_inter_preimage
        hV isOpen_compl_singleton).union
      (((hw.contDiffOn_tmbLambda_entry 0 1).continuousOn.mono hVU).isOpen_inter_preimage
        hV isOpen_compl_singleton)).union
      (((hw.contDiffOn_tmbLambda_entry 1 0).continuousOn.mono hVU).isOpen_inter_preimage
        hV isOpen_compl_singleton)).union
      (((hw.contDiffOn_tmbLambda_entry 1 1).continuousOn.mono hVU).isOpen_inter_preimage
        hV isOpen_compl_singleton)
  have hprod (q : ℝ²) (hqU : q ∈ U) : tmbRelPrincipalCurv1 x w q * tmbRelPrincipalCurv2 x w q =
      tmbDensity x w q * tmbRelCurv w q := by
    rw [tmbRelPrincipalCurv1_def, tmbRelPrincipalCurv2_def]
    have hsq : √(tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q) ^ 2 =
        tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q :=
      Real.sq_sqrt (hw.sq_tmbRelMeanCurv_sub_nonneg hqU)
    linear_combination -hsq
  have hH_ne_of_rk1 : ∀ p ∈ (V \ {q | IsRankZeroSingularPoint x q}) ∩ singularSet x,
      tmbRelMeanCurv x w p ≠ 0 := by
    intro p ⟨hpV₀, hp_sing⟩
    have hrk1 : IsRankOneSingularPoint x p := ⟨hp_sing, hpV₀.2⟩
    exact (isFrontNear_rankOne_iff hw (hVU hpV₀.1) hp_sing).mp
      ⟨U, hw.isOpen, hVU hpV₀.1, subset_rfl, hf, hrk1⟩
  refine ⟨fun hH_nn p hp ↦ ?_, fun hH_np p hp ↦ ?_⟩
  · have hH_pos : 0 < tmbRelMeanCurv x w p :=
      lt_of_le_of_ne (hH_nn p hp.1.1) (hH_ne_of_rk1 p hp).symm
    have hdisc_p : 0 < tmbRelMeanCurv x w p ^ 2 - tmbDensity x w p * tmbRelCurv w p := by
      have hlam0 : tmbDensity x w p = 0 :=
        not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hVU hp.1.1)).not.mp
          (fun h ↦ h.2 hp.2))
      rw [hlam0, zero_mul, sub_zero]
      exact sq_pos_of_pos hH_pos
    have hdisc_cont : ContinuousAt (fun q ↦
        tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q) p :=
      ((hw.contDiffOn_tmbRelMeanCurv.continuousOn.continuousAt
          (hw.isOpen.mem_nhds (hVU hp.1.1))).pow 2).sub
        ((hw.contDiffOn_tmbDensity.continuousOn.continuousAt
          (hw.isOpen.mem_nhds (hVU hp.1.1))).mul
          (hw.contDiffOn_tmbRelCurv.continuousOn.continuousAt
            (hw.isOpen.mem_nhds (hVU hp.1.1))))
    have hk2_p : 0 < tmbRelPrincipalCurv2 x w p := by
      rw [tmbRelPrincipalCurv2_def]
      linarith [Real.sqrt_pos.mpr hdisc_p]
    obtain ⟨δ₁, hδ₁, hdisc_nhds⟩ := Metric.continuousAt_iff.mp hdisc_cont
      (tmbRelMeanCurv x w p ^ 2 - tmbDensity x w p * tmbRelCurv w p) hdisc_p
    have hk2_cont : ContinuousAt (tmbRelPrincipalCurv2 x w) p :=
      (hw.contDiffOn_tmbRelMeanCurv.continuousOn.continuousAt
        (hw.isOpen.mem_nhds (hVU hp.1.1))).add hdisc_cont.sqrt
    obtain ⟨δ₂, hδ₂, hk2_nhds⟩ := Metric.continuousAt_iff.mp hk2_cont
      (tmbRelPrincipalCurv2 x w p) hk2_p
    let W' := Metric.ball p (min δ₁ δ₂) ∩ (V \ {q | IsRankZeroSingularPoint x q})
    have hW'_open : IsOpen W' := Metric.isOpen_ball.inter hV₀_open
    have hpW' : p ∈ W' := ⟨Metric.mem_ball_self (lt_min hδ₁ hδ₂), hp.1⟩
    have hdisc_W' : ∀ q ∈ W', 0 < tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q := by
      intro q hq
      have h1 := hdisc_nhds (lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_left _ _))
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    have hk2_W' : ∀ q ∈ W', tmbRelPrincipalCurv2 x w q ≠ 0 := by
      intro q hq
      have h1 := hk2_nhds (lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    have hW'U : W' ⊆ U := fun _ hq ↦ hVU hq.2.1
    have hdisc_cd : ContDiffOn ℝ ∞ (fun q ↦
        tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q) W' :=
      ((hw.contDiffOn_tmbRelMeanCurv.mono hW'U).pow 2).sub
        ((hw.contDiffOn_tmbDensity.mono hW'U).mul (hw.contDiffOn_tmbRelCurv.mono hW'U))
    have hk2_cd : ContDiffOn ℝ ∞ (tmbRelPrincipalCurv2 x w) W' :=
      (hw.contDiffOn_tmbRelMeanCurv.mono hW'U).add
        (fun q hq ↦ ((hdisc_cd.contDiffAt (hW'_open.mem_nhds hq)).sqrt
          (hdisc_W' q hq).ne').contDiffWithinAt)
    refine ⟨W', hW'_open, hpW', inter_subset_right,
      fun q ↦ tmbRelCurv w q / tmbRelPrincipalCurv2 x w q,
      (hw.contDiffOn_tmbRelCurv.mono hW'U).div hk2_cd hk2_W',
      fun q ⟨hqW', hqreg⟩ ↦ ?_⟩
    have hlam_ne : tmbDensity x w q ≠ 0 :=
      ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hW'U hqW')).mp ⟨hW'U hqW', hqreg⟩)
    have h1 := hprod q (hW'U hqW')
    rw [(relPrincipalCurv_eq_mul_on_regular hw ⟨hW'U hqW', hqreg⟩).1] at h1
    have hmul : tmbPrincipalCurv1 x w q * tmbRelPrincipalCurv2 x w q = tmbRelCurv w q :=
      mul_left_cancel₀ hlam_ne (by linear_combination h1)
    dsimp only
    rw [div_eq_iff (hk2_W' q hqW')]
    exact hmul.symm
  · have hH_neg : tmbRelMeanCurv x w p < 0 :=
      lt_of_le_of_ne (hH_np p hp.1.1) (hH_ne_of_rk1 p hp)
    have hdisc_p : 0 < tmbRelMeanCurv x w p ^ 2 - tmbDensity x w p * tmbRelCurv w p := by
      have hlam0 : tmbDensity x w p = 0 :=
        not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hVU hp.1.1)).not.mp
          (fun h ↦ h.2 hp.2))
      rw [hlam0, zero_mul, sub_zero]
      exact sq_pos_of_neg hH_neg
    have hdisc_cont : ContinuousAt (fun q ↦
        tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q) p :=
      ((hw.contDiffOn_tmbRelMeanCurv.continuousOn.continuousAt
          (hw.isOpen.mem_nhds (hVU hp.1.1))).pow 2).sub
        ((hw.contDiffOn_tmbDensity.continuousOn.continuousAt
          (hw.isOpen.mem_nhds (hVU hp.1.1))).mul
          (hw.contDiffOn_tmbRelCurv.continuousOn.continuousAt
            (hw.isOpen.mem_nhds (hVU hp.1.1))))
    have hk1_p : tmbRelPrincipalCurv1 x w p < 0 := by
      rw [tmbRelPrincipalCurv1_def]
      linarith [Real.sqrt_pos.mpr hdisc_p]
    obtain ⟨δ₁, hδ₁, hdisc_nhds⟩ := Metric.continuousAt_iff.mp hdisc_cont
      (tmbRelMeanCurv x w p ^ 2 - tmbDensity x w p * tmbRelCurv w p) hdisc_p
    have hk1_cont : ContinuousAt (tmbRelPrincipalCurv1 x w) p :=
      (hw.contDiffOn_tmbRelMeanCurv.continuousOn.continuousAt
        (hw.isOpen.mem_nhds (hVU hp.1.1))).sub hdisc_cont.sqrt
    obtain ⟨δ₂, hδ₂, hk1_nhds⟩ := Metric.continuousAt_iff.mp hk1_cont
      (-tmbRelPrincipalCurv1 x w p) (neg_pos.mpr hk1_p)
    let W' := Metric.ball p (min δ₁ δ₂) ∩ (V \ {q | IsRankZeroSingularPoint x q})
    have hW'_open : IsOpen W' := Metric.isOpen_ball.inter hV₀_open
    have hpW' : p ∈ W' := ⟨Metric.mem_ball_self (lt_min hδ₁ hδ₂), hp.1⟩
    have hdisc_W' : ∀ q ∈ W', 0 < tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q := by
      intro q hq
      have h1 := hdisc_nhds (lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_left _ _))
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    have hk1_W' : ∀ q ∈ W', tmbRelPrincipalCurv1 x w q ≠ 0 := by
      intro q hq
      have h1 := hk1_nhds (lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    have hW'U : W' ⊆ U := fun _ hq ↦ hVU hq.2.1
    have hdisc_cd : ContDiffOn ℝ ∞ (fun q ↦
        tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q) W' :=
      ((hw.contDiffOn_tmbRelMeanCurv.mono hW'U).pow 2).sub
        ((hw.contDiffOn_tmbDensity.mono hW'U).mul (hw.contDiffOn_tmbRelCurv.mono hW'U))
    have hk1_cd : ContDiffOn ℝ ∞ (tmbRelPrincipalCurv1 x w) W' :=
      (hw.contDiffOn_tmbRelMeanCurv.mono hW'U).sub
        (fun q hq ↦ ((hdisc_cd.contDiffAt (hW'_open.mem_nhds hq)).sqrt
          (hdisc_W' q hq).ne').contDiffWithinAt)
    refine ⟨W', hW'_open, hpW', inter_subset_right,
      fun q ↦ tmbRelCurv w q / tmbRelPrincipalCurv1 x w q,
      (hw.contDiffOn_tmbRelCurv.mono hW'U).div hk1_cd hk1_W',
      fun q ⟨hqW', hqreg⟩ ↦ ?_⟩
    have hlam_ne : tmbDensity x w q ≠ 0 :=
      ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hW'U hqW')).mp ⟨hW'U hqW', hqreg⟩)
    have h1 := hprod q (hW'U hqW')
    rw [(relPrincipalCurv_eq_mul_on_regular hw ⟨hW'U hqW', hqreg⟩).2] at h1
    have hmul : tmbPrincipalCurv2 x w q * tmbRelPrincipalCurv1 x w q = tmbRelCurv w q :=
      mul_left_cancel₀ hlam_ne (by linear_combination h1)
    dsimp only
    rw [div_eq_iff (hk1_W' q hqW')]
    exact hmul.symm

end

end Papers.arxiv_2011_09511
