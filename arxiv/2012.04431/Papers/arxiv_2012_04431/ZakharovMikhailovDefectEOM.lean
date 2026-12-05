module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Caudrelier, Matteo Stoppato, Benoît
   Vicedo, "On the Zakharov–Mikhailov action: 4d Chern–Simons origin and covariant
   Poisson algebra of the Lax connection", arXiv:2012.04431, https://arxiv.org/abs/2012.04431,
   DOI: https://doi.org/10.1007/s11005-021-01425-x. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04431.ZakharovMikhailovDefect
public import Papers.arxiv_2012_04431.ZeroCurvatureHamiltonian
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Pointwise Defect Equations of Motion from Stationarity of the Defect Action

This module completes Section 2.5 of Caudrelier, Stoppato, and Vicedo under standard Lean axioms:
using worldsheet du Bois–Reymond variational lemmas proved via smooth bump functions, we deduce
the pointwise defect equations of motion (eq. (2.14)) from stationarity of the surface
defect action $S_{\mathrm{defect}}$ under all compactly supported $C^2$ left-exponential variations
$\phi_m \mapsto e^{\epsilon \alpha_m} \phi_m$ and $\psi_n \mapsto e^{\epsilon \beta_n} \psi_n$,
and establish equivalence with the Zakharov–Mikhailov residue equations and spectral zero-curvature
flatness.

## Main declarations

- **Worldsheet du Bois–Reymond lemmas**:
  `Papers.«arxiv-2012.04431».worldsheet_duBoisReymond`,
  `Papers.«arxiv-2012.04431».worldsheet_matrix_duBoisReymond`.
- **Defect action stationarity and pointwise equations of motion**:
  `Papers.«arxiv-2012.04431».DefectStationary`,
  `Papers.«arxiv-2012.04431».defectEOM_of_stationarity`,
  `Papers.«arxiv-2012.04431».zmRes_eq_zero_of_defectStationarity`,
  `Papers.«arxiv-2012.04431».defectStationarity_iff_zmRes`,
  `Papers.«arxiv-2012.04431».spectralZeroCurvature_eq_laxCurvature`,
  `Papers.«arxiv-2012.04431».defectStationarity_iff_spectralZeroCurvature`,
  `Papers.«arxiv-2012.04431».exists_nontrivial_gl2_defectStationary`.

## Source correspondence

- Section 2.5 (eq. (2.14), `main.tex` lines 566–578): pointwise defect equations of motion and
  equivalence with the residues of the spectral zero-curvature condition eq. (2.9).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2012_04431

/-! ### 1. Worldsheet du Bois–Reymond Variational Lemmas -/

section DuBoisReymond

/-- Scalar du Bois–Reymond lemma on `Worldsheet`: if `f : Worldsheet → ℂ` is continuous and
$\int_\Sigma \chi f = 0$ for every compactly supported $C^2$ test function $\chi : \Sigma \to
\mathbb{C}$, then `f` vanishes identically on `Worldsheet`. -/
theorem worldsheet_duBoisReymond {f : Worldsheet → ℂ} (hf : Continuous f)
    (hint : ∀ χ : Worldsheet → ℂ, ContDiff ℝ 2 χ → HasCompactSupport χ →
      ∫ s : Worldsheet, χ s * f s = 0) :
    ∀ s : Worldsheet, f s = 0 := by
  intro s₀
  by_contra hf0
  let g : Worldsheet → ℝ := fun s ↦ ((f s₀)⁻¹ * f s).re
  have hg_cont : Continuous g := Complex.continuous_re.comp (continuous_const.mul hf)
  have hg0 : g s₀ = 1 := by dsimp [g]; rw [inv_mul_cancel₀ hf0, Complex.one_re]
  have hnhds : {s : Worldsheet | (1 / 2 : ℝ) < g s} ∈ 𝓝 s₀ :=
    hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by rw [hg0]; norm_num))
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  let b : ContDiffBump s₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let χ : Worldsheet → ℂ := fun s ↦ (b s : ℂ) * (f s₀)⁻¹
  have hχ_cd : ContDiff ℝ 2 χ :=
    (Complex.ofRealCLM.contDiff.comp (b.contDiff (n := (2 : ℕ∞)))).mul contDiff_const
  have hχ_cs : HasCompactSupport χ :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hre_pt (s : Worldsheet) : (χ s * f s).re = b s * g s := by
    simp only [χ, g, mul_assoc, Complex.re_ofReal_mul]
  have hpt_le (s : Worldsheet) : (1 / 2 : ℝ) * b s ≤ (χ s * f s).re := by
    rw [hre_pt s]
    by_cases hs : s ∈ Metric.ball s₀ r
    · rw [mul_comm (1 / 2 : ℝ) (b s)]
      exact mul_le_mul_of_nonneg_left (le_of_lt (hr_ball hs)) b.nonneg
    · rw [b.zero_of_le_dist (not_lt.mp (Metric.mem_ball.not.mp hs)), mul_zero, zero_mul]
  have hint_cf : Integrable (fun s : Worldsheet ↦ χ s * f s) :=
    ((Complex.continuous_ofReal.comp b.continuous |>.mul continuous_const).mul
      hf).integrable_of_hasCompactSupport hχ_cs.mul_right
  have hle : ∫ s : Worldsheet, (1 / 2 : ℝ) * b s ≤ ∫ s : Worldsheet, (χ s * f s).re :=
    integral_mono (b.integrable.const_mul (1 / 2)) (Complex.reCLM.integrable_comp hint_cf) hpt_le
  rw [integral_const_mul, show (∫ s : Worldsheet, (χ s * f s).re) =
    (∫ s : Worldsheet, χ s * f s).re from integral_re hint_cf, hint χ hχ_cd hχ_cs,
    Complex.zero_re] at hle
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (b.integral_pos (μ := volume))]

private def matrixSingleRCLM {N : ℕ} (i j : Fin N) : ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ Matrix.of fun p q ↦ if p = i ∧ q = j then c else 0
      map_add' := fun a b ↦ by ext p q; simp; split_ifs <;> simp
      map_smul' := fun r c ↦ by ext p q; simp [Complex.real_smul] }
    1 (fun c ↦ by
      rw [one_mul, Matrix.norm_le_iff (norm_nonneg c)]
      intro p q; simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]; split_ifs <;> simp)

private lemma matrixSingleRCLM_apply {N : ℕ} (i j p q : Fin N) (c : ℂ) :
    matrixSingleRCLM i j c p q = if p = i ∧ q = j then c else 0 := (rfl)

private lemma matrix_eq_sum_singleRCLM {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    M = ∑ i : Fin N, ∑ j : Fin N, matrixSingleRCLM i j (M i j) := by
  ext p q
  simp only [Matrix.sum_apply, matrixSingleRCLM_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro j _ hjq; simp [Ne.symm hjq]
    · simp
  · intro i _ hip; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hip]
  · simp

/-- Matrix du Bois–Reymond lemma on `Worldsheet`: if `M : Worldsheet → gl_N(ℂ)` is continuous and
$\int_\Sigma \mathrm{Tr}(\alpha M) = 0$ for every compactly supported $C^2$ matrix test function
$\alpha : \Sigma \to \mathfrak{gl}_N(\mathbb{C})$, then `M` vanishes identically on
`Worldsheet`. -/
theorem worldsheet_matrix_duBoisReymond {N : ℕ}
    {M : Worldsheet → Matrix (Fin N) (Fin N) ℂ} (hM : Continuous M)
    (hint : ∀ α : Worldsheet → Matrix (Fin N) (Fin N) ℂ,
      ContDiff ℝ 2 α → HasCompactSupport α →
      ∫ s : Worldsheet, Matrix.trace (α s * M s) = 0) :
    ∀ s : Worldsheet, M s = 0 := by
  have hentry (i j : Fin N) (s : Worldsheet) : M s i j = 0 := by
    refine worldsheet_duBoisReymond ((matrixEntryRCLM i j).continuous.comp hM) (fun χ hχ hcχ ↦ ?_) s
    let α : Worldsheet → Matrix (Fin N) (Fin N) ℂ := fun t ↦ matrixSingleRCLM j i (χ t)
    have htr (t : Worldsheet) : Matrix.trace (α t * M t) = χ t * M t i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, α, matrixSingleRCLM_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [hli]
        · simp
      · intro k _ hkj; exact Finset.sum_eq_zero fun l _ ↦ by simp [hkj]
      · simp
    exact (integral_congr_ae (ae_of_all _ fun t ↦ (htr t).symm)).trans
      (hint α ((matrixSingleRCLM j i).contDiff.comp hχ)
        (hcχ.comp_left (map_zero (matrixSingleRCLM j i))))
  exact fun s ↦ Matrix.ext fun i j ↦ hentry i j s

end DuBoisReymond

/-! ### 2. Defect Stationarity and Pointwise Equations of Motion -/

section DefectEquationsOfMotion

/-- Stationarity of the surface defect action $S_{\mathrm{defect}}$ under all compactly
supported $C^2$ left-exponential variations $\phi_m \mapsto e^{\epsilon \alpha_m} \phi_m$ and
$\psi_n \mapsto e^{\epsilon \beta_n} \psi_n$. -/
def DefectStationary {N N₁ N₂ : ℕ} (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) : Prop :=
  ∀ (α : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (β : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ),
    (∀ m, ContDiff ℝ 2 (α m)) → (∀ m, HasCompactSupport (α m)) →
    (∀ n, ContDiff ℝ 2 (β n)) → (∀ n, HasCompactSupport (β n)) →
    HasDerivAt (fun ε : ℝ ↦ defectAction a_pts b_pts U₀ V₀ A
      (fun m s ↦ expGL (ε • α m s) * φ m s) (fun n s ↦ expGL (ε • β n s) * ψ n s)) 0 0

/-- Definitional unfolding of `DefectStationary`. -/
theorem defectStationary_def {N N₁ N₂ : ℕ} (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) :
    DefectStationary a_pts b_pts U₀ V₀ A φ ψ =
      (∀ (α : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
        (β : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ),
        (∀ m, ContDiff ℝ 2 (α m)) → (∀ m, HasCompactSupport (α m)) →
        (∀ n, ContDiff ℝ 2 (β n)) → (∀ n, HasCompactSupport (β n)) →
        HasDerivAt (fun ε : ℝ ↦ defectAction a_pts b_pts U₀ V₀ A
          (fun m s ↦ expGL (ε • α m s) * φ m s)
          (fun n s ↦ expGL (ε • β n s) * ψ n s)) 0 0) := (rfl)

/-- Characterization of `DefectStationary` by vanishing first variation under all compactly
supported $C^2$ left-exponential variations. -/
@[simp]
theorem defectStationary_iff {N N₁ N₂ : ℕ} (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) :
    DefectStationary a_pts b_pts U₀ V₀ A φ ψ ↔
      (∀ (α : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
        (β : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ),
        (∀ m, ContDiff ℝ 2 (α m)) → (∀ m, HasCompactSupport (α m)) →
        (∀ n, ContDiff ℝ 2 (β n)) → (∀ n, HasCompactSupport (β n)) →
        HasDerivAt (fun ε : ℝ ↦ defectAction a_pts b_pts U₀ V₀ A
          (fun m s ↦ expGL (ε • α m s) * φ m s)
          (fun n s ↦ expGL (ε • β n s) * ψ n s)) 0 0) := (Iff.rfl)

private lemma contDiff_matMul_local {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A B : E → Matrix (Fin N) (Fin N) ℂ}
    (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) : ContDiff ℝ n (fun x ↦ A x * B x) := by
  have heq : (fun x ↦ A x * B x) = fun x ↦ ∑ i : Fin N, ∑ j : Fin N, matrixSingleRCLM i j
      (∑ k : Fin N, matrixEntryRCLM i k (A x) * matrixEntryRCLM k j (B x)) := by
    funext x
    simpa [Matrix.mul_apply, matrixEntryRCLM_apply] using matrix_eq_sum_singleRCLM (A x * B x)
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (matrixSingleRCLM i j).contDiff.comp (ContDiff.sum fun k _ ↦
      ((matrixEntryRCLM i k).contDiff.comp hA).mul ((matrixEntryRCLM k j).contDiff.comp hB))

private lemma contDiff_conj_const {N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℂ)
    {g : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hg : ContDiff ℝ 2 (fun s ↦ (g s).1)) (hginv : ContDiff ℝ 1 (fun s ↦ (g s)⁻¹.1)) :
    ContDiff ℝ 1 (fun s ↦ (g s).1 * M₀ * (g s)⁻¹.1) :=
  contDiff_matMul_local (contDiff_matMul_local (hg.of_le one_le_two) contDiff_const) hginv

private lemma continuous_matMul_local {N : ℕ} {A B : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun s ↦ A s * B s) :=
  (contDiff_matMul_local (contDiff_zero.mpr hA) (contDiff_zero.mpr hB)).continuous

private lemma continuous_neg_sub_sum_scalarMatMul {N K : ℕ}
    {bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ} (c : Fin K → ℂ)
    {res : Fin K → Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hbg : Continuous bg) (hres : ∀ k, ContDiff ℝ 1 (res k)) :
    Continuous (fun s ↦ -bg s - ∑ k : Fin K, scalarMatMulCLM N (c k) (res k s)) :=
  hbg.neg.sub (ContDiff.sum fun k _ ↦ (scalarMatMulCLM N (c k)).contDiff.comp (hres k)).continuous

private lemma continuous_laxEta_pullback {N N₁ N₂ : ℕ} {a_pts : Fin N₁ → ℂ} {b_pts : Fin N₂ → ℂ}
    {V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ} {V₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hV₀_bg : Continuous V₀_bg) (hψ : ∀ n, ContDiff ℝ 2 (fun s ↦ (ψ n s).1))
    (hψinv : ∀ n, ContDiff ℝ 1 (fun s ↦ (ψ n s)⁻¹.1))
    (hA_eta : ∀ m s, A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] =
      laxEta (V₀_bg s) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n) (a_pts m)) (m : Fin N₁) :
    Continuous (fun s ↦ A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1]) := by
  simp only [hA_eta, laxEta_def, ← scalarMatMulCLM_apply]
  exact continuous_neg_sub_sum_scalarMatMul (fun n ↦ (a_pts m - b_pts n)⁻¹) hV₀_bg fun n ↦ by
    simpa only [dressedV_def] using contDiff_conj_const (V₀ n) (hψ n) (hψinv n)

private lemma continuous_laxXi_pullback {N N₁ N₂ : ℕ} {a_pts : Fin N₁ → ℂ} {b_pts : Fin N₂ → ℂ}
    {U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ} {U₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hU₀_bg : Continuous U₀_bg) (hφ : ∀ m, ContDiff ℝ 2 (fun s ↦ (φ m s).1))
    (hφinv : ∀ m, ContDiff ℝ 1 (fun s ↦ (φ m s)⁻¹.1))
    (hA_xi : ∀ n s, A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] =
      laxXi (U₀_bg s) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) (b_pts n)) (n : Fin N₂) :
    Continuous (fun s ↦ A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1]) := by
  simp only [hA_xi, laxXi_def, ← scalarMatMulCLM_apply]
  exact continuous_neg_sub_sum_scalarMatMul (fun m ↦ (b_pts n - a_pts m)⁻¹) hU₀_bg fun m ↦ by
    simpa only [dressedU_def] using contDiff_conj_const (U₀ m) (hφ m) (hφinv m)

private lemma contDiff_pi_single {K : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Worldsheet → F} (hf : ContDiff ℝ 2 f) (i j : Fin K) :
    ContDiff ℝ 2 ((Pi.single i f : Fin K → Worldsheet → F) j) := by
  by_cases h : j = i
  · rw [h, Pi.single_eq_same]; exact hf
  · rw [Pi.single_eq_of_ne h]; exact contDiff_const

private lemma hasCompactSupport_pi_single {K : ℕ} {F : Type*} [Zero F]
    {f : Worldsheet → F} (hf : HasCompactSupport f) (i j : Fin K) :
    HasCompactSupport ((Pi.single i f : Fin K → Worldsheet → F) j) := by
  by_cases h : j = i
  · rw [h, Pi.single_eq_same]; exact hf
  · rw [Pi.single_eq_of_ne h]; exact HasCompactSupport.zero

/-- **Pointwise defect equations of motion from stationarity**:
if the surface defect action $S_{\mathrm{defect}}$ is stationary at $(A, \{\phi_m\}, \{\psi_n\})$
under all compactly supported $C^2$ left-exponential variations, then for every $m, n$ and every
worldsheet point $s \in \Sigma$,
$$\partial_\eta U_m - [U_m, A_\eta(\cdot, a_m)] = 0, \qquad
  \partial_\xi V_n - [V_n, A_\xi(\cdot, b_n)] = 0.$$ -/
theorem defectEOM_of_stationarity {N N₁ N₂ : ℕ} {a_pts : Fin N₁ → ℂ} {b_pts : Fin N₂ → ℂ}
    {U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ} {V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hA_U : ∀ m : Fin N₁, Continuous (fun s ↦ A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1]))
    (hA_V : ∀ n : Fin N₂, Continuous (fun s ↦ A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1]))
    (hφ : ∀ m, ContDiff ℝ 2 (fun s ↦ (φ m s).1)) (hφinv : ∀ m, ContDiff ℝ 1 (fun s ↦ (φ m s)⁻¹.1))
    (hψ : ∀ n, ContDiff ℝ 2 (fun s ↦ (ψ n s).1)) (hψinv : ∀ n, ContDiff ℝ 1 (fun s ↦ (ψ n s)⁻¹.1))
    (hintU : ∀ m : Fin N₁,
      Integrable (fun s ↦ defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂,
      Integrable (fun s ↦ defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis))
    (hstat : DefectStationary a_pts b_pts U₀ V₀ A φ ψ) :
    (∀ (m : Fin N₁) (s : Worldsheet), partialEta (fun t ↦ dressedU U₀ (fun k ↦ φ k t) m) s -
      (dressedU U₀ (fun k ↦ φ k s) m * A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] -
        A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] * dressedU U₀ (fun k ↦ φ k s) m) = 0) ∧
    (∀ (n : Fin N₂) (s : Worldsheet), partialXi (fun t ↦ dressedV V₀ (fun k ↦ ψ k t) n) s -
      (dressedV V₀ (fun k ↦ ψ k s) n * A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] -
        A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] * dressedV V₀ (fun k ↦ ψ k s) n) = 0) := by
  constructor
  · intro m
    have hU_cd : ContDiff ℝ 1 (fun s ↦ dressedU U₀ (fun k ↦ φ k s) m) := by
      simpa only [dressedU_def] using contDiff_conj_const (U₀ m) (hφ m) (hφinv m)
    have hEU_cont : Continuous (fun s ↦ partialEta (fun t ↦ dressedU U₀ (fun k ↦ φ k t) m) s -
        (dressedU U₀ (fun k ↦ φ k s) m * A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] -
          A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] * dressedU U₀ (fun k ↦ φ k s) m)) :=
      ((hU_cd.fderiv_right (m := 0) le_rfl).continuous.eval_const worldsheetEta).sub
        ((continuous_matMul_local hU_cd.continuous (hA_U m)).sub
          (continuous_matMul_local (hA_U m) hU_cd.continuous))
    refine worldsheet_matrix_duBoisReymond hEU_cont fun α₀ hα₀ hcα₀ ↦ ?_
    have huniq := (firstVariation_defectAction a_pts b_pts U₀ V₀ hA_U hA_V hφ hφinv hψ hψinv
      (contDiff_pi_single hα₀ m) (hasCompactSupport_pi_single hcα₀ m) (fun _ ↦ contDiff_const)
      (fun _ ↦ HasCompactSupport.zero) hintU hintV).unique
      (hstat (Pi.single m α₀) 0 (contDiff_pi_single hα₀ m) (hasCompactSupport_pi_single hcα₀ m)
        (fun _ ↦ contDiff_const) (fun _ ↦ HasCompactSupport.zero))
    simp only [show (fun _ : Fin N ↦ (0 : Fin N → ℂ)) = (0 : Matrix (Fin N) (Fin N) ℂ) from rfl,
      Matrix.zero_mul, Matrix.trace_zero, integral_zero, Finset.sum_const_zero, sub_zero] at huniq
    rw [Finset.sum_eq_single m (fun m' _ hm' ↦ by simp [Pi.single_eq_of_ne hm'])
      (by simp), Pi.single_eq_same] at huniq
    exact huniq
  · intro n
    have hV_cd : ContDiff ℝ 1 (fun s ↦ dressedV V₀ (fun k ↦ ψ k s) n) := by
      simpa only [dressedV_def] using contDiff_conj_const (V₀ n) (hψ n) (hψinv n)
    have hEV_cont : Continuous (fun s ↦ partialXi (fun t ↦ dressedV V₀ (fun k ↦ ψ k t) n) s -
        (dressedV V₀ (fun k ↦ ψ k s) n * A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] -
          A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] * dressedV V₀ (fun k ↦ ψ k s) n)) :=
      ((hV_cd.fderiv_right (m := 0) le_rfl).continuous.eval_const worldsheetXi).sub
        ((continuous_matMul_local hV_cd.continuous (hA_V n)).sub
          (continuous_matMul_local (hA_V n) hV_cd.continuous))
    refine worldsheet_matrix_duBoisReymond hEV_cont fun β₀ hβ₀ hcβ₀ ↦ ?_
    have huniq := (firstVariation_defectAction a_pts b_pts U₀ V₀ hA_U hA_V hφ hφinv hψ hψinv
      (fun _ ↦ contDiff_const) (fun _ ↦ HasCompactSupport.zero) (contDiff_pi_single hβ₀ n)
      (hasCompactSupport_pi_single hcβ₀ n) hintU hintV).unique
      (hstat 0 (Pi.single n β₀) (fun _ ↦ contDiff_const) (fun _ ↦ HasCompactSupport.zero)
        (contDiff_pi_single hβ₀ n) (hasCompactSupport_pi_single hcβ₀ n))
    simp only [show (fun _ : Fin N ↦ (0 : Fin N → ℂ)) = (0 : Matrix (Fin N) (Fin N) ℂ) from rfl,
      Matrix.zero_mul, Matrix.trace_zero, integral_zero, Finset.sum_const_zero, zero_sub,
      neg_eq_zero] at huniq
    rw [Finset.sum_eq_single n (fun n' _ hn' ↦ by simp [Pi.single_eq_of_ne hn'])
      (by simp), Pi.single_eq_same] at huniq
    exact huniq

/-- **Zakharov–Mikhailov defect equations of motion from stationarity**:
when $A_\eta(\cdot, a_m) = \mathcal{L}_\eta(a_m)$ and $A_\xi(\cdot, b_n) = \mathcal{L}_\xi(b_n)$
with continuous background matrices $U_0, V_0$, stationarity of $S_{\mathrm{defect}}$ implies
pointwise vanishing of `zmResU` and `zmResV` at every defect index and every worldsheet point
$s \in \Sigma$. -/
theorem zmRes_eq_zero_of_defectStationarity {N N₁ N₂ : ℕ} {a_pts : Fin N₁ → ℂ} {b_pts : Fin N₂ → ℂ}
    {U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ} {V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ}
    {U₀_bg V₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hU₀_bg : Continuous U₀_bg) (hV₀_bg : Continuous V₀_bg)
    (hφ : ∀ m, ContDiff ℝ 2 (fun s ↦ (φ m s).1)) (hφinv : ∀ m, ContDiff ℝ 1 (fun s ↦ (φ m s)⁻¹.1))
    (hψ : ∀ n, ContDiff ℝ 2 (fun s ↦ (ψ n s).1)) (hψinv : ∀ n, ContDiff ℝ 1 (fun s ↦ (ψ n s)⁻¹.1))
    (hintU : ∀ m : Fin N₁,
      Integrable (fun s ↦ defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂,
      Integrable (fun s ↦ defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis))
    (hA_eta : ∀ m s, A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] =
      laxEta (V₀_bg s) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n) (a_pts m))
    (hA_xi : ∀ n s, A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] =
      laxXi (U₀_bg s) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) (b_pts n))
    (hstat : DefectStationary a_pts b_pts U₀ V₀ A φ ψ) :
    (∀ (m : Fin N₁) (s : Worldsheet), zmResU (V₀_bg s) a_pts b_pts
      (fun k ↦ dressedU U₀ (fun j ↦ φ j s) k) (fun k ↦ dressedV V₀ (fun j ↦ ψ j s) k)
      (fun k ↦ partialEta (fun t ↦ dressedU U₀ (fun j ↦ φ j t) k) s) m = 0) ∧
    (∀ (n : Fin N₂) (s : Worldsheet), zmResV (U₀_bg s) a_pts b_pts
      (fun k ↦ dressedU U₀ (fun j ↦ φ j s) k) (fun k ↦ dressedV V₀ (fun j ↦ ψ j s) k)
      (fun k ↦ partialXi (fun t ↦ dressedV V₀ (fun j ↦ ψ j t) k) s) n = 0) := by
  obtain ⟨hU, hV⟩ := defectEOM_of_stationarity
    (continuous_laxEta_pullback hV₀_bg hψ hψinv hA_eta)
    (continuous_laxXi_pullback hU₀_bg hφ hφinv hA_xi) hφ hφinv hψ hψinv hintU hintV hstat
  refine ⟨fun m s ↦ ?_, fun n s ↦ ?_⟩
  · have hm := hU m s; rw [hA_eta m s, laxEta_def] at hm; rw [zmResU_def, ← hm]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, sub_eq_add_neg]; abel
  · have hn := hV n s; rw [hA_xi n s, laxXi_def] at hn; rw [zmResV_def, ← hn]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, sub_eq_add_neg]; abel

/-- **Biconditional characterization of defect stationarity**:
when $A$ agrees on the surface defects with the meromorphic Lax connection $\mathcal{L}$,
stationarity of $S_{\mathrm{defect}}$ under all compactly supported $C^2$ defect variations holds
if and only if the Zakharov–Mikhailov residue equations `zmResU m = 0` and `zmResV n = 0` hold
pointwise at every worldsheet point $s \in \Sigma$. -/
theorem defectStationarity_iff_zmRes {N N₁ N₂ : ℕ} {a_pts : Fin N₁ → ℂ} {b_pts : Fin N₂ → ℂ}
    {U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ} {V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ}
    {U₀_bg V₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hU₀_bg : Continuous U₀_bg) (hV₀_bg : Continuous V₀_bg)
    (hφ : ∀ m, ContDiff ℝ 2 (fun s ↦ (φ m s).1)) (hφinv : ∀ m, ContDiff ℝ 1 (fun s ↦ (φ m s)⁻¹.1))
    (hψ : ∀ n, ContDiff ℝ 2 (fun s ↦ (ψ n s).1)) (hψinv : ∀ n, ContDiff ℝ 1 (fun s ↦ (ψ n s)⁻¹.1))
    (hintU : ∀ m : Fin N₁,
      Integrable (fun s ↦ defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂,
      Integrable (fun s ↦ defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis))
    (hA_eta : ∀ m s, A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] =
      laxEta (V₀_bg s) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n) (a_pts m))
    (hA_xi : ∀ n s, A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] =
      laxXi (U₀_bg s) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) (b_pts n)) :
    DefectStationary a_pts b_pts U₀ V₀ A φ ψ ↔ ∀ s : Worldsheet,
      (∀ m : Fin N₁, zmResU (V₀_bg s) a_pts b_pts
        (fun k ↦ dressedU U₀ (fun j ↦ φ j s) k) (fun k ↦ dressedV V₀ (fun j ↦ ψ j s) k)
        (fun k ↦ partialEta (fun t ↦ dressedU U₀ (fun j ↦ φ j t) k) s) m = 0) ∧
      (∀ n : Fin N₂, zmResV (U₀_bg s) a_pts b_pts
        (fun k ↦ dressedU U₀ (fun j ↦ φ j s) k) (fun k ↦ dressedV V₀ (fun j ↦ ψ j s) k)
        (fun k ↦ partialXi (fun t ↦ dressedV V₀ (fun j ↦ ψ j t) k) s) n = 0) := by
  constructor
  · intro hstat s
    obtain ⟨hU, hV⟩ := zmRes_eq_zero_of_defectStationarity hU₀_bg hV₀_bg hφ hφinv hψ hψinv
      hintU hintV hA_eta hA_xi hstat
    exact ⟨fun m ↦ hU m s, fun n ↦ hV n s⟩
  · intro hres α β hα hcα hβ hcβ
    refine (defectVariation_on_laxConnection U₀ V₀ U₀_bg V₀_bg A φ ψ α β
      (continuous_laxEta_pullback hV₀_bg hψ hψinv hA_eta)
      (continuous_laxXi_pullback hU₀_bg hφ hφinv hA_xi)
      hφ hφinv hψ hψinv hα hcα hβ hcβ hintU hintV hA_eta hA_xi).congr_deriv ?_
    rw [Finset.sum_eq_zero fun m _ ↦ by
      rw [integral_congr_ae (ae_of_all _ fun s ↦ by
        rw [(hres s).1 m, Matrix.mul_zero, Matrix.trace_zero]), integral_zero],
      Finset.sum_eq_zero fun n _ ↦ by
        rw [integral_congr_ae (ae_of_all _ fun s ↦ by
          rw [(hres s).2 n, Matrix.mul_zero, Matrix.trace_zero]), integral_zero], sub_zero]

private lemma hasDerivAt_ray_of_differentiableAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Worldsheet → F} {s v : Worldsheet} (hf : DifferentiableAt ℝ f s) :
    HasDerivAt (fun t : ℝ ↦ f (s + t • v)) (fderiv ℝ f s v) 0 := by
  have hfd : HasFDerivAt f (fderiv ℝ f s) (s + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact hfd.comp_hasDerivAt 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s)

private lemma fderiv_neg_sub_sum_scalarMatMul {N K : ℕ}
    {bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ} (c : Fin K → ℂ)
    {res : Fin K → Worldsheet → Matrix (Fin N) (Fin N) ℂ} {s v : Worldsheet}
    (hbg : DifferentiableAt ℝ bg s) (hres : ∀ k, DifferentiableAt ℝ (res k) s) :
    fderiv ℝ (fun t ↦ -bg t - ∑ k : Fin K, scalarMatMulCLM N (c k) (res k t)) s v =
      -fderiv ℝ bg s v - ∑ k : Fin K, c k • fderiv ℝ (res k) s v := by
  have hdiff : DifferentiableAt ℝ
      (fun t ↦ -bg t - ∑ k : Fin K, scalarMatMulCLM N (c k) (res k t)) s :=
    hbg.neg.sub (DifferentiableAt.fun_sum fun k _ ↦
      (scalarMatMulCLM N (c k)).differentiableAt.comp s (hres k))
  have htot := (hasDerivAt_ray_of_differentiableAt hbg (v := v)).fun_neg.fun_sub
    (HasDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin K))) ↦
      (scalarMatMulCLM N (c k)).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_ray_of_differentiableAt (hres k) (v := v)))
  exact ((hasDerivAt_ray_of_differentiableAt hdiff (v := v)).unique htot).trans (by congr 2)

/-- Identification of the differential zero-curvature expression
$\partial_\eta \mathcal{L}_\xi(z) - \partial_\xi \mathcal{L}_\eta(z) +
[\mathcal{L}_\eta(z), \mathcal{L}_\xi(z)]$ with `spectralZeroCurvature` at any differentiable
point $s \in \Sigma$. -/
theorem spectralZeroCurvature_eq_laxCurvature {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {U₀_bg V₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ} {s : Worldsheet}
    (hU₀_diff : DifferentiableAt ℝ U₀_bg s) (hV₀_diff : DifferentiableAt ℝ V₀_bg s)
    (hφ : ∀ m, DifferentiableAt ℝ (fun t ↦ (φ m t).1) s)
    (hφinv : ∀ m, DifferentiableAt ℝ (fun t ↦ (φ m t)⁻¹.1) s)
    (hψ : ∀ n, DifferentiableAt ℝ (fun t ↦ (ψ n t).1) s)
    (hψinv : ∀ n, DifferentiableAt ℝ (fun t ↦ (ψ n t)⁻¹.1) s) (z : ℂ) :
    partialEta (fun t ↦ laxXi (U₀_bg t) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k t) m) z) s -
      partialXi (fun t ↦ laxEta (V₀_bg t) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k t) n) z) s +
      (laxEta (V₀_bg s) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n) z *
          laxXi (U₀_bg s) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) z -
        laxXi (U₀_bg s) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) z *
          laxEta (V₀_bg s) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n) z) =
      spectralZeroCurvature (U₀_bg s) (V₀_bg s) (partialEta U₀_bg s) (partialXi V₀_bg s)
        a_pts b_pts
        (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n)
        (fun m ↦ partialEta (fun t ↦ dressedU U₀ (fun k ↦ φ k t) m) s)
        (fun n ↦ partialXi (fun t ↦ dressedV V₀ (fun k ↦ ψ k t) n) s) z := by
  have hdU (m : Fin N₁) : DifferentiableAt ℝ (fun t ↦ dressedU U₀ (fun k ↦ φ k t) m) s :=
    differentiableAt_matrix_mul
      (differentiableAt_matrix_mul (hφ m) (differentiableAt_const (U₀ m))) (hφinv m)
  have hdV (n : Fin N₂) : DifferentiableAt ℝ (fun t ↦ dressedV V₀ (fun k ↦ ψ k t) n) s :=
    differentiableAt_matrix_mul
      (differentiableAt_matrix_mul (hψ n) (differentiableAt_const (V₀ n))) (hψinv n)
  have hd_xi :
      partialEta (fun t ↦ laxXi (U₀_bg t) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k t) m) z) s =
        -partialEta U₀_bg s - ∑ m : Fin N₁,
          (z - a_pts m)⁻¹ • partialEta (fun t ↦ dressedU U₀ (fun k ↦ φ k t) m) s := by
    simp only [partialEta_def, laxXi_def, ← scalarMatMulCLM_apply]
    exact fderiv_neg_sub_sum_scalarMatMul (fun m ↦ (z - a_pts m)⁻¹) hU₀_diff hdU
  have hd_eta :
      partialXi (fun t ↦ laxEta (V₀_bg t) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k t) n) z) s =
        -partialXi V₀_bg s - ∑ n : Fin N₂,
          (z - b_pts n)⁻¹ • partialXi (fun t ↦ dressedV V₀ (fun k ↦ ψ k t) n) s := by
    simp only [partialXi_def, laxEta_def, ← scalarMatMulCLM_apply]
    exact fderiv_neg_sub_sum_scalarMatMul (fun n ↦ (z - b_pts n)⁻¹) hV₀_diff hdV
  rw [hd_xi, hd_eta, spectralZeroCurvature_def]

/-- **Equivalence of defect stationarity and spectral zero-curvature flatness**:
for distinct pole families $\{a_m\}_{m=1}^{N_1} \sqcup \{b_n\}_{n=1}^{N_2}$ and a flat
background pair $(U_0, V_0)$ satisfying $\partial_\eta U_0 - \partial_\xi V_0 + [U_0, V_0] = 0$,
stationarity of $S_{\mathrm{defect}}$ on the Lax connection holds if and only if
`spectralZeroCurvature` vanishes identically away from all poles $a_m, b_n$. -/
theorem defectStationarity_iff_spectralZeroCurvature {N N₁ N₂ : ℕ}
    {a_pts : Fin N₁ → ℂ} {b_pts : Fin N₂ → ℂ}
    (ha : Function.Injective a_pts) (hb : Function.Injective b_pts)
    (hab : ∀ (m : Fin N₁) (n : Fin N₂), a_pts m ≠ b_pts n)
    {U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ} {V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ}
    {U₀_bg V₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hU₀_bg : Continuous U₀_bg) (hV₀_bg : Continuous V₀_bg)
    (hbg : ∀ s : Worldsheet,
      partialEta U₀_bg s - partialXi V₀_bg s + (U₀_bg s * V₀_bg s - V₀_bg s * U₀_bg s) = 0)
    (hφ : ∀ m, ContDiff ℝ 2 (fun s ↦ (φ m s).1)) (hφinv : ∀ m, ContDiff ℝ 1 (fun s ↦ (φ m s)⁻¹.1))
    (hψ : ∀ n, ContDiff ℝ 2 (fun s ↦ (ψ n s).1)) (hψinv : ∀ n, ContDiff ℝ 1 (fun s ↦ (ψ n s)⁻¹.1))
    (hintU : ∀ m : Fin N₁,
      Integrable (fun s ↦ defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂,
      Integrable (fun s ↦ defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis))
    (hA_eta : ∀ m s, A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] =
      laxEta (V₀_bg s) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n) (a_pts m))
    (hA_xi : ∀ n s, A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] =
      laxXi (U₀_bg s) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) (b_pts n)) :
    DefectStationary a_pts b_pts U₀ V₀ A φ ψ ↔
      ∀ (s : Worldsheet) (z : ℂ), (∀ m : Fin N₁, z ≠ a_pts m) → (∀ n : Fin N₂, z ≠ b_pts n) →
        spectralZeroCurvature (U₀_bg s) (V₀_bg s) (partialEta U₀_bg s) (partialXi V₀_bg s)
          a_pts b_pts
          (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n)
          (fun m ↦ partialEta (fun t ↦ dressedU U₀ (fun k ↦ φ k t) m) s)
          (fun n ↦ partialXi (fun t ↦ dressedV V₀ (fun k ↦ ψ k t) n) s) z = 0 := by
  rw [defectStationarity_iff_zmRes hU₀_bg hV₀_bg hφ hφinv hψ hψinv hintU hintV hA_eta hA_xi]
  refine forall_congr' fun s ↦ ?_
  rw [spectralZeroCurvature_eq_zero_iff (U₀_bg s) (V₀_bg s) (partialEta U₀_bg s)
    (partialXi V₀_bg s) ha hb hab]
  exact ⟨fun ⟨hU, hV⟩ ↦ ⟨hbg s, hU, hV⟩, fun ⟨_, hU, hV⟩ ↦ ⟨hU, hV⟩⟩

private def gl2StatU0 : Matrix (Fin 2) (Fin 2) ℂ :=
  1 - (2 : ℂ) • Matrix.single 1 1 (1 : ℂ)

private def gl2StatV0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 1 (1 : ℂ)

private def gl2StatCoeff (s : Worldsheet) : ℂ :=
  (1 / 2 : ℂ) * (s 0 : ℂ) * Complex.exp (-(s 1 : ℂ))

private def gl2StatPhi (s : Worldsheet) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := 1 + matrixSingleRCLM 0 1 (gl2StatCoeff s)
  inv := 1 - matrixSingleRCLM 0 1 (gl2StatCoeff s)
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, matrixSingleRCLM_apply]
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, matrixSingleRCLM_apply]
    fin_cases i <;> fin_cases j <;> simp

private def gl2StatPsi (s : Worldsheet) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := matrixSingleRCLM 0 0 (Complex.exp (-(s 1 : ℂ) / 2)) +
    matrixSingleRCLM 1 1 (Complex.exp ((s 1 : ℂ) / 2))
  inv := matrixSingleRCLM 0 0 (Complex.exp ((s 1 : ℂ) / 2)) +
    matrixSingleRCLM 1 1 (Complex.exp (-(s 1 : ℂ) / 2))
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
      matrixSingleRCLM_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add] <;> ring_nf <;> simp
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
      matrixSingleRCLM_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add] <;> ring_nf <;> simp

private def gl2StatProjWS (p : Spacetime) : Worldsheet :=
  ![p ηIdx, p ξIdx]

private lemma gl2StatProjWS_defectEmbed (z : ℂ) (s : Worldsheet) :
    gl2StatProjWS (defectEmbed z s) = s := by
  ext i
  rw [defectEmbed_def]
  fin_cases i <;> simp [gl2StatProjWS, ηIdx_def, ξIdx_def]

private lemma contDiff_gl2StatCoeff : ContDiff ℝ 2 gl2StatCoeff := by
  have h0 : ContDiff ℝ 2 (fun s : Worldsheet ↦ (s 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have h1 : ContDiff ℝ 2 (fun s : Worldsheet ↦ -(s 1 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).neg
  exact (contDiff_const.mul h0).mul (Complex.contDiff_exp.comp h1)

private lemma contDiff_gl2StatPhi_val : ContDiff ℝ 2 (fun s ↦ (gl2StatPhi s).1) :=
  contDiff_const.add ((matrixSingleRCLM 0 1).contDiff.comp contDiff_gl2StatCoeff)

private lemma contDiff_gl2StatPhi_inv : ContDiff ℝ 2 (fun s ↦ (gl2StatPhi s)⁻¹.1) :=
  contDiff_const.sub ((matrixSingleRCLM 0 1).contDiff.comp contDiff_gl2StatCoeff)

private lemma contDiff_gl2StatPsi_val : ContDiff ℝ 2 (fun s ↦ (gl2StatPsi s).1) := by
  have he1 : ContDiff ℝ 2 (fun s : Worldsheet ↦ Complex.exp (-(s 1 : ℂ) / 2)) :=
    Complex.contDiff_exp.comp (((Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).neg).div_const 2)
  have he2 : ContDiff ℝ 2 (fun s : Worldsheet ↦ Complex.exp ((s 1 : ℂ) / 2)) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).div_const 2)
  exact ((matrixSingleRCLM 0 0).contDiff.comp he1).add ((matrixSingleRCLM 1 1).contDiff.comp he2)

private lemma contDiff_gl2StatPsi_inv : ContDiff ℝ 2 (fun s ↦ (gl2StatPsi s)⁻¹.1) := by
  have he1 : ContDiff ℝ 2 (fun s : Worldsheet ↦ Complex.exp ((s 1 : ℂ) / 2)) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).div_const 2)
  have he2 : ContDiff ℝ 2 (fun s : Worldsheet ↦ Complex.exp (-(s 1 : ℂ) / 2)) :=
    Complex.contDiff_exp.comp (((Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).neg).div_const 2)
  exact ((matrixSingleRCLM 0 0).contDiff.comp he1).add ((matrixSingleRCLM 1 1).contDiff.comp he2)

private lemma gl2Stat_dressedU (s : Worldsheet) :
    dressedU (fun _ : Fin 1 ↦ gl2StatU0) (fun _ ↦ gl2StatPhi s) 0 =
      gl2StatU0 + matrixSingleRCLM 0 1 (-(s 0 : ℂ) * Complex.exp (-(s 1 : ℂ))) := by
  ext i j
  simp only [dressedU_def, gl2StatPhi, gl2StatU0, gl2StatCoeff,
    matrixSingleRCLM_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [matrixSingleRCLM_apply]
  ring

private lemma gl2Stat_dressedV (s : Worldsheet) :
    dressedV (fun _ : Fin 1 ↦ gl2StatV0) (fun _ ↦ gl2StatPsi s) 0 =
      matrixSingleRCLM 0 1 (Complex.exp (-(s 1 : ℂ))) := by
  ext i j
  simp only [dressedV_def, gl2StatPsi, gl2StatV0, matrixSingleRCLM_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp [matrixSingleRCLM_apply, ← Complex.exp_add]

private lemma gl2Stat_hasFDerivAt_neg_s1 (s : Worldsheet) :
    HasFDerivAt (fun t : Worldsheet ↦ -(t 1 : ℂ))
      (-Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) s :=
  (Complex.ofRealCLM.hasFDerivAt.comp s
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).neg

private lemma gl2Stat_fderiv_exp_neg_s1_xi (s : Worldsheet) :
    fderiv ℝ (fun t : Worldsheet ↦ Complex.exp (-(t 1 : ℂ))) s worldsheetXi =
      -Complex.exp (-(s 1 : ℂ)) := by
  have h := ((Complex.hasDerivAt_exp (-(s 1 : ℂ))).comp_hasFDerivAt s
    (gl2Stat_hasFDerivAt_neg_s1 s)).fderiv
  erw [h]
  simp [worldsheetXi_apply]

private lemma gl2Stat_partialEta_phi (s : Worldsheet) :
    partialEta (fun t ↦ (gl2StatPhi t).1) s =
      matrixSingleRCLM 0 1 ((1 / 2 : ℂ) * Complex.exp (-(s 1 : ℂ))) := by
  have hd : DifferentiableAt ℝ (fun t ↦ (gl2StatPhi t).1) s :=
    (contDiff_gl2StatPhi_val.differentiable two_ne_zero) s
  ext i j
  rw [(congrFun (congrFun (partialEta_def (F := Matrix (Fin 2) (Fin 2) ℂ)
    (fun t ↦ (gl2StatPhi t).1) s) i) j).trans
    (fderiv_matrix_entry_apply hd i j worldsheetEta).symm]
  fin_cases i <;> fin_cases j
  · simp [gl2StatPhi, matrixSingleRCLM_apply]
  · have hfn : (fun t : Worldsheet ↦ (gl2StatPhi t).1 0 1) =
        (fun t : Worldsheet ↦ (1 / 2 : ℂ) * (t 0 : ℂ)) *
          (fun t : Worldsheet ↦ Complex.exp (-(t 1 : ℂ))) := by
      ext t; simp [gl2StatPhi, gl2StatCoeff, matrixSingleRCLM_apply]
    have hf0 : HasFDerivAt (fun t : Worldsheet ↦ (1 / 2 : ℂ) * (t 0 : ℂ))
        ((1 / 2 : ℂ) • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0))) s :=
      (Complex.ofRealCLM.hasFDerivAt.comp s
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt).const_mul _
    have hf1 := (Complex.hasDerivAt_exp (-(s 1 : ℂ))).comp_hasFDerivAt s
      (gl2Stat_hasFDerivAt_neg_s1 s)
    change fderiv ℝ (fun t : Worldsheet ↦ (gl2StatPhi t).1 0 1) s worldsheetEta =
      matrixSingleRCLM 0 1 ((1 / 2 : ℂ) * Complex.exp (-(s 1 : ℂ))) 0 1
    rw [hfn]
    erw [(hf0.mul hf1).fderiv]
    simp [worldsheetEta_apply, matrixSingleRCLM_apply]
    ring
  · simp [gl2StatPhi, matrixSingleRCLM_apply]
  · simp [gl2StatPhi, matrixSingleRCLM_apply]

private lemma gl2Stat_partialEta_dressedU (s : Worldsheet) :
    partialEta (fun t ↦ dressedU (fun _ : Fin 1 ↦ gl2StatU0) (fun _ ↦ gl2StatPhi t) 0) s =
      matrixSingleRCLM 0 1 (-Complex.exp (-(s 1 : ℂ))) := by
  have heq : (fun t ↦ dressedU (fun _ : Fin 1 ↦ gl2StatU0) (fun _ ↦ gl2StatPhi t) 0) =
      fun t : Worldsheet ↦
        (gl2StatU0 + matrixSingleRCLM 0 1 (-(t 0 : ℂ) * Complex.exp (-(t 1 : ℂ))) :
          Matrix (Fin 2) (Fin 2) ℂ) :=
    funext gl2Stat_dressedU
  have hd_sc : DifferentiableAt ℝ (fun t : Worldsheet ↦ -(t 0 : ℂ) * Complex.exp (-(t 1 : ℂ))) s :=
    ((Complex.ofRealCLM.differentiableAt.comp s
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt).neg).mul
      (Complex.differentiableAt_exp.comp s ((Complex.ofRealCLM.differentiableAt.comp s
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt).neg))
  have hd : DifferentiableAt ℝ
      (fun t : Worldsheet ↦
        (gl2StatU0 + matrixSingleRCLM 0 1 (-(t 0 : ℂ) * Complex.exp (-(t 1 : ℂ))) :
          Matrix (Fin 2) (Fin 2) ℂ)) s :=
    (differentiableAt_const gl2StatU0).add ((matrixSingleRCLM 0 1).differentiableAt.comp s hd_sc)
  rw [heq]
  ext i j
  rw [(congrFun (congrFun (partialEta_def (F := Matrix (Fin 2) (Fin 2) ℂ)
    (fun t : Worldsheet ↦
      (gl2StatU0 + matrixSingleRCLM 0 1 (-(t 0 : ℂ) * Complex.exp (-(t 1 : ℂ))) :
        Matrix (Fin 2) (Fin 2) ℂ)) s) i) j).trans
    (fderiv_matrix_entry_apply hd i j worldsheetEta).symm]
  fin_cases i <;> fin_cases j
  · simp [gl2StatU0, matrixSingleRCLM_apply]
  · have hfn : (fun t : Worldsheet ↦
        (gl2StatU0 + matrixSingleRCLM 0 1 (-(t 0 : ℂ) * Complex.exp (-(t 1 : ℂ))) :
          Matrix (Fin 2) (Fin 2) ℂ) 0 1) =
        (fun t : Worldsheet ↦ -(t 0 : ℂ)) * (fun t : Worldsheet ↦ Complex.exp (-(t 1 : ℂ))) := by
      ext t; simp [gl2StatU0, matrixSingleRCLM_apply]
    have hf0 : HasFDerivAt (fun t : Worldsheet ↦ -(t 0 : ℂ))
        (-Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) s :=
      (Complex.ofRealCLM.hasFDerivAt.comp s
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt).neg
    have hf1 := (Complex.hasDerivAt_exp (-(s 1 : ℂ))).comp_hasFDerivAt s
      (gl2Stat_hasFDerivAt_neg_s1 s)
    change fderiv ℝ (fun t : Worldsheet ↦
        (gl2StatU0 + matrixSingleRCLM 0 1 (-(t 0 : ℂ) * Complex.exp (-(t 1 : ℂ))) :
          Matrix (Fin 2) (Fin 2) ℂ) 0 1) s
        worldsheetEta = matrixSingleRCLM 0 1 (-Complex.exp (-(s 1 : ℂ))) 0 1
    rw [hfn]
    erw [(hf0.mul hf1).fderiv]
    simp [worldsheetEta_apply, matrixSingleRCLM_apply]
  · simp [gl2StatU0, matrixSingleRCLM_apply]
  · simp [gl2StatU0, matrixSingleRCLM_apply]

private lemma gl2Stat_partialXi_dressedV (s : Worldsheet) :
    partialXi (fun t ↦ dressedV (fun _ : Fin 1 ↦ gl2StatV0) (fun _ ↦ gl2StatPsi t) 0) s =
      matrixSingleRCLM 0 1 (-Complex.exp (-(s 1 : ℂ))) := by
  have heq : (fun t ↦ dressedV (fun _ : Fin 1 ↦ gl2StatV0) (fun _ ↦ gl2StatPsi t) 0) =
      fun t : Worldsheet ↦ matrixSingleRCLM (N := 2) 0 1 (Complex.exp (-(t 1 : ℂ))) :=
    funext gl2Stat_dressedV
  have hd_sc : DifferentiableAt ℝ (fun t : Worldsheet ↦ Complex.exp (-(t 1 : ℂ))) s :=
    Complex.differentiableAt_exp.comp s ((Complex.ofRealCLM.differentiableAt.comp s
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt).neg)
  have hd : DifferentiableAt ℝ
      (fun t : Worldsheet ↦ matrixSingleRCLM (N := 2) 0 1 (Complex.exp (-(t 1 : ℂ)))) s :=
    (matrixSingleRCLM 0 1).differentiableAt.comp s hd_sc
  rw [heq]
  ext i j
  rw [(congrFun (congrFun (partialXi_def (F := Matrix (Fin 2) (Fin 2) ℂ)
    (fun t : Worldsheet ↦ matrixSingleRCLM (N := 2) 0 1 (Complex.exp (-(t 1 : ℂ)))) s) i) j).trans
    (fderiv_matrix_entry_apply hd i j worldsheetXi).symm]
  fin_cases i <;> fin_cases j
  · simp [matrixSingleRCLM_apply]
  · have hfn : (fun t : Worldsheet ↦
        matrixSingleRCLM (N := 2) 0 1 (Complex.exp (-(t 1 : ℂ))) 0 1) =
        fun t : Worldsheet ↦ Complex.exp (-(t 1 : ℂ)) := by
      ext t; simp [matrixSingleRCLM_apply]
    change fderiv ℝ
        (fun t : Worldsheet ↦ matrixSingleRCLM (N := 2) 0 1 (Complex.exp (-(t 1 : ℂ))) 0 1) s
        worldsheetXi = matrixSingleRCLM (N := 2) 0 1 (-Complex.exp (-(s 1 : ℂ))) 0 1
    rw [hfn, gl2Stat_fderiv_exp_neg_s1_xi]
    simp [matrixSingleRCLM_apply]
  · simp [matrixSingleRCLM_apply]
  · simp [matrixSingleRCLM_apply]

private def gl2StatConn : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  connOfComponents
    (fun p ↦ laxEta 0 (fun _ : Fin 1 ↦ (-1 : ℂ))
      (fun n ↦ dressedV (fun _ : Fin 1 ↦ gl2StatV0) (fun _ ↦ gl2StatPsi (gl2StatProjWS p)) n) 1)
    (fun p ↦ laxXi 0 (fun _ : Fin 1 ↦ (1 : ℂ))
      (fun m ↦ dressedU (fun _ : Fin 1 ↦ gl2StatU0) (fun _ ↦ gl2StatPhi (gl2StatProjWS p)) m) (-1))
    0

private lemma gl2StatConn_eta (s : Worldsheet) :
    gl2StatConn (defectEmbed 1 s) ![Pi.single ηIdx 1] =
      laxEta 0 (fun _ : Fin 1 ↦ (-1 : ℂ))
        (fun n ↦ dressedV (fun _ : Fin 1 ↦ gl2StatV0) (fun _ ↦ gl2StatPsi s) n) 1 := by
  simp [gl2StatConn, connOfComponents_apply, gl2StatProjWS_defectEmbed, ηIdx_def, ξIdx_def,
    xIdx_def, yIdx_def]

private lemma gl2StatConn_xi (s : Worldsheet) :
    gl2StatConn (defectEmbed (-1) s) ![Pi.single ξIdx 1] =
      laxXi 0 (fun _ : Fin 1 ↦ (1 : ℂ))
        (fun m ↦ dressedU (fun _ : Fin 1 ↦ gl2StatU0) (fun _ ↦ gl2StatPhi s) m) (-1) := by
  simp [gl2StatConn, connOfComponents_apply, gl2StatProjWS_defectEmbed, ηIdx_def, ξIdx_def,
    xIdx_def, yIdx_def]

private lemma gl2Stat_defectFormU_zero (s : Worldsheet) :
    defectFormU 1 gl2StatU0 gl2StatConn gl2StatPhi s worldsheetBasis = 0 := by
  rw [defectFormU_worldsheetBasis_eq, gl2StatConn_eta, gl2Stat_partialEta_phi, laxEta_def]
  simp only [Fin.sum_univ_one]
  rw [gl2Stat_dressedV]
  simp [gl2StatPhi, gl2StatU0, matrixSingleRCLM_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fin.sum_univ_two]

private lemma gl2Stat_partialXi_psi_10 (s : Worldsheet) :
    partialXi (fun t ↦ (gl2StatPsi t).1) s 1 0 = 0 := by
  have hd : DifferentiableAt ℝ (fun t ↦ (gl2StatPsi t).1) s :=
    (contDiff_gl2StatPsi_val.differentiable two_ne_zero) s
  rw [(congrFun (congrFun (partialXi_def (F := Matrix (Fin 2) (Fin 2) ℂ)
    (fun t ↦ (gl2StatPsi t).1) s) 1) 0).trans
    (fderiv_matrix_entry_apply hd 1 0 worldsheetXi).symm]
  have hfn : (fun t : Worldsheet ↦ (gl2StatPsi t).1 1 0) = 0 := by
    ext t; simp [gl2StatPsi, matrixSingleRCLM_apply]
  rw [hfn]
  simp

private lemma gl2Stat_defectFormV_zero (s : Worldsheet) :
    defectFormV (-1) gl2StatV0 gl2StatConn gl2StatPsi s worldsheetBasis = 0 := by
  rw [defectFormV_worldsheetBasis_eq, gl2StatConn_xi, laxXi_def]
  simp only [Fin.sum_univ_one]
  rw [gl2Stat_dressedU]
  simp only [gl2StatV0, gl2StatU0, matrixSingleRCLM_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [gl2Stat_partialXi_psi_10]
  simp [gl2StatPsi, matrixSingleRCLM_apply]

private lemma gl2Stat_zmResU_zero (s : Worldsheet) :
    zmResU 0 (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ (-1 : ℂ))
      (fun k ↦ dressedU (fun _ : Fin 1 ↦ gl2StatU0) (fun _ ↦ gl2StatPhi s) k)
      (fun k ↦ dressedV (fun _ : Fin 1 ↦ gl2StatV0) (fun _ ↦ gl2StatPsi s) k)
      (fun k ↦ partialEta (fun t ↦ dressedU (fun _ : Fin 1 ↦ gl2StatU0) (fun _ ↦ gl2StatPhi t) k) s)
      0 = 0 := by
  ext i j
  rw [zmResU_def]
  simp only [Fin.sum_univ_one]
  rw [gl2Stat_partialEta_dressedU s, gl2Stat_dressedU s, gl2Stat_dressedV s]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, gl2StatU0, matrixSingleRCLM_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp
  ring

private lemma gl2Stat_zmResV_zero (s : Worldsheet) :
    zmResV 0 (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ (-1 : ℂ))
      (fun k ↦ dressedU (fun _ : Fin 1 ↦ gl2StatU0) (fun _ ↦ gl2StatPhi s) k)
      (fun k ↦ dressedV (fun _ : Fin 1 ↦ gl2StatV0) (fun _ ↦ gl2StatPsi s) k)
      (fun k ↦ partialXi (fun t ↦ dressedV (fun _ : Fin 1 ↦ gl2StatV0) (fun _ ↦ gl2StatPsi t) k) s)
      0 = 0 := by
  ext i j
  rw [zmResV_def]
  simp only [Fin.sum_univ_one]
  rw [gl2Stat_partialXi_dressedV s, gl2Stat_dressedU s, gl2Stat_dressedV s]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, gl2StatU0, matrixSingleRCLM_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp
  ring

private lemma gl2Stat_noncomm (s : Worldsheet) :
    dressedU (fun _ : Fin 1 ↦ gl2StatU0) (fun _ ↦ gl2StatPhi s) 0 *
      dressedV (fun _ : Fin 1 ↦ gl2StatV0) (fun _ ↦ gl2StatPsi s) 0 ≠
    dressedV (fun _ : Fin 1 ↦ gl2StatV0) (fun _ ↦ gl2StatPsi s) 0 *
      dressedU (fun _ : Fin 1 ↦ gl2StatU0) (fun _ ↦ gl2StatPhi s) 0 := by
  intro hcomm
  have h01 := congrFun (congrFun hcomm 0) 1
  rw [gl2Stat_dressedU s, gl2Stat_dressedV s] at h01
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single_apply,
    gl2StatU0, matrixSingleRCLM_apply, smul_eq_mul] at h01
  norm_num at h01
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hexp : Complex.exp (-(s 1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  apply mul_ne_zero htwo hexp
  calc (2 : ℂ) * Complex.exp (-(s 1 : ℂ))
      = Complex.exp (-(s 1 : ℂ)) - -Complex.exp (-(s 1 : ℂ)) := by ring
    _ = 0 := sub_eq_zero.mpr h01

/-- **Non-degenerate $GL_2(\mathbb{C})$ stationary defect witness**:
for $N = 2$, $N_1 = N_2 = 1$, distinct poles $a_0 = 1 \neq -1 = b_0$, vanishing flat background
$(U_0, V_0) = (0, 0)$, orbit representatives $U_0^{(0)} = \mathrm{diag}(1, -1)$ and
$V_0^{(0)} = E_{01}$, smooth group fields
$$\phi_0(\eta, \xi) = \begin{pmatrix} 1 & \frac{1}{2}\eta e^{-\xi} \\ 0 & 1 \end{pmatrix}, \qquad
  \psi_0(\eta, \xi) = \begin{pmatrix} e^{-\xi/2} & 0 \\ 0 & e^{\xi/2} \end{pmatrix},$$
and the spacetime connection $A = \mathcal{L}_\eta(a_0)\,d\eta + \mathcal{L}_\xi(b_0)\,d\xi$,
all hypotheses of `defectStationarity_iff_spectralZeroCurvature` hold simultaneously on
$\Sigma = \mathbb{R}^2$, the dressed residues do not commute ($[U_0(s), V_0(s)] = 2e^{-\xi} E_{01}
\neq 0$), and `DefectStationary` holds. -/
theorem exists_nontrivial_gl2_defectStationary :
    ∃ (a_pts : Fin 1 → ℂ) (b_pts : Fin 1 → ℂ)
      (U₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) (V₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (U₀_bg V₀_bg : Worldsheet → Matrix (Fin 2) (Fin 2) ℂ)
      (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
      (φ : Fin 1 → Worldsheet → Matrix.GeneralLinearGroup (Fin 2) ℂ)
      (ψ : Fin 1 → Worldsheet → Matrix.GeneralLinearGroup (Fin 2) ℂ),
      Function.Injective a_pts ∧ Function.Injective b_pts ∧
      (∀ m n, a_pts m ≠ b_pts n) ∧
      Continuous U₀_bg ∧ Continuous V₀_bg ∧
      (∀ s : Worldsheet,
        partialEta U₀_bg s - partialXi V₀_bg s + (U₀_bg s * V₀_bg s - V₀_bg s * U₀_bg s) = 0) ∧
      (∀ m, ContDiff ℝ 2 (fun s ↦ (φ m s).1)) ∧
      (∀ m, ContDiff ℝ 1 (fun s ↦ (φ m s)⁻¹.1)) ∧
      (∀ n, ContDiff ℝ 2 (fun s ↦ (ψ n s).1)) ∧
      (∀ n, ContDiff ℝ 1 (fun s ↦ (ψ n s)⁻¹.1)) ∧
      (∀ m : Fin 1,
        Integrable (fun s ↦ defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis)) ∧
      (∀ n : Fin 1,
        Integrable (fun s ↦ defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis)) ∧
      (∀ m s, A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] =
        laxEta (V₀_bg s) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n) (a_pts m)) ∧
      (∀ n s, A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] =
        laxXi (U₀_bg s) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) (b_pts n)) ∧
      (∀ s : Worldsheet,
        dressedU U₀ (fun k ↦ φ k s) 0 * dressedV V₀ (fun k ↦ ψ k s) 0 ≠
        dressedV V₀ (fun k ↦ ψ k s) 0 * dressedU U₀ (fun k ↦ φ k s) 0) ∧
      DefectStationary a_pts b_pts U₀ V₀ A φ ψ := by
  let a_pts : Fin 1 → ℂ := fun _ ↦ 1
  let b_pts : Fin 1 → ℂ := fun _ ↦ -1
  let U₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ gl2StatU0
  let V₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ gl2StatV0
  let U₀_bg : Worldsheet → Matrix (Fin 2) (Fin 2) ℂ := 0
  let V₀_bg : Worldsheet → Matrix (Fin 2) (Fin 2) ℂ := 0
  let φ : Fin 1 → Worldsheet → Matrix.GeneralLinearGroup (Fin 2) ℂ := fun _ s ↦ gl2StatPhi s
  let ψ : Fin 1 → Worldsheet → Matrix.GeneralLinearGroup (Fin 2) ℂ := fun _ s ↦ gl2StatPsi s
  have hφ : ∀ m, ContDiff ℝ 2 (fun s ↦ (φ m s).1) := fun m ↦ by
    fin_cases m; exact contDiff_gl2StatPhi_val
  have hφinv : ∀ m, ContDiff ℝ 1 (fun s ↦ (φ m s)⁻¹.1) := fun m ↦ by
    fin_cases m; exact contDiff_gl2StatPhi_inv.of_le one_le_two
  have hψ : ∀ n, ContDiff ℝ 2 (fun s ↦ (ψ n s).1) := fun n ↦ by
    fin_cases n; exact contDiff_gl2StatPsi_val
  have hψinv : ∀ n, ContDiff ℝ 1 (fun s ↦ (ψ n s)⁻¹.1) := fun n ↦ by
    fin_cases n; exact contDiff_gl2StatPsi_inv.of_le one_le_two
  have hintU : ∀ m : Fin 1,
      Integrable (fun s ↦ defectFormU (a_pts m) (U₀ m) gl2StatConn (φ m) s worldsheetBasis) :=
    fun m ↦ by
      fin_cases m
      have h0 : (fun s ↦ defectFormU 1 gl2StatU0 gl2StatConn gl2StatPhi s worldsheetBasis) = 0 :=
        funext gl2Stat_defectFormU_zero
      simpa only [a_pts, U₀, φ, h0] using (integrable_zero Worldsheet ℂ volume)
  have hintV : ∀ n : Fin 1,
      Integrable (fun s ↦ defectFormV (b_pts n) (V₀ n) gl2StatConn (ψ n) s worldsheetBasis) :=
    fun n ↦ by
      fin_cases n
      have h0 : (fun s ↦ defectFormV (-1) gl2StatV0 gl2StatConn gl2StatPsi s worldsheetBasis) = 0 :=
        funext gl2Stat_defectFormV_zero
      simpa only [b_pts, V₀, ψ, h0] using (integrable_zero Worldsheet ℂ volume)
  have hA_eta : ∀ m s, gl2StatConn (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] =
      laxEta (V₀_bg s) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n) (a_pts m) :=
    fun m s ↦ by fin_cases m; exact gl2StatConn_eta s
  have hA_xi : ∀ n s, gl2StatConn (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] =
      laxXi (U₀_bg s) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) (b_pts n) :=
    fun n s ↦ by fin_cases n; exact gl2StatConn_xi s
  refine ⟨a_pts, b_pts, U₀, V₀, U₀_bg, V₀_bg, gl2StatConn, φ, ψ,
    fun i j _ ↦ Subsingleton.elim i j,
    fun i j _ ↦ Subsingleton.elim i j,
    fun m n ↦ by fin_cases m; fin_cases n; simp [a_pts, b_pts]; norm_num,
    continuous_zero, continuous_zero,
    fun s ↦ by simp [U₀_bg, V₀_bg, partialEta_def, partialXi_def],
    hφ, hφinv, hψ, hψinv, hintU, hintV, hA_eta, hA_xi, gl2Stat_noncomm, ?_⟩
  exact (defectStationarity_iff_zmRes continuous_zero continuous_zero hφ hφinv hψ hψinv
    hintU hintV hA_eta hA_xi).mpr fun s ↦
      ⟨fun m ↦ by fin_cases m; exact gl2Stat_zmResU_zero s,
       fun n ↦ by fin_cases n; exact gl2Stat_zmResV_zero s⟩

end DefectEquationsOfMotion

end Papers.arxiv_2012_04431

end
