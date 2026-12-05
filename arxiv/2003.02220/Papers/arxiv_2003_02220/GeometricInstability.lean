module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart J. Thomson, Matthew Durey, Rodolfo
   R. Rosales, "Collective vibrations of a hydrodynamic active lattice", arXiv:2003.02220 (v1),
   https://arxiv.org/abs/2003.02220, DOI: https://doi.org/10.1098/rspa.2020.0155. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2003_02220.Model

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Geometric Instability, Low-Memory Gradient Flow, and Circulant Hessian

This module formalizes Subsection 3.1 (*Geometric instability*) and analytical DCT bounds from
Section 5 (*Control of stability*) of Thomson, Durey, and Rosales (`arXiv:2003.02220v1`).

## Main declarations

- `Papers.arxiv_2003_02220.dispersionCubicVal`: cubic dispersion polynomial value
  $P(M, \lambda) = M\lambda^3 + (M + 1)\lambda^2 + (c_0 M^2 + 1)\lambda + M(c_0 - c_k)$ (Eq. (14)).
- `Papers.arxiv_2003_02220.exists_pos_root_of_dctCoeff_gt`: unconditional existence of an
  unstable positive real eigenvalue $\lambda > 0$ for every memory parameter $M > 0$ whenever
  $c_k > c_0$.
- `Papers.arxiv_2003_02220.shortMemory_root_asymptotics` and
  `Papers.arxiv_2003_02220.shortMemory_pos_root_of_lt`: short-memory ($M \ll 1$) three-root
  asymptotic expansion $\lambda_1 = -1 + O(M)$, $\lambda_2 = -1/M + O(1)$, and
  $\lambda_3 = (c_k - c_0)M + O(M^2)$ (Eq. (15)).
- `Papers.arxiv_2003_02220.IsOverdampedGradientFlow`,
  `Papers.arxiv_2003_02220.meanWaveHeight`, and
  `Papers.arxiv_2003_02220.meanWaveHeight_hasDerivAt`: overdamped low-memory gradient system
  Eq. (16) and monotonic dissipation $\mathrm{d}\mathscr{H}/\mathrm{d}\tau \le 0$
  (Eqs. (17a)–(17b)).
- `Papers.arxiv_2003_02220.couplingCirculantMatrix`,
  `Papers.arxiv_2003_02220.couplingCirculantMatrix_isSymm`,
  `Papers.arxiv_2003_02220.meanWaveHeight_second_variation`,
  `Papers.arxiv_2003_02220.couplingCirculantMatrix_mulVec_fourier`,
  `Papers.arxiv_2003_02220.stabilityMatrix_mulVec_cos_sin`, and
  `Papers.arxiv_2003_02220.exists_quadForm_neg_iff_exists_dctCoeff_gt`: second variation of
  $\mathscr{H}$ around the equispaced lattice, Fourier/trigonometric diagonalisation of
  $c_0\bm{I} - \bm{A}$, and equivalence between indefinite second variation and
  $\exists k_*, c_{k_*} > c_0$.

## Source correspondence

- `hopf.tex`, Section 3 and Subsection 3.1, Eqs. (14), (15), (16), and (17a)–(17b).
- `hopf.tex`, Section 5, separation scaling $\delta = 2\pi r_0 / N$ and discrete cosine transform
  bounds for $c_k$ and $c_{\overline{N}}$.
-/

public section

namespace Papers.arxiv_2003_02220

open Real Complex Matrix

/-! ### Dispersion cubic and unconditional geometric instability -/

/-- Dispersion cubic polynomial value
$P(M, \lambda) = M\lambda^3 + (M + 1)\lambda^2 + (c_0 M^2 + 1)\lambda + M(c_0 - c_k)$
(Eq. (14)). -/
def dispersionCubicVal (c₀ ck M lam : ℝ) : ℝ :=
  M * lam ^ 3 + (M + 1) * lam ^ 2 + (c₀ * M ^ 2 + 1) * lam + M * (c₀ - ck)

theorem dispersionCubicVal_def (c₀ ck M lam : ℝ) :
    dispersionCubicVal c₀ ck M lam =
      M * lam ^ 3 + (M + 1) * lam ^ 2 + (c₀ * M ^ 2 + 1) * lam + M * (c₀ - ck) := by
  unfold dispersionCubicVal; rfl

/-- Equivalence between `dispersionCubicVal c₀ ck M lam = 0` and the rational dispersion equation
$\lambda^2 + \lambda + c_0 M - c_k / (\lambda + 1/M) = 0$ for $M > 0$ and $\lambda > 0$. -/
theorem dispersionCubicVal_eq_zero_iff_rational {c₀ ck M lam : ℝ} (hM : 0 < M) (hlam : 0 < lam) :
    dispersionCubicVal c₀ ck M lam = 0 ↔
      lam ^ 2 + lam + c₀ * M - ck / (lam + 1 / M) = 0 := by
  have hM0 : M ≠ 0 := hM.ne'
  have hden : lam + 1 / M ≠ 0 := by positivity
  have hMlam : M * lam + 1 ≠ 0 := by positivity
  have hid :
      lam ^ 2 + lam + c₀ * M - ck / (lam + 1 / M) =
        dispersionCubicVal c₀ ck M lam / (M * lam + 1) := by
    unfold dispersionCubicVal; field_simp [hM0, hden, hMlam]; ring
  rw [hid, div_eq_zero_iff]
  exact ⟨Or.inl, fun h ↦ h.resolve_right hMlam⟩

/-- Existence of a strictly positive real root of `dispersionCubicVal c₀ ck M` whenever $c_0 < ck$
and $M > 0$. -/
theorem exists_pos_root_of_lt {c₀ ck M : ℝ} (hck : c₀ < ck) (hM : 0 < M) :
    ∃ lam > 0, dispersionCubicVal c₀ ck M lam = 0 := by
  have hcont : Continuous (fun lam : ℝ ↦ dispersionCubicVal c₀ ck M lam) := by
    unfold dispersionCubicVal; fun_prop
  have hf0 : dispersionCubicVal c₀ ck M 0 < 0 := by
    unfold dispersionCubicVal; nlinarith [sub_neg.mpr hck]
  obtain ⟨B, hB_eq⟩ : ∃ B : ℝ, B = |M + 1| + |c₀ * M ^ 2 + 1| + |M * (c₀ - ck)| + 1 :=
    ⟨_, rfl⟩
  let R : ℝ := max 1 (B / M)
  have hR1 : 1 ≤ R := le_max_left 1 (B / M)
  have hMR : B ≤ M * R := by rw [mul_comm]; exact (div_le_iff₀ hM).mp (le_max_right 1 (B / M))
  have hR_le_sq : R ≤ R ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ R ^ 2 := le_trans hR1 hR_le_sq
  have hMR3 : B * R ^ 2 ≤ M * R ^ 3 := by
    calc B * R ^ 2 ≤ (M * R) * R ^ 2 := mul_le_mul_of_nonneg_right hMR (sq_nonneg R)
      _ = M * R ^ 3 := by ring
  have hfR : 0 < dispersionCubicVal c₀ ck M R := by
    unfold dispersionCubicVal
    have h1 : -|M + 1| * R ^ 2 ≤ (M + 1) * R ^ 2 := by
      nlinarith [neg_abs_le (M + 1), sq_nonneg R]
    have h2 : -|c₀ * M ^ 2 + 1| * R ^ 2 ≤ (c₀ * M ^ 2 + 1) * R := by
      have hb := mul_le_mul_of_nonneg_left hR_le_sq (abs_nonneg (c₀ * M ^ 2 + 1))
      nlinarith [neg_abs_le (c₀ * M ^ 2 + 1)]
    have h3 : -|M * (c₀ - ck)| * R ^ 2 ≤ M * (c₀ - ck) := by
      have hb := mul_le_mul_of_nonneg_left h1_le_sq (abs_nonneg (M * (c₀ - ck)))
      linarith [neg_abs_le (M * (c₀ - ck))]
    rw [hB_eq] at hMR3; linarith
  obtain ⟨lam, hlam_mem, hlam_root⟩ :=
    intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R) hcont.continuousOn
      ⟨le_of_lt hf0, le_of_lt hfR⟩
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0] at hlam_root; linarith
  exact ⟨lam, lt_of_le_of_ne hlam_mem.1 (Ne.symm hlam_ne), hlam_root⟩

/-- Unconditional geometric instability (Section 3.1): if $c_0 < c_k$, then for every
memory parameter $M > 0$ there exists a strictly positive real root $\lambda > 0$ solving both
$P(M, \lambda) = 0$ and $\lambda^2 + \lambda + c_0 M - c_k / (\lambda + 1/M) = 0$. -/
theorem exists_pos_root_of_dctCoeff_gt {H : ℝ → ℝ} {Λ : ℝ} {N k : ℕ}
    (hck : dctCoeff H Λ N 0 < dctCoeff H Λ N k) {M : ℝ} (hM : 0 < M) :
    ∃ lam > 0,
      dispersionCubicVal (dctCoeff H Λ N 0) (dctCoeff H Λ N k) M lam = 0 ∧
      lam ^ 2 + lam + dctCoeff H Λ N 0 * M - dctCoeff H Λ N k / (lam + 1 / M) = 0 := by
  obtain ⟨lam, hlam, hpoly⟩ := exists_pos_root_of_lt hck hM
  exact ⟨lam, hlam, hpoly, (dispersionCubicVal_eq_zero_iff_rational hM hlam).mp hpoly⟩

/-! ### Short-memory ($M \ll 1$) root asymptotics -/

private lemma exists_root_branch_one (c₀ ck : ℝ) :
    ∃ M₁ > 0, ∃ C₁ > 0, ∀ {M : ℝ}, 0 < M → M < M₁ →
      ∃ lam₁ : ℝ, dispersionCubicVal c₀ ck M lam₁ = 0 ∧ |lam₁ - (-1)| ≤ C₁ * M := by
  let K : ℝ := |c₀ - ck| + 2 * |c₀| + 5
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg (c₀ - ck), abs_nonneg c₀]
  have hrem : ∀ {M u : ℝ}, 0 < M → M < 1 → |u| ≤ 1 / 4 →
      |(c₀ - ck - c₀ * M) + (1 + c₀ * M) * u - 2 * u ^ 2 + u ^ 3| ≤ K - 1 := by
    intro M u hMpos hM1 hu
    have hu1 : |u| ≤ 1 := by linarith
    have hu2 : |u ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu1
    have hu3 : |u ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu1
    have hcm : |c₀ * M| ≤ |c₀| := by
      rw [abs_mul, abs_of_pos hMpos]; nlinarith [abs_nonneg c₀]
    have h1 : |c₀ - ck - c₀ * M| ≤ |c₀ - ck| + |c₀| := by
      linarith [abs_sub (c₀ - ck) (c₀ * M)]
    have h2 : |(1 + c₀ * M) * u| ≤ 1 + |c₀| := by
      have ha : |1 + c₀ * M| ≤ 1 + |c₀| := by
        have ht := abs_add_le (1 : ℝ) (c₀ * M)
        rw [abs_one] at ht; linarith
      rw [abs_mul]; simpa using mul_le_mul ha hu1 (abs_nonneg u) (by positivity)
    have h2u : |2 * u ^ 2| = 2 * |u ^ 2| := by rw [abs_mul, abs_of_pos zero_lt_two]
    have ht1 := abs_add_le ((c₀ - ck - c₀ * M) + (1 + c₀ * M) * u - 2 * u ^ 2) (u ^ 3)
    have ht2 := abs_sub ((c₀ - ck - c₀ * M) + (1 + c₀ * M) * u) (2 * u ^ 2)
    have ht3 := abs_add_le (c₀ - ck - c₀ * M) ((1 + c₀ * M) * u)
    dsimp [K]; linarith
  refine ⟨min 1 (1 / (4 * (2 * K + 1))), lt_min zero_lt_one (by positivity),
    2 * K, by linarith, fun {M} hMpos hMlt ↦ ?_⟩
  have hM1 : M < 1 := lt_of_lt_of_le hMlt (min_le_left _ _)
  have hu_le : 2 * K * M ≤ 1 / 4 := by
    have hM4 : M < 1 / (4 * (2 * K + 1)) := lt_of_lt_of_le hMlt (min_le_right _ _)
    have h1 : (2 * K + 1) * M ≤ 1 / 4 := by rw [lt_div_iff₀ (by positivity)] at hM4; linarith
    nlinarith
  have hshift : ∀ u : ℝ, dispersionCubicVal c₀ ck M (-1 + u) =
      -u * (1 - u) + M * ((c₀ - ck - c₀ * M) + (1 + c₀ * M) * u - 2 * u ^ 2 + u ^ 3) := by
    intro u; unfold dispersionCubicVal; ring
  have hf_left : 0 < dispersionCubicVal c₀ ck M (-1 - 2 * K * M) := by
    have heq : -1 - 2 * K * M = -1 + -(2 * K * M) := by ring
    rw [heq, hshift]
    have hneg_abs : |-(2 * K * M)| ≤ 1 / 4 := by
      rw [abs_neg, abs_of_pos (by positivity)]; exact hu_le
    have hr := hrem hMpos hM1 hneg_abs
    have hb := neg_abs_le
      ((c₀ - ck - c₀ * M) + (1 + c₀ * M) * -(2 * K * M) - 2 * (-(2 * K * M)) ^ 2 +
        (-(2 * K * M)) ^ 3)
    have hrem_mul : M * (-K + 1) ≤ M * ((c₀ - ck - c₀ * M) + (1 + c₀ * M) * -(2 * K * M) -
        2 * (-(2 * K * M)) ^ 2 + (-(2 * K * M)) ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hMpos.le
    have hmain : 2 * K * M ≤ 2 * K * M * (1 + 2 * K * M) := by
      have hKM_nn : 0 ≤ K * M := by positivity
      nlinarith
    have hneg : -(-(2 * K * M)) * (1 - -(2 * K * M)) = 2 * K * M * (1 + 2 * K * M) := by ring
    have hKM_pos : 0 < K * M := by positivity
    linarith [hneg, hmain, hrem_mul, hKM_pos]
  have hf_right : dispersionCubicVal c₀ ck M (-1 + 2 * K * M) < 0 := by
    rw [hshift]
    have hu_abs : |2 * K * M| ≤ 1 / 4 := by rw [abs_of_pos (by positivity)]; exact hu_le
    have hr := hrem hMpos hM1 hu_abs
    have hb := le_abs_self
      ((c₀ - ck - c₀ * M) + (1 + c₀ * M) * (2 * K * M) - 2 * (2 * K * M) ^ 2 +
        (2 * K * M) ^ 3)
    have hrem_mul : M * ((c₀ - ck - c₀ * M) + (1 + c₀ * M) * (2 * K * M) -
        2 * (2 * K * M) ^ 2 + (2 * K * M) ^ 3) ≤ M * (K - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hMpos.le
    have hmain : -(2 * K * M) * (1 - 2 * K * M) ≤ -(3 / 2 : ℝ) * K * M := by
      have hKM_nn : 0 ≤ K * M := by positivity
      nlinarith
    have hKM_pos : 0 < K * M := by positivity
    linarith
  have hcont : Continuous (fun lam : ℝ ↦ dispersionCubicVal c₀ ck M lam) := by
    unfold dispersionCubicVal; fun_prop
  have hKM_nn : 0 ≤ K * M := by positivity
  obtain ⟨lam₁, hmem, hroot⟩ :=
    intermediate_value_Icc' (by linarith : -1 - 2 * K * M ≤ -1 + 2 * K * M) hcont.continuousOn
      ⟨le_of_lt hf_right, le_of_lt hf_left⟩
  exact ⟨lam₁, hroot, abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩⟩

private lemma exists_root_branch_two (c₀ ck : ℝ) :
    ∃ M₂ > 0, ∃ C₂ > 0, ∀ {M : ℝ}, 0 < M → M < M₂ →
      ∃ lam₂ : ℝ, dispersionCubicVal c₀ ck M lam₂ = 0 ∧ |M * lam₂ - (-1)| ≤ C₂ * M := by
  let K : ℝ := |ck| + |c₀| + 3
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg ck, abs_nonneg c₀]
  have hrem : ∀ {M v : ℝ}, 0 < M → M < 1 → |v| ≤ 1 / 4 →
      |-ck * M ^ 2 + (-1 + c₀ * M ^ 2) * v + v ^ 2| ≤ K - 1 := by
    intro M v hMpos hM1 hv
    have hv1 : |v| ≤ 1 := by linarith
    have hv2 : |v ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg v) hv1
    have hM2 : M ^ 2 ≤ 1 := by nlinarith
    have h1 : |-ck * M ^ 2| ≤ |ck| := by
      rw [abs_mul, abs_neg, abs_pow, abs_of_pos hMpos]; nlinarith [abs_nonneg ck]
    have h2 : |(-1 + c₀ * M ^ 2) * v| ≤ 1 + |c₀| := by
      have ha : |-1 + c₀ * M ^ 2| ≤ 1 + |c₀| := by
        have hm : |c₀ * M ^ 2| ≤ |c₀| := by
          rw [abs_mul, abs_pow, abs_of_pos hMpos]; nlinarith [abs_nonneg c₀]
        have ht := abs_add_le (-1 : ℝ) (c₀ * M ^ 2)
        rw [abs_neg, abs_one] at ht; linarith
      rw [abs_mul]; simpa using mul_le_mul ha hv1 (abs_nonneg v) (by positivity)
    have ht1 := abs_add_le (-ck * M ^ 2 + (-1 + c₀ * M ^ 2) * v) (v ^ 2)
    have ht2 := abs_add_le (-ck * M ^ 2) ((-1 + c₀ * M ^ 2) * v)
    dsimp [K]; linarith
  refine ⟨min 1 (1 / (4 * (2 * K + 1))), lt_min zero_lt_one (by positivity),
    2 * K, by linarith, fun {M} hMpos hMlt ↦ ?_⟩
  have hM0 : M ≠ 0 := hMpos.ne'
  have hM1 : M < 1 := lt_of_lt_of_le hMlt (min_le_left _ _)
  have hv_le : 2 * K * M ≤ 1 / 4 := by
    have hM4 : M < 1 / (4 * (2 * K + 1)) := lt_of_lt_of_le hMlt (min_le_right _ _)
    have h1 : (2 * K + 1) * M ≤ 1 / 4 := by rw [lt_div_iff₀ (by positivity)] at hM4; linarith
    nlinarith
  have hresc : ∀ v : ℝ, M ^ 2 * dispersionCubicVal c₀ ck M ((-1 + v) / M) =
      v * (1 - v) ^ 2 + M * (-ck * M ^ 2 + (-1 + c₀ * M ^ 2) * v + v ^ 2) := by
    intro v; unfold dispersionCubicVal; field_simp [hM0]; ring
  let Q : ℝ → ℝ := fun y ↦ M ^ 2 * dispersionCubicVal c₀ ck M (y / M)
  have hQ_left : Q (-1 - 2 * K * M) < 0 := by
    dsimp [Q]
    have heq : -1 - 2 * K * M = -1 + -(2 * K * M) := by ring
    rw [heq, hresc]
    have hneg_abs : |-(2 * K * M)| ≤ 1 / 4 := by
      rw [abs_neg, abs_of_pos (by positivity)]; exact hv_le
    have hr := hrem hMpos hM1 hneg_abs
    have hb := le_abs_self
      (-ck * M ^ 2 + (-1 + c₀ * M ^ 2) * -(2 * K * M) + (-(2 * K * M)) ^ 2)
    have hrem_mul : M * (-ck * M ^ 2 + (-1 + c₀ * M ^ 2) * -(2 * K * M) +
        (-(2 * K * M)) ^ 2) ≤ M * (K - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hMpos.le
    have hmain : -(2 * K * M) * (1 - -(2 * K * M)) ^ 2 ≤ -(2 * K * M) := by
      have hKM_nn : 0 ≤ 2 * K * M := by positivity
      have hsq : 1 ≤ (1 + 2 * K * M) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsq hKM_nn
      linarith [show -(2 * K * M) * (1 - -(2 * K * M)) ^ 2 = -(2 * K * M * (1 + 2 * K * M) ^ 2)
        by ring]
    have hKM_pos : 0 < K * M := by positivity
    linarith
  have hQ_right : 0 < Q (-1 + 2 * K * M) := by
    dsimp [Q]; rw [hresc]
    have hv_abs : |2 * K * M| ≤ 1 / 4 := by rw [abs_of_pos (by positivity)]; exact hv_le
    have hr := hrem hMpos hM1 hv_abs
    have hb := neg_abs_le (-ck * M ^ 2 + (-1 + c₀ * M ^ 2) * (2 * K * M) + (2 * K * M) ^ 2)
    have hrem_mul : M * (-K + 1) ≤ M * (-ck * M ^ 2 + (-1 + c₀ * M ^ 2) * (2 * K * M) +
        (2 * K * M) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hMpos.le
    have hmain : (9 / 8 : ℝ) * K * M ≤ 2 * K * M * (1 - 2 * K * M) ^ 2 := by
      have hsq : (9 / 16 : ℝ) ≤ (1 - 2 * K * M) ^ 2 := by nlinarith
      have hKM_nn : 0 ≤ 2 * K * M := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsq hKM_nn]
    have hKM_pos : 0 < K * M := by positivity
    linarith
  have hcont : Continuous Q := by dsimp [Q, dispersionCubicVal]; fun_prop
  have hKM_nn : 0 ≤ K * M := by positivity
  obtain ⟨y₂, hmem, hroot⟩ :=
    intermediate_value_Icc (by linarith : -1 - 2 * K * M ≤ -1 + 2 * K * M) hcont.continuousOn
      ⟨le_of_lt hQ_left, le_of_lt hQ_right⟩
  refine ⟨y₂ / M, (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero 2 hM0), ?_⟩
  rw [mul_div_cancel₀ _ hM0]
  exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma exists_root_branch_three (c₀ ck : ℝ) :
    ∃ M₃ > 0, ∃ C₃ > 0, ∀ {M : ℝ}, 0 < M → M < M₃ →
      ∃ lam₃ : ℝ, dispersionCubicVal c₀ ck M lam₃ = 0 ∧ |lam₃ - (ck - c₀) * M| ≤ C₃ * M ^ 2 := by
  let B : ℝ := |ck - c₀| + 1
  let K : ℝ := 2 * B ^ 2 + |c₀| * B + B ^ 3 + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have h1 : 0 ≤ 2 * B ^ 2 := by positivity
    have h2 : 0 ≤ |c₀| * B := mul_nonneg (abs_nonneg c₀) hB
    have h3 : 0 ≤ B ^ 3 := pow_nonneg hB 3
    linarith
  have hrem : ∀ {M s : ℝ}, 0 < M → M < 1 → |s| ≤ 1 →
      |((ck - c₀) + s) ^ 2 + M * (((ck - c₀) + s) ^ 2 + c₀ * ((ck - c₀) + s)) +
        M ^ 2 * ((ck - c₀) + s) ^ 3| ≤ K - 1 := by
    intro M s hMpos hM1 hs
    have has : |(ck - c₀) + s| ≤ B := by dsimp [B]; linarith [abs_add_le (ck - c₀) s]
    have has2 : |((ck - c₀) + s) ^ 2| ≤ B ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) has 2
    have has3 : |((ck - c₀) + s) ^ 3| ≤ B ^ 3 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) has 3
    have hM2 : M ^ 2 ≤ 1 := by nlinarith
    have h1 : |M * (((ck - c₀) + s) ^ 2 + c₀ * ((ck - c₀) + s))| ≤ B ^ 2 + |c₀| * B := by
      rw [abs_mul, abs_of_pos hMpos]
      have hc : |c₀ * ((ck - c₀) + s)| ≤ |c₀| * B := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left has (abs_nonneg c₀)
      have hsum : |((ck - c₀) + s) ^ 2 + c₀ * ((ck - c₀) + s)| ≤ B ^ 2 + |c₀| * B :=
        le_trans (abs_add_le _ _) (add_le_add has2 hc)
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hM1.le) hsum
    have h2 : |M ^ 2 * ((ck - c₀) + s) ^ 3| ≤ B ^ 3 := by
      rw [abs_mul, abs_pow, abs_of_pos hMpos]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hM2) has3
    have ht1 := abs_add_le
      (((ck - c₀) + s) ^ 2 + M * (((ck - c₀) + s) ^ 2 + c₀ * ((ck - c₀) + s)))
      (M ^ 2 * ((ck - c₀) + s) ^ 3)
    have ht2 := abs_add_le (((ck - c₀) + s) ^ 2)
      (M * (((ck - c₀) + s) ^ 2 + c₀ * ((ck - c₀) + s)))
    dsimp [K]; linarith
  have hKpos : 0 < K := by linarith
  refine ⟨min 1 (1 / (K + 1)), lt_min zero_lt_one (by positivity), K, hKpos, ?_⟩
  intro M hMpos hMlt
  have hM1 : M < 1 := lt_of_lt_of_le hMlt (min_le_left _ _)
  have hs_le : K * M ≤ 1 := by
    have hMK : M < 1 / (K + 1) := lt_of_lt_of_le hMlt (min_le_right _ _)
    have h1 : (K + 1) * M ≤ 1 := by rw [lt_div_iff₀ (by positivity)] at hMK; linarith
    nlinarith
  have hsmall : ∀ s : ℝ, dispersionCubicVal c₀ ck M (((ck - c₀) + s) * M) =
      M * (s + M * (((ck - c₀) + s) ^ 2 + M * (((ck - c₀) + s) ^ 2 +
        c₀ * ((ck - c₀) + s)) + M ^ 2 * ((ck - c₀) + s) ^ 3)) := by
    intro s; unfold dispersionCubicVal; ring
  have hf_left : dispersionCubicVal c₀ ck M (((ck - c₀) + -(K * M)) * M) < 0 := by
    rw [hsmall]
    have hneg_abs : |-(K * M)| ≤ 1 := by rw [abs_neg, abs_of_pos (by positivity)]; exact hs_le
    have hr := hrem hMpos hM1 hneg_abs
    have hb := le_abs_self
      (((ck - c₀) + -(K * M)) ^ 2 + M * (((ck - c₀) + -(K * M)) ^ 2 +
        c₀ * ((ck - c₀) + -(K * M))) + M ^ 2 * ((ck - c₀) + -(K * M)) ^ 3)
    have hsq : 0 < M ^ 2 := sq_pos_of_pos hMpos
    nlinarith
  have hf_right : 0 < dispersionCubicVal c₀ ck M (((ck - c₀) + K * M) * M) := by
    rw [hsmall]
    have hs_abs : |K * M| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact hs_le
    have hr := hrem hMpos hM1 hs_abs
    have hb := neg_abs_le
      (((ck - c₀) + K * M) ^ 2 + M * (((ck - c₀) + K * M) ^ 2 +
        c₀ * ((ck - c₀) + K * M)) + M ^ 2 * ((ck - c₀) + K * M) ^ 3)
    have hsq : 0 < M ^ 2 := sq_pos_of_pos hMpos
    nlinarith
  have hcont : Continuous (fun lam : ℝ ↦ dispersionCubicVal c₀ ck M lam) := by
    unfold dispersionCubicVal; fun_prop
  have hKM_nn : 0 ≤ K * M := by positivity
  obtain ⟨lam₃, hmem, hroot⟩ :=
    intermediate_value_Icc
      (by nlinarith : ((ck - c₀) + -(K * M)) * M ≤ ((ck - c₀) + K * M) * M)
      hcont.continuousOn ⟨le_of_lt hf_left, le_of_lt hf_right⟩
  refine ⟨lam₃, hroot, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : ((ck - c₀) + -(K * M)) * M = (ck - c₀) * M - K * M ^ 2 := by ring
    linarith [hmem.1]
  · have : ((ck - c₀) + K * M) * M = (ck - c₀) * M + K * M ^ 2 := by ring
    linarith [hmem.2]

/-- Short-memory ($M \ll 1$) three-root asymptotic expansion (Eq. (15)): for any
$c_0, c_k \in \mathbb{R}$, there exist $M_0 > 0$ and $C > 0$ such that for every $M \in (0, M_0)$,
$P(M, \lambda) = 0$ admits three distinct real roots
$\lambda_1, \lambda_2, \lambda_3 \in \mathbb{R}$ satisfying $|\lambda_1 - (-1)| \le C M$,
$|M \lambda_2 - (-1)| \le C M$, and $|\lambda_3 - (c_k - c_0) M| \le C M^2$. -/
theorem shortMemory_root_asymptotics (c₀ ck : ℝ) :
    ∃ M₀ > 0, ∃ C > 0, ∀ {M : ℝ}, 0 < M → M < M₀ →
      ∃ lam₁ lam₂ lam₃ : ℝ,
        lam₁ ≠ lam₂ ∧ lam₁ ≠ lam₃ ∧ lam₂ ≠ lam₃ ∧
        dispersionCubicVal c₀ ck M lam₁ = 0 ∧
        dispersionCubicVal c₀ ck M lam₂ = 0 ∧
        dispersionCubicVal c₀ ck M lam₃ = 0 ∧
        |lam₁ - (-1)| ≤ C * M ∧
        |M * lam₂ - (-1)| ≤ C * M ∧
        |lam₃ - (ck - c₀) * M| ≤ C * M ^ 2 := by
  obtain ⟨M₁, hM₁, C₁, hC₁, hb₁⟩ := exists_root_branch_one c₀ ck
  obtain ⟨M₂, hM₂, C₂, hC₂, hb₂⟩ := exists_root_branch_two c₀ ck
  obtain ⟨M₃, hM₃, C₃, hC₃, hb₃⟩ := exists_root_branch_three c₀ ck
  let C : ℝ := max C₁ (max C₂ C₃)
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  let M₀ : ℝ :=
    min (min M₁ (min M₂ M₃))
      (min (1 / 2) (min (1 / (4 * (C + 1))) (1 / (4 * (|ck - c₀| + 1)))))
  have hM₀ : 0 < M₀ :=
    lt_min (lt_min hM₁ (lt_min hM₂ hM₃))
      (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  refine ⟨M₀, hM₀, C, hC, fun {M} hMpos hMlt ↦ ?_⟩
  have hM_br : M < min M₁ (min M₂ M₃) := lt_of_lt_of_le hMlt (min_le_left _ _)
  have hM_sep : M < min (1 / 2) (min (1 / (4 * (C + 1))) (1 / (4 * (|ck - c₀| + 1)))) :=
    lt_of_lt_of_le hMlt (min_le_right _ _)
  obtain ⟨lam₁, hr₁, ha₁⟩ := hb₁ hMpos (lt_of_lt_of_le hM_br (min_le_left _ _))
  obtain ⟨lam₂, hr₂, ha₂⟩ :=
    hb₂ hMpos (lt_of_lt_of_le hM_br (le_trans (min_le_right _ _) (min_le_left _ _)))
  obtain ⟨lam₃, hr₃, ha₃⟩ :=
    hb₃ hMpos (lt_of_lt_of_le hM_br (le_trans (min_le_right _ _) (min_le_right _ _)))
  have ha₁' : |lam₁ - (-1)| ≤ C * M :=
    le_trans ha₁ (mul_le_mul_of_nonneg_right (le_max_left _ _) hMpos.le)
  have ha₂' : |M * lam₂ - (-1)| ≤ C * M :=
    le_trans ha₂ (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) hMpos.le)
  have ha₃' : |lam₃ - (ck - c₀) * M| ≤ C * M ^ 2 :=
    le_trans ha₃ (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_max_right _ _)) (sq_nonneg M))
  have hM_half : M < 1 / 2 := lt_of_lt_of_le hM_sep (min_le_left _ _)
  have hCM : C * M ≤ 1 / 4 := by
    have hM_C : M < 1 / (4 * (C + 1)) :=
      lt_of_lt_of_le hM_sep (le_trans (min_le_right _ _) (min_le_left _ _))
    have h1 : (C + 1) * M ≤ 1 / 4 := by rw [lt_div_iff₀ (by positivity)] at hM_C; linarith
    nlinarith
  have haM : |ck - c₀| * M ≤ 1 / 4 := by
    have hM_a : M < 1 / (4 * (|ck - c₀| + 1)) :=
      lt_of_lt_of_le hM_sep (le_trans (min_le_right _ _) (min_le_right _ _))
    have h1 : (|ck - c₀| + 1) * M ≤ 1 / 4 := by rw [lt_div_iff₀ (by positivity)] at hM_a; linarith
    nlinarith
  have hlam₂_lt : lam₂ < -3 / 2 := by nlinarith [(abs_le.mp ha₂').2]
  have hlam₁_bounds : -5 / 4 ≤ lam₁ ∧ lam₁ ≤ -3 / 4 :=
    ⟨by linarith [(abs_le.mp ha₁').1], by linarith [(abs_le.mp ha₁').2]⟩
  have hlam₃_ge : -(1 / 2 : ℝ) ≤ lam₃ := by
    have hl := (abs_le.mp ha₃').1
    have hneg : -(1 / 4 : ℝ) ≤ (ck - c₀) * M := by nlinarith [neg_abs_le (ck - c₀)]
    have hCM2 : C * M ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  refine ⟨lam₁, lam₂, lam₃, ?_, ?_, ?_, hr₁, hr₂, hr₃, ha₁', ha₂', ha₃'⟩ <;> linarith

/-- In particular, when $c_k > c_0$ and $M > 0$ is sufficiently small, the slow branch
$\lambda_3 = (c_k - c_0) M + O(M^2)$ satisfies $\lambda_3 > 0$ (Eq. (15)). -/
theorem shortMemory_pos_root_of_lt {c₀ ck : ℝ} (hck : c₀ < ck) :
    ∃ M₀ > 0, ∀ {M : ℝ}, 0 < M → M < M₀ →
      ∃ lam₃ > 0, dispersionCubicVal c₀ ck M lam₃ = 0 := by
  obtain ⟨M₁, hM₁, C, hC, hasymp⟩ := shortMemory_root_asymptotics c₀ ck
  refine ⟨min M₁ ((ck - c₀) / (2 * C)), lt_min hM₁ (div_pos (sub_pos.mpr hck) (by positivity)), ?_⟩
  intro M hMpos hMlt
  obtain ⟨_, _, lam₃, _, _, _, _, _, hr₃, _, _, ha₃⟩ :=
    hasymp hMpos (lt_of_lt_of_le hMlt (min_le_left _ _))
  have hMC : M < (ck - c₀) / (2 * C) := lt_of_lt_of_le hMlt (min_le_right _ _)
  have h2CM : 2 * C * M < ck - c₀ := by rw [lt_div_iff₀ (by positivity)] at hMC; linarith
  have hl := (abs_le.mp ha₃).1
  exact ⟨lam₃, by nlinarith, hr₃⟩

/-! ### Overdamped low-memory gradient system and mean wave-height dissipation -/

/-- Overdamped low-memory gradient system
$\mathrm{d}x_n / \mathrm{d}\tau = -\sum_{m=1}^N \mathcal{H}'(x_n - x_m)$ (Eq. (16)). -/
def IsOverdampedGradientFlow {N : ℕ} (H : ℝ → ℝ) (x : Fin N → ℝ → ℝ) : Prop :=
  ∀ n τ, deriv (x n) τ = -∑ m : Fin N, deriv H (x n τ - x m τ)

@[simp]
theorem isOverdampedGradientFlow_iff {N : ℕ} (H : ℝ → ℝ) (x : Fin N → ℝ → ℝ) :
    IsOverdampedGradientFlow H x ↔
      ∀ n τ, deriv (x n) τ = -∑ m : Fin N, deriv H (x n τ - x m τ) :=
  Iff.rfl

/-- Mean wave height beneath the droplets
$\mathscr{H}(\bm{x}) = N^{-1} \sum_{n=1}^N \sum_{m=1}^N \mathcal{H}(x_n - x_m)$
(Eq. (17a)). -/
noncomputable def meanWaveHeight (H : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, ∑ m : Fin N, H (x n - x m)

theorem meanWaveHeight_def (H : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) :
    meanWaveHeight H x = (1 / (N : ℝ)) * ∑ n : Fin N, ∑ m : Fin N, H (x n - x m) := by
  unfold meanWaveHeight; rfl

private lemma deriv_odd_of_even {H : ℝ → ℝ} (heven : Function.Even H) (u : ℝ) :
    deriv H (-u) = -deriv H u := by
  have h := iteratedDeriv_even_neg heven 1 u
  simp only [iteratedDeriv_one, pow_one, neg_one_mul] at h
  exact h

/-- Along any differentiable solution of the overdamped low-memory system Eq. (16)
with an even differentiable wave kernel $\mathcal{H}$, the mean wave height satisfies
$\mathrm{d}\mathscr{H}/\mathrm{d}\tau = -(2/N)\sum_{n=1}^N (\mathrm{d}x_n/\mathrm{d}\tau)^2$
(Eq. (17b)). -/
theorem meanWaveHeight_hasDerivAt {N : ℕ} {H : ℝ → ℝ} (heven : Function.Even H)
    (hH : Differentiable ℝ H) {x : Fin N → ℝ → ℝ} (hflow : IsOverdampedGradientFlow H x)
    {τ : ℝ} (hx : ∀ n, DifferentiableAt ℝ (x n) τ) :
    HasDerivAt (fun s ↦ meanWaveHeight H (fun n ↦ x n s))
      (-(2 / (N : ℝ)) * ∑ n : Fin N, deriv (x n) τ ^ 2) τ := by
  have hterm : ∀ n m : Fin N,
      HasDerivAt (fun s ↦ H (x n s - x m s))
        (deriv H (x n τ - x m τ) * (deriv (x n) τ - deriv (x m) τ)) τ := fun n m ↦
    (hH (x n τ - x m τ)).hasDerivAt.comp τ ((hx n).hasDerivAt.sub (hx m).hasDerivAt)
  have hsum :
      HasDerivAt (fun s ↦ (1 / (N : ℝ)) * ∑ n : Fin N, ∑ m : Fin N, H (x n s - x m s))
        ((1 / (N : ℝ)) * ∑ n : Fin N, ∑ m : Fin N,
          deriv H (x n τ - x m τ) * (deriv (x n) τ - deriv (x m) τ)) τ := by
    simpa only [Finset.sum_apply] using
      (HasDerivAt.sum fun n _ ↦ HasDerivAt.sum fun m _ ↦ hterm n m).const_mul (1 / (N : ℝ))
  have hfirst :
      ∑ n : Fin N, ∑ m : Fin N, deriv H (x n τ - x m τ) * deriv (x n) τ =
        -∑ n : Fin N, deriv (x n) τ ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_mul, hflow n τ]; ring
  have hsecond :
      ∑ n : Fin N, ∑ m : Fin N, deriv H (x n τ - x m τ) * deriv (x m) τ =
        ∑ n : Fin N, deriv (x n) τ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_mul]
    have hflip : ∑ n : Fin N, deriv H (x n τ - x m τ) = -∑ n : Fin N, deriv H (x m τ - x n τ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have harg : x n τ - x m τ = -(x m τ - x n τ) := by ring
      rw [harg, deriv_odd_of_even heven]
    rw [hflip, hflow m τ]; ring
  have halg :
      (1 / (N : ℝ)) * ∑ n : Fin N, ∑ m : Fin N,
          deriv H (x n τ - x m τ) * (deriv (x n) τ - deriv (x m) τ) =
        -(2 / (N : ℝ)) * ∑ n : Fin N, deriv (x n) τ ^ 2 := by
    have hsplit :
        ∑ n : Fin N, ∑ m : Fin N,
            deriv H (x n τ - x m τ) * (deriv (x n) τ - deriv (x m) τ) =
          (∑ n : Fin N, ∑ m : Fin N, deriv H (x n τ - x m τ) * deriv (x n) τ) -
            (∑ n : Fin N, ∑ m : Fin N, deriv H (x n τ - x m τ) * deriv (x m) τ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsplit, hfirst, hsecond]; ring
  rw [halg] at hsum
  simpa only [meanWaveHeight] using hsum

/-- Non-positivity of $\mathrm{d}\mathscr{H}/\mathrm{d}\tau$ and characterization of equilibria
(Eq. (17b)): $\mathrm{d}\mathscr{H}/\mathrm{d}\tau \le 0$, with equality iff every
droplet velocity $\dot{x}_n(\tau)$ vanishes. -/
theorem meanWaveHeight_deriv_nonpos_and_eq_zero_iff {N : ℕ} {H : ℝ → ℝ} (heven : Function.Even H)
    (hH : Differentiable ℝ H) {x : Fin N → ℝ → ℝ} (hflow : IsOverdampedGradientFlow H x)
    {τ : ℝ} (hx : ∀ n, DifferentiableAt ℝ (x n) τ) :
    deriv (fun s ↦ meanWaveHeight H (fun n ↦ x n s)) τ ≤ 0 ∧
      (deriv (fun s ↦ meanWaveHeight H (fun n ↦ x n s)) τ = 0 ↔
        ∀ n : Fin N, deriv (x n) τ = 0) := by
  rw [(meanWaveHeight_hasDerivAt heven hH hflow hx).deriv]
  have hsum_nonneg : 0 ≤ ∑ n : Fin N, deriv (x n) τ ^ 2 := Finset.sum_nonneg fun n _ ↦ sq_nonneg _
  have hcoeff_nonneg : 0 ≤ 2 / (N : ℝ) := by positivity
  refine ⟨by nlinarith, ?_⟩
  by_cases hN : N = 0
  · subst hN; simp
  · have hcoeff_pos : 0 < 2 / (N : ℝ) := by positivity
    rw [neg_mul, neg_eq_zero, mul_eq_zero, or_iff_right hcoeff_pos.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ sq_nonneg _)]
    simp

/-! ### Second variation around the equispaced lattice and circulant coupling matrix -/

/-- Symmetric circulant coupling matrix $\bm{A}$ with entries
$\bm{A}_{nm} = \mathcal{H}''(\delta(n - m))$ (Section 3.1). -/
noncomputable def couplingCirculantMatrix (H : ℝ → ℝ) (Λ : ℝ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.circulant fun j : Fin N ↦ iteratedDeriv 2 H ((j.1 : ℝ) * latticeSpacing Λ N)

theorem couplingCirculantMatrix_def (H : ℝ → ℝ) (Λ : ℝ) (N : ℕ) :
    couplingCirculantMatrix H Λ N =
      Matrix.circulant fun j : Fin N ↦ iteratedDeriv 2 H ((j.1 : ℝ) * latticeSpacing Λ N) := by
  unfold couplingCirculantMatrix; rfl

/-- Entrywise formula $\bm{A}_{nm} = \mathcal{H}''((n + 1)\delta - (m + 1)\delta)$ for
$\Lambda$-periodic $\mathcal{H}$ (Section 3.1). -/
theorem couplingCirculantMatrix_apply {H : ℝ → ℝ} {Λ : ℝ}
    (hper : ∀ x, H (x + Λ) = H x) {N : ℕ} (hN : N ≠ 0) (n m : Fin N) :
    couplingCirculantMatrix H Λ N n m =
      iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) := by
  unfold couplingCirculantMatrix
  simp_rw [steadyPosition_def]
  rw [Matrix.circulant_apply]
  have hNδ : ((N : ℕ) : ℝ) * latticeSpacing Λ N = Λ := natCast_mul_latticeSpacing Λ hN
  by_cases hle : m.1 ≤ n.1
  · have hval : (n - m : Fin N).1 = n.1 - m.1 := by
      change (N - m.1 + n.1) % N = n.1 - m.1
      rw [show N - m.1 + n.1 = N + (n.1 - m.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [hval, Nat.cast_sub hle]; congr 1; push_cast; ring
  · have hval : (n - m : Fin N).1 = n.1 + N - m.1 := by
      change (N - m.1 + n.1) % N = n.1 + N - m.1
      rw [show N - m.1 + n.1 = n.1 + N - m.1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    have hcast : ((n.1 + N - m.1 : ℕ) : ℝ) * latticeSpacing Λ N =
        (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) + Λ := by
      rw [Nat.cast_sub (by omega)]; push_cast
      calc ((n.1 : ℝ) + (N : ℝ) - (m.1 : ℝ)) * latticeSpacing Λ N
          = ((n.1 : ℝ) + 1 - ((m.1 : ℝ) + 1)) * latticeSpacing Λ N +
              (N : ℝ) * latticeSpacing Λ N := by ring
        _ = ((n.1 : ℝ) + 1) * latticeSpacing Λ N - ((m.1 : ℝ) + 1) * latticeSpacing Λ N + Λ := by
            rw [hNδ]; ring
    rw [hcast, iteratedDeriv_periodic hper 2]

/-- Symmetry $\bm{A}^{\mathsf{T}} = \bm{A}$ of the circulant coupling matrix when $\mathcal{H}$
is even and $\Lambda$-periodic (Section 3.1). -/
theorem couplingCirculantMatrix_isSymm {H : ℝ → ℝ} (Λ : ℝ) (N : ℕ)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x) :
    (couplingCirculantMatrix H Λ N).IsSymm := by
  by_cases hN : N = 0
  · subst hN; ext i; exact Fin.elim0 i
  · unfold couplingCirculantMatrix
    rw [Matrix.Fin.circulant_isSymm_iff]
    intro i
    by_cases hi0 : i.1 = 0
    · have hval : (-i : Fin N).1 = i.1 := by
        change (N - i.1) % N = i.1
        rw [hi0, Nat.sub_zero, Nat.mod_self]
      rw [hval]
    · have hNδ : ((N : ℕ) : ℝ) * latticeSpacing Λ N = Λ := natCast_mul_latticeSpacing Λ hN
      have hval : (-i : Fin N).1 = N - i.1 := by
        change (N - i.1) % N = N - i.1
        exact Nat.mod_eq_of_lt (by omega)
      rw [hval, Nat.cast_sub (le_of_lt i.2)]
      have harg : ((N : ℝ) - (i.1 : ℝ)) * latticeSpacing Λ N =
          -((i.1 : ℝ) * latticeSpacing Λ N) + Λ := by
        calc ((N : ℝ) - (i.1 : ℝ)) * latticeSpacing Λ N
            = -((i.1 : ℝ) * latticeSpacing Λ N) + (N : ℝ) * latticeSpacing Λ N := by ring
          _ = -((i.1 : ℝ) * latticeSpacing Λ N) + Λ := by rw [hNδ]
      rw [harg, iteratedDeriv_periodic hper 2, iteratedDeriv_even_neg heven 2]
      norm_num

/-- Linearised energy-variation matrix $c_0 \bm{I} - \bm{A}$ governing the second variation
of $\mathscr{H}$ around the equispaced lattice (Section 3.1). -/
noncomputable def stabilityMatrix (H : ℝ → ℝ) (Λ : ℝ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  dctCoeff H Λ N 0 • (1 : Matrix (Fin N) (Fin N) ℝ) - couplingCirculantMatrix H Λ N

theorem stabilityMatrix_def (H : ℝ → ℝ) (Λ : ℝ) (N : ℕ) :
    stabilityMatrix H Λ N =
      dctCoeff H Λ N 0 • (1 : Matrix (Fin N) (Fin N) ℝ) - couplingCirculantMatrix H Λ N := by
  unfold stabilityMatrix; rfl

private lemma iteratedDeriv_two_comp_affine {H : ℝ → ℝ} (hC2 : ContDiff ℝ 2 H) (a b : ℝ) :
    iteratedDeriv 2 (fun η : ℝ ↦ H (a + η * b)) 0 = iteratedDeriv 2 H a * b ^ 2 := by
  have haff : (fun η : ℝ ↦ H (a + η * b)) = fun η ↦ (fun z ↦ H (a + z)) (b * η) := by
    ext η; ring_nf
  have h1 : ContDiff ℝ 2 (fun z : ℝ ↦ H (a + z)) := hC2.comp (contDiff_const.add contDiff_id)
  rw [haff, iteratedDeriv_comp_const_mul h1 b]
  simp only [mul_zero]
  rw [iteratedDeriv_comp_const_add (n := 2) (f := H) (s := a)]
  simp only [add_zero, mul_comm]

/-- Second variation of $\mathscr{H}$ around the equispaced lattice (Section 3.1):
$\left.\frac{\mathrm{d}^2}{\mathrm{d}\eta^2}\right|_{\eta=0}
\mathscr{H}(\bm{x}^{(0)} + \eta\hat{\bm{x}}) =
\frac{2}{N}\hat{\bm{x}}\cdot\big((c_0\bm{I} - \bm{A})\hat{\bm{x}}\big)$. -/
theorem meanWaveHeight_second_variation {H : ℝ → ℝ} {Λ : ℝ} (hC2 : ContDiff ℝ 2 H)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (xhat : Fin N → ℝ) :
    iteratedDeriv 2 (fun η : ℝ ↦ meanWaveHeight H (steadyPosition Λ N + η • xhat)) 0 =
      (2 / (N : ℝ)) * dotProduct xhat (stabilityMatrix H Λ N *ᵥ xhat) := by
  have hpair_c2 : ∀ n m : Fin N,
      ContDiff ℝ 2 (fun η : ℝ ↦
        H ((steadyPosition Λ N n - steadyPosition Λ N m) + η * (xhat n - xhat m))) :=
    fun n m ↦ hC2.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hmean_eq :
      (fun η : ℝ ↦ meanWaveHeight H (steadyPosition Λ N + η • xhat)) =
        fun η : ℝ ↦ (1 / (N : ℝ)) * ∑ n : Fin N, ∑ m : Fin N,
          H ((steadyPosition Λ N n - steadyPosition Λ N m) + η * (xhat n - xhat m)) := by
    ext η; unfold meanWaveHeight; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; congr 1; ring
  rw [hmean_eq, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sum fun n _ ↦ (ContDiff.sum fun m _ ↦ hpair_c2 n m).contDiffAt]
  have hinner :
      ∑ n : Fin N, iteratedDeriv 2 (fun η : ℝ ↦ ∑ m : Fin N,
          H ((steadyPosition Λ N n - steadyPosition Λ N m) + η * (xhat n - xhat m))) 0 =
        ∑ n : Fin N, ∑ m : Fin N,
          couplingCirculantMatrix H Λ N n m * (xhat n - xhat m) ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [iteratedDeriv_fun_sum fun m _ ↦ (hpair_c2 n m).contDiffAt]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [iteratedDeriv_two_comp_affine hC2, couplingCirculantMatrix_apply hper hN n m]
  rw [hinner]
  have hrow : ∀ n : Fin N, ∑ m : Fin N, couplingCirculantMatrix H Λ N n m = dctCoeff H Λ N 0 := by
    intro n; simp_rw [couplingCirculantMatrix_apply hper hN n, steadyPosition_def]
    exact sum_secondDeriv_shift_eq_dctCoeff_zero hper hN n
  have hsymm := couplingCirculantMatrix_isSymm Λ N heven hper
  have hsum1 : ∑ n : Fin N, ∑ m : Fin N, couplingCirculantMatrix H Λ N n m * xhat n ^ 2 =
      ∑ n : Fin N, dctCoeff H Λ N 0 * xhat n ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ by rw [← Finset.sum_mul, hrow n]
  have hsum2 : ∑ n : Fin N, ∑ m : Fin N, couplingCirculantMatrix H Λ N n m * xhat m ^ 2 =
      ∑ n : Fin N, dctCoeff H Λ N 0 * xhat n ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [hsymm.apply m, ← Finset.sum_mul, hrow m]
  have hsplit :
      ∑ n : Fin N, ∑ m : Fin N, couplingCirculantMatrix H Λ N n m * (xhat n - xhat m) ^ 2 =
        (∑ n : Fin N, ∑ m : Fin N, couplingCirculantMatrix H Λ N n m * xhat n ^ 2) +
        (∑ n : Fin N, ∑ m : Fin N, couplingCirculantMatrix H Λ N n m * xhat m ^ 2) -
        2 * (∑ n : Fin N, ∑ m : Fin N, couplingCirculantMatrix H Λ N n m * xhat n * xhat m) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hcross : ∑ n : Fin N, ∑ m : Fin N, couplingCirculantMatrix H Λ N n m * xhat n * xhat m =
      ∑ n : Fin N, xhat n * ∑ m : Fin N, couplingCirculantMatrix H Λ N n m * xhat m :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsplit, hsum1, hsum2, hcross, ← Finset.mul_sum, ← two_mul]
  unfold stabilityMatrix
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hdot : dotProduct xhat xhat = ∑ n : Fin N, xhat n ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ by ring
  have hmul : dotProduct xhat (couplingCirculantMatrix H Λ N *ᵥ xhat) =
      ∑ n : Fin N, xhat n * ∑ m : Fin N, couplingCirculantMatrix H Λ N n m * xhat m := rfl
  rw [hdot, hmul]
  ring

/-! ### Normal-mode eigenvectors and quadratic-form instability criterion -/

/-- Complex Fourier mode vector $\bm{v}_k = (e^{\mathrm{i} k (n + 1)\alpha})_{n=0}^{N-1}$
(Section 3.1). -/
noncomputable def fourierModeVec (N k : ℕ) (n : Fin N) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ))

theorem fourierModeVec_def (N k : ℕ) (n : Fin N) :
    fourierModeVec N k n =
      Complex.exp (Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ)) := by
  unfold fourierModeVec; rfl

/-- Real cosine normal-mode vector $\bm{u}_k = (\cos(k (n + 1)\alpha))_{n=0}^{N-1}$
(Section 3.1). -/
noncomputable def cosModeVec (N k : ℕ) (n : Fin N) : ℝ :=
  Real.cos ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N)

theorem cosModeVec_def (N k : ℕ) (n : Fin N) :
    cosModeVec N k n = Real.cos ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) := by
  unfold cosModeVec; rfl

/-- Real sine normal-mode vector $\bm{w}_k = (\sin(k (n + 1)\alpha))_{n=0}^{N-1}$
(Section 3.1). -/
noncomputable def sinModeVec (N k : ℕ) (n : Fin N) : ℝ :=
  Real.sin ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N)

theorem sinModeVec_def (N k : ℕ) (n : Fin N) :
    sinModeVec N k n = Real.sin ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) := by
  unfold sinModeVec; rfl

/-- Fourier eigenvector relation $\bm{A}\bm{v}_k = c_k \bm{v}_k$ (Section 3.1). -/
theorem couplingCirculantMatrix_mulVec_fourier {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    ((couplingCirculantMatrix H Λ N).map Complex.ofReal) *ᵥ fourierModeVec N k =
      (dctCoeff H Λ N k : ℂ) • fourierModeVec N k := by
  ext n
  simp only [mulVec, dotProduct, Matrix.map_apply, fourierModeVec, Pi.smul_apply, smul_eq_mul]
  simp_rw [couplingCirculantMatrix_apply hper hN n, steadyPosition_def]
  exact sum_secondDeriv_mul_cexp_eq_dctCoeff hΛ heven hper hN k n

/-- Real cosine and sine eigenvectors of $(c_0\bm{I} - \bm{A})$ with eigenvalue $c_0 - c_k$
(Section 3.1). -/
theorem stabilityMatrix_mulVec_cos_sin {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    stabilityMatrix H Λ N *ᵥ cosModeVec N k =
        (dctCoeff H Λ N 0 - dctCoeff H Λ N k) • cosModeVec N k ∧
      stabilityMatrix H Λ N *ᵥ sinModeVec N k =
        (dctCoeff H Λ N 0 - dctCoeff H Λ N k) • sinModeVec N k := by
  have hf := couplingCirculantMatrix_mulVec_fourier hΛ heven hper hN k
  have heuler : ∀ n : Fin N,
      fourierModeVec N k n = (cosModeVec N k n : ℂ) + (sinModeVec N k n : ℂ) * Complex.I := by
    intro n; unfold fourierModeVec cosModeVec sinModeVec
    have harg : Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ) =
        (((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hcos_A : couplingCirculantMatrix H Λ N *ᵥ cosModeVec N k =
      dctCoeff H Λ N k • cosModeVec N k := by
    ext n; dsimp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hfn := congr_arg Complex.re (congr_fun hf n)
    simp only [mulVec, dotProduct, Matrix.map_apply, heuler, Pi.smul_apply, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul] at hfn
    exact hfn
  have hsin_A : couplingCirculantMatrix H Λ N *ᵥ sinModeVec N k =
      dctCoeff H Λ N k • sinModeVec N k := by
    ext n; dsimp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hfn := congr_arg Complex.im (congr_fun hf n)
    simp only [mulVec, dotProduct, Matrix.map_apply, heuler, Pi.smul_apply, smul_eq_mul,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, zero_mul, add_zero] at hfn
    exact hfn
  unfold stabilityMatrix
  simp only [sub_mulVec, smul_mulVec, one_mulVec, hcos_A, hsin_A]
  refine ⟨?_, ?_⟩ <;> ext n <;> simp [sub_mul]

private lemma fourier_orthog {N : ℕ} (hN : N ≠ 0) (j n : Fin N) :
    ∑ k ∈ Finset.range N,
      Complex.exp (Complex.I * (k : ℂ) * (((j.1 : ℂ) - (n.1 : ℂ)) * (angularSpacing N : ℂ))) =
        if j = n then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (Complex.I * (((j.1 : ℂ) - (n.1 : ℂ)) * (angularSpacing N : ℂ)))
  have hpow : ∀ k : ℕ,
      Complex.exp (Complex.I * (k : ℂ) * (((j.1 : ℂ) - (n.1 : ℂ)) * (angularSpacing N : ℂ))) =
        ζ ^ k := fun k ↦ by dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  by_cases hjn : j = n
  · subst hjn; simp [ζ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjn]
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(j.1 : ℤ) - (n.1 : ℤ), ?_⟩
      rw [angularSpacing_def]; push_cast; field_simp [Nat.cast_ne_zero.mpr hN]
    have hζ1 : ζ ≠ 1 := by
      intro hζ; dsimp [ζ] at hζ; rw [Complex.exp_eq_one_iff] at hζ
      rcases hζ with ⟨m, hm⟩
      have hmulC : (((j.1 : ℝ) - (n.1 : ℝ)) * angularSpacing N : ℂ) = (m : ℂ) * (2 * Real.pi) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        calc
          (((j.1 : ℝ) - (n.1 : ℝ)) * angularSpacing N : ℂ) * Complex.I
              = Complex.I * (((j.1 : ℂ) - (n.1 : ℂ)) * (angularSpacing N : ℂ)) := by
                push_cast; ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = ((m : ℂ) * (2 * Real.pi)) * Complex.I := by ring
      have hmul : ((j.1 : ℝ) - (n.1 : ℝ)) * angularSpacing N = (m : ℝ) * (2 * Real.pi) := by
        have hre := congr_arg Complex.re hmulC
        simpa using hre
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hdiff : (j.1 : ℝ) - (n.1 : ℝ) = (m : ℝ) * (N : ℝ) := by
        rw [angularSpacing_def] at hmul
        have h2pi : (2 * Real.pi) ≠ 0 := by positivity
        have h1 : (((j.1 : ℝ) - (n.1 : ℝ)) / (N : ℝ)) * (2 * Real.pi) =
            (m : ℝ) * (2 * Real.pi) := by
          calc
            (((j.1 : ℝ) - (n.1 : ℝ)) / (N : ℝ)) * (2 * Real.pi)
                = ((j.1 : ℝ) - (n.1 : ℝ)) * (2 * Real.pi / (N : ℝ)) := by ring
            _ = (m : ℝ) * (2 * Real.pi) := hmul
        exact (div_eq_iff hNpos.ne').mp (mul_right_cancel₀ h2pi h1)
      have hlt1 : -(N : ℝ) < (j.1 : ℝ) - (n.1 : ℝ) := by
        linarith [(Nat.cast_nonneg (α := ℝ) j.1), (Nat.cast_lt (α := ℝ)).mpr n.2]
      have hlt2 : (j.1 : ℝ) - (n.1 : ℝ) < (N : ℝ) := by
        linarith [(Nat.cast_nonneg (α := ℝ) n.1), (Nat.cast_lt (α := ℝ)).mpr j.2]
      have hm_lt : ((-1 : ℤ) : ℝ) < (m : ℝ) ∧ (m : ℝ) < ((1 : ℤ) : ℝ) := by
        norm_num; exact ⟨by nlinarith, by nlinarith⟩
      have hm0 : m = 0 := by
        have hm1 : (-1 : ℤ) < m := Int.cast_lt.mp hm_lt.1
        have hm2 : m < (1 : ℤ) := Int.cast_lt.mp hm_lt.2
        omega
      rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hdiff
      exact hjn (Fin.ext (Nat.cast_injective hdiff))
    rw [geom_sum_eq hζ1, hζN, sub_self, zero_div]

private lemma dft_spectral_quadForm {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (x : Fin N → ℝ) :
    ∑ k ∈ Finset.range N, (dctCoeff H Λ N 0 - dctCoeff H Λ N k) *
      Complex.normSq (∑ n : Fin N, (x n : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ))) =
      (N : ℝ) * dotProduct x (stabilityMatrix H Λ N *ᵥ x) := by
  let e : ℕ → Fin N → ℂ := fun k n ↦
    Complex.exp (Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ))
  let em : ℕ → Fin N → ℂ := fun k n ↦
    Complex.exp (-Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ))
  have hconj : ∀ k n, starRingEnd ℂ (em k n) = e k n := fun k n ↦ by
    dsimp [e, em]; rw [← Complex.exp_conj]; congr 1; simp [mul_assoc]
  have he_mul : ∀ k n m, e k n * em k m =
      Complex.exp (Complex.I * (k : ℂ) * (((n.1 : ℂ) - (m.1 : ℂ)) * (angularSpacing N : ℂ))) := by
    intro k n m; dsimp [e, em]; rw [← Complex.exp_add]; congr 2; push_cast; ring
  let xhat : ℕ → ℂ := fun k ↦ ∑ n : Fin N, (x n : ℂ) * em k n
  have hparseval :
      ∑ k ∈ Finset.range N, ((Complex.normSq (xhat k) : ℝ) : ℂ) =
        (N : ℂ) * ∑ n : Fin N, ((x n ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ k : ℕ, ((Complex.normSq (xhat k) : ℝ) : ℂ) =
        ∑ n : Fin N, ∑ j : Fin N, ((x n : ℂ) * (x j : ℂ)) * (e k n * em k j) := by
      intro k; rw [Complex.normSq_eq_conj_mul_self]; dsimp [xhat]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, hconj]; ring
    simp_rw [hterm, he_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin N,
        ∑ k ∈ Finset.range N, ((x n : ℂ) * (x j : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (((n.1 : ℂ) - (j.1 : ℂ)) * (angularSpacing N : ℂ))) =
          if n = j then (N : ℂ) * ((x n ^ 2 : ℝ) : ℂ) else 0 := by
      intro j; rw [← Finset.mul_sum, fourier_orthog hN n j]
      split_ifs with hnj
      · subst hnj; push_cast; ring
      · ring
    simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hdiag_A :
      ∑ k ∈ Finset.range N, (dctCoeff H Λ N k : ℂ) * ((Complex.normSq (xhat k) : ℝ) : ℂ) =
        (N : ℂ) * ∑ n : Fin N, ∑ m : Fin N,
          ((x n * couplingCirculantMatrix H Λ N n m * x m : ℝ) : ℂ) := by
    have hterm : ∀ k : ℕ,
        (dctCoeff H Λ N k : ℂ) * ((Complex.normSq (xhat k) : ℝ) : ℂ) =
          ∑ n : Fin N, ∑ m : Fin N, ((x n : ℂ) * (x m : ℂ)) *
            ((dctCoeff H Λ N k : ℂ) * e k n * em k m) := by
      intro k; rw [Complex.normSq_eq_conj_mul_self]; dsimp [xhat]
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, hconj]; ring
    have hfid : ∀ k n, (dctCoeff H Λ N k : ℂ) * e k n =
        ∑ j : Fin N, ((couplingCirculantMatrix H Λ N n j : ℝ) : ℂ) * e k j :=
      fun k n ↦ (congr_fun (couplingCirculantMatrix_mulVec_fourier hΛ heven hper hN k) n).symm
    simp_rw [hterm, hfid]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hdist : ∀ k ∈ Finset.range N,
        ((x n : ℂ) * (x m : ℂ)) *
          ((∑ j : Fin N, ((couplingCirculantMatrix H Λ N n j : ℝ) : ℂ) * e k j) * em k m) =
          ∑ j : Fin N, ((x n : ℂ) * (x m : ℂ) * ((couplingCirculantMatrix H Λ N n j : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) *
              (((j.1 : ℂ) - (m.1 : ℂ)) * (angularSpacing N : ℂ))) := by
      intro k _; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← he_mul k j m]; ring
    rw [Finset.sum_congr rfl hdist, Finset.sum_comm]
    have hinner : ∀ j : Fin N,
        ∑ k ∈ Finset.range N,
          ((x n : ℂ) * (x m : ℂ) * ((couplingCirculantMatrix H Λ N n j : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) *
              (((j.1 : ℂ) - (m.1 : ℂ)) * (angularSpacing N : ℂ))) =
          if j = m then (N : ℂ) * ((x n * couplingCirculantMatrix H Λ N n m * x m : ℝ) : ℂ)
          else 0 := by
      intro j; rw [← Finset.mul_sum, fourier_orthog hN j m]
      split_ifs with hjm
      · subst hjm; push_cast; ring
      · ring
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hparseval_re :
      ∑ k ∈ Finset.range N, Complex.normSq (xhat k) = (N : ℝ) * ∑ n : Fin N, x n ^ 2 := by
    have h := congr_arg Complex.re hparseval
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero] at h
    exact h
  have hdiag_A_re :
      ∑ k ∈ Finset.range N, dctCoeff H Λ N k * Complex.normSq (xhat k) =
        (N : ℝ) * ∑ n : Fin N, ∑ m : Fin N, x n * couplingCirculantMatrix H Λ N n m * x m := by
    have h := congr_arg Complex.re hdiag_A
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
    exact h
  have hsub :
      ∑ k ∈ Finset.range N, (dctCoeff H Λ N 0 - dctCoeff H Λ N k) * Complex.normSq (xhat k) =
        dctCoeff H Λ N 0 * (∑ k ∈ Finset.range N, Complex.normSq (xhat k)) -
          ∑ k ∈ Finset.range N, dctCoeff H Λ N k * Complex.normSq (xhat k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  change ∑ k ∈ Finset.range N, (dctCoeff H Λ N 0 - dctCoeff H Λ N k) * Complex.normSq (xhat k) = _
  rw [hsub, hparseval_re, hdiag_A_re]
  unfold stabilityMatrix
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hdot : dotProduct x x = ∑ n : Fin N, x n ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ by ring
  have hmul : dotProduct x (couplingCirculantMatrix H Λ N *ᵥ x) =
      ∑ n : Fin N, ∑ m : Fin N, x n * couplingCirculantMatrix H Λ N n m * x m := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [mulVec, dotProduct]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hdot, hmul]; ring

/-- The quadratic form $\bm{x} \cdot \big((c_0 \bm{I} - \bm{A})\bm{x}\big)$ attains a strictly
negative value on $\mathbb{R}^N$ if and only if there exists a wavenumber $k_*$ with
$c_{k_*} > c_0$ (Section 3.1). -/
theorem exists_quadForm_neg_iff_exists_dctCoeff_gt {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) :
    (∃ x : Fin N → ℝ, dotProduct x (stabilityMatrix H Λ N *ᵥ x) < 0) ↔
      ∃ k : ℕ, dctCoeff H Λ N 0 < dctCoeff H Λ N k := by
  constructor
  · rintro ⟨x, hx⟩; by_contra! hall
    have hspec := dft_spectral_quadForm hΛ heven hper hN x
    have hnonneg :
        0 ≤ ∑ k ∈ Finset.range N, (dctCoeff H Λ N 0 - dctCoeff H Λ N k) *
          Complex.normSq (∑ n : Fin N, (x n : ℂ) *
            Complex.exp (-Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ))) :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (sub_nonneg.mpr (hall k)) (Complex.normSq_nonneg _)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hneg : (N : ℝ) * dotProduct x (stabilityMatrix H Λ N *ᵥ x) < 0 :=
      mul_neg_of_pos_of_neg hNpos hx
    linarith
  · rintro ⟨k, hk⟩; refine ⟨cosModeVec N k, ?_⟩
    obtain ⟨hcos, _⟩ := stabilityMatrix_mulVec_cos_sin hΛ heven hper hN k
    rw [hcos, dotProduct_smul, smul_eq_mul]
    have hnorm_pos : 0 < dotProduct (cosModeVec N k) (cosModeVec N k) := by
      unfold dotProduct cosModeVec
      have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      let n₀ : Fin N := ⟨N - 1, Nat.sub_lt hNpos zero_lt_one⟩
      have hterm_ge : 1 ≤ Real.cos ((k : ℝ) * ((n₀.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
          Real.cos ((k : ℝ) * ((n₀.1 + 1 : ℕ) : ℝ) * angularSpacing N) := by
        have hn₀ : ((n₀.1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
          have : n₀.1 + 1 = N := Nat.sub_add_cancel hNpos
          exact_mod_cast this
        rw [hn₀, angularSpacing_def]
        have harg : (k : ℝ) * (N : ℝ) * (2 * Real.pi / (N : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
          field_simp [Nat.cast_ne_zero.mpr hN]
        rw [harg, Real.cos_nat_mul_two_pi]; norm_num
      have hle := Finset.single_le_sum (f := fun n : Fin N ↦
        Real.cos ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
          Real.cos ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N))
        (fun n _ ↦ mul_self_nonneg _) (Finset.mem_univ n₀)
      linarith
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hk) hnorm_pos

/-! ### Control of stability: separation scaling and DCT bounds (Section 5) -/

/-- When the dimensionless circumference is $\Lambda = 2\pi r_0$, the droplet separation
$\delta = \Lambda / N$ satisfies $\delta = r_0 \alpha$ (Section 5). -/
theorem latticeSpacing_two_pi_mul (r₀ : ℝ) (N : ℕ) :
    latticeSpacing (2 * Real.pi * r₀) N = r₀ * angularSpacing N := by
  rw [latticeSpacing_def, angularSpacing_def]; ring

/-- Uniform bound $|c_k| \le \sum_{n=1}^N |\mathcal{H}''(n\delta)|$ on the discrete cosine
transform coefficients (Section 5). -/
theorem abs_dctCoeff_le_sum_abs (H : ℝ → ℝ) (Λ : ℝ) (N k : ℕ) :
    |dctCoeff H Λ N k| ≤
      ∑ n : Fin N, |iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)| := by
  rw [dctCoeff_def]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

/-- When $\mathcal{H}''(n\delta) \ge 0$ at every lattice offset $n = 1, \dots, N$, $c_k \le c_0$
for all wavenumbers $k$, precluding geometric instability (Section 5). -/
theorem dctCoeff_le_dctCoeff_zero_of_nonneg {H : ℝ → ℝ} {Λ : ℝ} {N : ℕ}
    (hnonneg : ∀ n : Fin N, 0 ≤ iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N))
    (k : ℕ) :
    dctCoeff H Λ N k ≤ dctCoeff H Λ N 0 := by
  rw [dctCoeff_def, dctCoeff_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul]
  exact mul_le_of_le_one_left (hnonneg n) (Real.cos_le_one _)

/-- Alternating-sign evaluation of the half-wavenumber coefficient $c_{\overline{N}}$ for even
$N = 2 M$ (Section 5):
$c_M = \sum_{n=0}^{N-1} (-1)^{n + 1} \mathcal{H}''((n + 1)\delta)$. -/
theorem dctCoeff_half_even (H : ℝ → ℝ) (Λ : ℝ) {M : ℕ} (hM : M ≠ 0) :
    dctCoeff H Λ (2 * M) M =
      ∑ n : Fin (2 * M), (-1 : ℝ) ^ (n.1 + 1) *
        iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ (2 * M)) := by
  rw [dctCoeff_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have harg : (M : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing (2 * M) =
      ((n.1 + 1 : ℕ) : ℝ) * Real.pi := by
    rw [angularSpacing_def]; simp only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp [Nat.cast_ne_zero.mpr hM]
  rw [harg, Real.cos_nat_mul_pi]

/-- Difference $c_{\overline{N}} - c_0$ for even $N = 2 M$ (Section 5):
$c_M - c_0 = -2 \sum_{n \text{ even}} \mathcal{H}''((n + 1)\delta)$, showing that geometric
instability at $k_* = \overline{N} = N/2$ is governed by the sign of the odd-neighbour curvature
sum $\sum_{m=0}^{M-1} \mathcal{H}''((2m+1)\delta)$. -/
theorem dctCoeff_half_sub_zero_even (H : ℝ → ℝ) (Λ : ℝ) {M : ℕ} (hM : M ≠ 0) :
    dctCoeff H Λ (2 * M) M - dctCoeff H Λ (2 * M) 0 =
      -2 * ∑ n : Fin (2 * M),
        if Even n.1 then iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ (2 * M))
        else 0 := by
  rw [dctCoeff_half_even H Λ hM, dctCoeff_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul]
  rcases Nat.even_or_odd n.1 with hev | hodd
  · simp only [hev, ↓reduceIte]
    have hodd1 : Odd (n.1 + 1) := hev.add_one
    rw [hodd1.neg_one_pow]; ring
  · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
    have hev1 : Even (n.1 + 1) := hodd.add_one
    rw [hev1.neg_one_pow]; ring

end Papers.arxiv_2003_02220
