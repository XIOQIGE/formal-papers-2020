module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Expression and
   Deconstruction of the Volume of the Controllability Ellipsoid", arXiv:2004.05528 (v1),
   https://arxiv.org/abs/2004.05528. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Core Definitions for Controllability Ellipsoid Volume and Deconstruction

This module defines the fundamental mathematical objects and analytical factors for discrete-time
controllability ellipsoids in `arXiv:2004.05528v1` (`paper02v2.tex`):

1. **Discrete-time controllability Gramians and Schur stability** (Section 1, Eqs. (1)–(3)):
   finite-horizon Gramian `controllabilityGramian`, Schur stability `IsSchurStable`, and
   infinite-horizon Gramian `infiniteControllabilityGramian` with convergence, discrete-time
   Lyapunov equation, positive semidefiniteness, and similarity congruence.
2. **Hypersphere volume coefficient** `hypersphereVolumeCoeff`
   ($H_n = \pi^{n/2} / \Gamma(n/2 + 1)$), identified with the Lebesgue volume of the unit
   Euclidean ball in `EuclideanSpace ℝ (Fin n)`.
3. **Symmetric positive-semidefinite square root** `psdMatrixSqrt` ($G^{1/2}$) and the
   **controllability ellipsoid** `controllabilityEllipsoid`
   ($E(G) = \{G^{1/2} z : \|z\|_2 \le 1\}$), with quadratic-form characterization, exact volume
   $H_n \sqrt{\det G}$, and congruence covariance under invertible state-space coordinate changes.
4. **Pick kernel matrix and analytical volume/shape/size factors**: `pickMatrix`,
   `realPickDetFactor` ($F_\infty^{\lambda_1,\dots,\lambda_n}$), `ellipsoidShapeFactor` ($F_1$),
   `sectionShapeFactor2D` ($F_{1,i,j}$), `directionalSizeFactor` ($F_{2,i}$), and their
   complex-eigenvalue counterparts.

## Main declarations

* `controllabilityGramian`, `IsSchurStable`, `infiniteControllabilityGramian`,
  `summable_infiniteControllabilityGramian`, `hasSum_infiniteControllabilityGramian`,
  `tendsto_controllabilityGramian_atTop`, `infiniteControllabilityGramian_lyapunov`,
  `posSemidef_infiniteControllabilityGramian`, `infiniteControllabilityGramian_conj`
* `hypersphereVolumeCoeff`, `hypersphereVolumeCoeff_eq_volume_closedBall`,
  `gamma_recurrence_of_one_lt`, `gamma_one_half`
* `psdMatrixSqrt`, `psdMatrixSqrt_mul_self`, `det_psdMatrixSqrt`,
  `posDef_psdMatrixSqrt_of_posDef`
* `controllabilityEllipsoid`, `mem_controllabilityEllipsoid_iff`,
  `mem_controllabilityEllipsoid_iff_quadForm`, `volume_controllabilityEllipsoid`,
  `volume_controllabilityEllipsoid_congr`
* `pickMatrix`, `realPickDetFactor`, `ellipsoidShapeFactor`, `sectionShapeFactor2D`,
  `directionalSizeFactor`, `complexEllipsoidShapeFactor`, `complexSectionShapeFactor2D`,
  `complexDirectionalSizeFactor`, `paperComplexDetFormula`

## Source correspondence

* `paper02v2.tex` (`arXiv:2004.05528v1`):
  - Eqs. (2)–(3) -> `controllabilityGramian`, `controllabilityEllipsoid`,
    `mem_controllabilityEllipsoid_iff`
  - Eq. (4) -> `det_congr_gramian`, `volume_controllabilityEllipsoid_congr`,
    `controllabilityEllipsoid_congr_of_posDef`
  - Eq. (7) -> `infiniteControllabilityGramian`
  - Eq. (8) -> `pickMatrix`, `realPickDetFactor`
  - Eqs. (17)–(19) -> `hypersphereVolumeCoeff`, `hypersphereVolumeCoeff_eq_volume_closedBall`,
    `gamma_recurrence_of_one_lt`, `volume_controllabilityEllipsoid`
  - Eqs. (22)–(26) -> `ellipsoidShapeFactor`, `directionalSizeFactor`,
    `mem_controllabilityEllipsoid_iff_quadForm`, `sectionShapeFactor2D`
  - Eqs. (27), (29)–(31) -> `paperComplexDetFormula`, `complexEllipsoidShapeFactor`,
    `complexDirectionalSizeFactor`, `complexSectionShapeFactor2D`

## Formalization notes

* Eqs. (24)–(25) write $x^{\mathrm{T}} G_N^{-1/2} x \le 1$; the exact quadratic form for
  $\{G_N^{1/2} z : \|z\|_2 \le 1\}$ with $G_N \succ 0$ is $x^{\mathrm{T}} G_N^{-1} x \le 1$,
  formalized in `mem_controllabilityEllipsoid_iff_quadForm`.
* Eq. (27) omits complex conjugation on $\lambda_j$ in the denominator $1 - \lambda_i \lambda_j$;
  the paper's literal expression is preserved in `paperComplexDetFormula` for counterexample
  verification, while `complexSectionShapeFactor2D` and `complexEllipsoidShapeFactor` use the
  Hermitian denominator $\|1 - \lambda_i \overline{\lambda_j}\|$.
-/

public section

namespace Papers.arxiv_2004_05528

open scoped Matrix

/-! ### 1. Discrete-time controllability Gramians and Schur stability -/

section Gramians

open Filter
open scoped Topology Matrix.Norms.Frobenius

/-- The finite-horizon $N$-step controllability Gramian
$G_N = \sum_{k=0}^{N-1} (A^k B)(A^k B)^{\mathrm{T}}$ (Eq. (2)). -/
def controllabilityGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k ∈ Finset.range N, (A ^ k * B) * (A ^ k * B)ᵀ

/-- Definitional equation for `controllabilityGramian`. -/
theorem controllabilityGramian_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) :
    controllabilityGramian A B N = ∑ k ∈ Finset.range N, (A ^ k * B) * (A ^ k * B)ᵀ := by
  rfl

/-- Discrete-time asymptotic (Schur) stability: $A^k \to 0$ as $k \to \infty$. -/
def IsSchurStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0)

/-- Characterization of `IsSchurStable A` as `Tendsto (fun k ↦ A ^ k) atTop (𝓝 0)`. -/
theorem isSchurStable_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsSchurStable A ↔ Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) := by
  rfl

/-- The infinite-horizon controllability Gramian
$G_\infty = \sum_{k=0}^\infty (A^k B)(A^k B)^{\mathrm{T}}$ (Eq. (7)). -/
noncomputable def infiniteControllabilityGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑' k : ℕ, (A ^ k * B) * (A ^ k * B)ᵀ

/-- Definitional equation for `infiniteControllabilityGramian`. -/
theorem infiniteControllabilityGramian_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    infiniteControllabilityGramian A B = ∑' k : ℕ, (A ^ k * B) * (A ^ k * B)ᵀ := by
  rfl

private lemma summable_pow_div_nat {m : ℕ} (hm : 0 < m) :
    Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k / m)) := by
  refine summable_of_sum_range_le (c := (m : ℝ) * (4 / 3))
    (fun k ↦ by positivity) fun N ↦ ?_
  have hle : N ≤ m * (N + 1) := by nlinarith
  have hmono :
      (∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ (k / m)) ≤
        ∑ k ∈ Finset.range (m * (N + 1)), (1 / 4 : ℝ) ^ (k / m) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ ↦ by positivity
  have hblock : ∀ K : ℕ,
      (∑ k ∈ Finset.range (m * K), (1 / 4 : ℝ) ^ (k / m)) =
        (m : ℝ) * ∑ q ∈ Finset.range K, (1 / 4 : ℝ) ^ q := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hconst :
          (∑ x ∈ Finset.range m, (1 / 4 : ℝ) ^ ((m * K + x) / m)) =
            ∑ _x ∈ Finset.range m, (1 / 4 : ℝ) ^ K := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' : x < m := Finset.mem_range.mp hx
        have hdiv : (m * K + x) / m = K := by
          rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hx', add_zero]
        rw [hdiv]
      rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgeom : (∑ q ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ q) ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (N + 1) := by positivity
    have hrewrite :
        ((1 / 4 : ℝ) ^ (N + 1) - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ (N + 1)) := by
      ring
    linarith
  calc (∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ (k / m))
      ≤ ∑ k ∈ Finset.range (m * (N + 1)), (1 / 4 : ℝ) ^ (k / m) := hmono
    _ = (m : ℝ) * ∑ q ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ q := hblock (N + 1)
    _ ≤ (m : ℝ) * (4 / 3) := mul_le_mul_of_nonneg_left hgeom (by positivity)

private lemma frobenius_norm_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ, 1 ≤ k → ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ, pow_succ]
      exact (Matrix.frobenius_norm_mul (A ^ (k + 1)) A).trans
        (mul_le_mul_of_nonneg_right (ih (by omega)) (norm_nonneg A))

/-- Summability of the controllability Gramian series under Schur stability. -/
theorem summable_infiniteControllabilityGramian {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSchurStable A) (B : Matrix (Fin n) (Fin m) ℝ) :
    Summable (fun k : ℕ ↦ (A ^ k * B) * (A ^ k * B)ᵀ) := by
  have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖A ^ k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (isSchurStable_iff.mp hA)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hnorm_lim) (1 / 2) (by norm_num)
  let s : ℕ := N₀ + 1
  have hs_pos : 0 < s := Nat.succ_pos N₀
  have hAs_lt : ‖A ^ s‖ < 1 / 2 := by
    have h := hN₀ s (Nat.le_succ N₀)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hAs_le : ‖A ^ s‖ ≤ 1 / 2 := hAs_lt.le
  let M : ℝ := 1 + ∑ r ∈ Finset.range s, ‖A ^ r‖
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ r ∈ Finset.range s, ‖A ^ r‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hrem_le : ∀ r < s, ‖A ^ r‖ ≤ M := fun r hr ↦ by
    have hsingle : ‖A ^ r‖ ≤ ∑ j ∈ Finset.range s, ‖A ^ j‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hr)
    linarith
  have hpow_le : ∀ k : ℕ, ‖A ^ k‖ ≤ M * (1 / 2 : ℝ) ^ (k / s) := by
    intro k
    have hdiv : k = s * (k / s) + k % s := (Nat.div_add_mod k s).symm
    have hrem := hrem_le (k % s) (Nat.mod_lt k hs_pos)
    by_cases hq : k / s = 0
    · rw [hq, pow_zero, mul_one]
      have hk_lt : k < s := (Nat.div_eq_zero_iff_lt hs_pos).mp hq
      exact hrem_le k hk_lt
    · have hq1 : 1 ≤ k / s := Nat.one_le_iff_ne_zero.mpr hq
      have hdecomp : A ^ k = (A ^ s) ^ (k / s) * A ^ (k % s) := by
        conv_lhs => rw [hdiv, pow_add, pow_mul]
      rw [hdecomp]
      calc ‖(A ^ s) ^ (k / s) * A ^ (k % s)‖
          ≤ ‖(A ^ s) ^ (k / s)‖ * ‖A ^ (k % s)‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ ‖A ^ s‖ ^ (k / s) * M :=
            mul_le_mul (frobenius_norm_pow_le (A ^ s) (k / s) hq1) hrem (norm_nonneg _)
              (pow_nonneg (norm_nonneg _) _)
        _ ≤ (1 / 2 : ℝ) ^ (k / s) * M :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hAs_le _) hM_pos.le
        _ = M * (1 / 2 : ℝ) ^ (k / s) := mul_comm _ _
  have hbound_summ : Summable (fun k : ℕ ↦ (M ^ 2 * ‖B‖ ^ 2) * (1 / 4 : ℝ) ^ (k / s)) :=
    (summable_pow_div_nat hs_pos).mul_left (M ^ 2 * ‖B‖ ^ 2)
  refine Summable.of_norm_bounded hbound_summ fun k ↦ ?_
  have hterm : ‖(A ^ k * B) * (A ^ k * B)ᵀ‖ ≤ ‖A ^ k‖ ^ 2 * ‖B‖ ^ 2 := by
    have hAB : ‖A ^ k * B‖ ≤ ‖A ^ k‖ * ‖B‖ := Matrix.frobenius_norm_mul _ _
    calc ‖(A ^ k * B) * (A ^ k * B)ᵀ‖
        ≤ ‖A ^ k * B‖ * ‖(A ^ k * B)ᵀ‖ := Matrix.frobenius_norm_mul _ _
      _ = ‖A ^ k * B‖ * ‖A ^ k * B‖ := by rw [Matrix.frobenius_norm_transpose]
      _ ≤ (‖A ^ k‖ * ‖B‖) * (‖A ^ k‖ * ‖B‖) :=
          mul_le_mul hAB hAB (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖A ^ k‖ ^ 2 * ‖B‖ ^ 2 := by ring
  have hAk_sq : ‖A ^ k‖ ^ 2 ≤ M ^ 2 * (1 / 4 : ℝ) ^ (k / s) := by
    have h1 := hpow_le k
    have h2 : ‖A ^ k‖ ^ 2 ≤ (M * (1 / 2 : ℝ) ^ (k / s)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ‖A ^ k‖ ^ 2
        ≤ (M * (1 / 2 : ℝ) ^ (k / s)) ^ 2 := h2
      _ = M ^ 2 * ((1 / 2 : ℝ) ^ 2) ^ (k / s) := by
          rw [mul_pow, ← pow_mul, mul_comm (k / s) 2, pow_mul]
      _ = M ^ 2 * (1 / 4 : ℝ) ^ (k / s) := by norm_num
  calc ‖(A ^ k * B) * (A ^ k * B)ᵀ‖
      ≤ ‖A ^ k‖ ^ 2 * ‖B‖ ^ 2 := hterm
    _ ≤ (M ^ 2 * (1 / 4 : ℝ) ^ (k / s)) * ‖B‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hAk_sq (sq_nonneg _)
    _ = (M ^ 2 * ‖B‖ ^ 2) * (1 / 4 : ℝ) ^ (k / s) := by ring

/-- `HasSum` convergence of `(A^k B)(A^k B)ᵀ` to `infiniteControllabilityGramian A B`. -/
theorem hasSum_infiniteControllabilityGramian {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSchurStable A) (B : Matrix (Fin n) (Fin m) ℝ) :
    HasSum (fun k : ℕ ↦ (A ^ k * B) * (A ^ k * B)ᵀ) (infiniteControllabilityGramian A B) :=
  (summable_infiniteControllabilityGramian hA B).hasSum

/-- Convergence of finite-horizon Gramians `controllabilityGramian A B N` to
`infiniteControllabilityGramian A B` as `N → ∞`. -/
theorem tendsto_controllabilityGramian_atTop {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSchurStable A) (B : Matrix (Fin n) (Fin m) ℝ) :
    Tendsto (fun N : ℕ ↦ controllabilityGramian A B N) atTop
      (𝓝 (infiniteControllabilityGramian A B)) :=
  (hasSum_infiniteControllabilityGramian hA B).tendsto_sum_nat

/-- Discrete-time controllability Lyapunov equation
$G_\infty - A G_\infty A^{\mathrm{T}} = B B^{\mathrm{T}}$ under Schur stability. -/
theorem infiniteControllabilityGramian_lyapunov {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSchurStable A) (B : Matrix (Fin n) (Fin m) ℝ) :
    infiniteControllabilityGramian A B -
        A * infiniteControllabilityGramian A B * Aᵀ = B * Bᵀ := by
  have hsum := hasSum_infiniteControllabilityGramian hA B
  let f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mulRight ℝ Aᵀ ∘ₗ LinearMap.mulLeft ℝ A
  have hcont : Continuous f := by
    change Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ A * M * Aᵀ)
    fun_prop
  have hmap := hsum.map f hcont
  have hshift : HasSum (fun k : ℕ ↦ (A ^ (k + 1) * B) * (A ^ (k + 1) * B)ᵀ)
      (A * infiniteControllabilityGramian A B * Aᵀ) := by
    refine hmap.congr_fun fun k ↦ ?_
    simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, pow_succ', Matrix.transpose_mul, Matrix.mul_assoc]
  have htail := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.sum_range_one, pow_zero, Matrix.one_mul] at htail
  have heq : A * infiniteControllabilityGramian A B * Aᵀ =
      infiniteControllabilityGramian A B - B * Bᵀ :=
    hshift.unique htail
  rw [heq, sub_sub_cancel]

/-- Positive semidefiniteness of `infiniteControllabilityGramian A B` under Schur stability. -/
theorem posSemidef_infiniteControllabilityGramian {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSchurStable A) (B : Matrix (Fin n) (Fin m) ℝ) :
    (infiniteControllabilityGramian A B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · change IsSelfAdjoint (infiniteControllabilityGramian A B)
    refine (hasSum_infiniteControllabilityGramian hA B).isSelfAdjoint fun k ↦ ?_
    change ((A ^ k * B) * (A ^ k * B)ᵀ)ᴴ = (A ^ k * B) * (A ^ k * B)ᵀ
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  · have hlim := tendsto_controllabilityGramian_atTop hA B
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ star x ⬝ᵥ M.mulVec x) := by
      unfold dotProduct Matrix.mulVec
      fun_prop
    have hq_lim := (hcont.tendsto _).comp hlim
    refine ge_of_tendsto hq_lim (Eventually.of_forall fun N ↦ ?_)
    have hpsdN : (controllabilityGramian A B N).PosSemidef :=
      Matrix.posSemidef_sum (Finset.range N) fun k _ ↦ by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose (A ^ k * B)
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsdN).2 x

/-- State-space similarity congruence for the infinite-horizon controllability Gramian:
$G_\infty(Q A P, Q B) = Q G_\infty(A, B) Q^{\mathrm{T}}$ when $P Q = Q P = I$ (Eq. (4)). -/
theorem infiniteControllabilityGramian_conj {n m : ℕ} {A P Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSchurStable A) (B : Matrix (Fin n) (Fin m) ℝ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    infiniteControllabilityGramian (Q * A * P) (Q * B) =
      Q * infiniteControllabilityGramian A B * Qᵀ := by
  have hpow : ∀ k : ℕ, (Q * A * P) ^ k = Q * A ^ k * P := by
    intro k
    induction k with
    | zero => simp [hQP]
    | succ k ih =>
      calc (Q * A * P) ^ (k + 1)
          = (Q * A * P) ^ k * (Q * A * P) := pow_succ _ k
        _ = (Q * A ^ k * P) * (Q * A * P) := by rw [ih]
        _ = Q * A ^ k * (P * Q) * A * P := by simp only [Matrix.mul_assoc]
        _ = Q * A ^ (k + 1) * P := by
            rw [hPQ]
            simp only [Matrix.mul_one, pow_succ, Matrix.mul_assoc]
  have hA_conj : IsSchurStable (Q * A * P) := by
    rw [isSchurStable_iff] at hA ⊢
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ Q * M * P) := by fun_prop
    have hlim : Tendsto (fun k : ℕ ↦ Q * A ^ k * P) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hA
    exact hlim.congr fun k ↦ (hpow k).symm
  let f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mulRight ℝ Qᵀ ∘ₗ LinearMap.mulLeft ℝ Q
  have hcont : Continuous f := by
    change Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ Q * M * Qᵀ)
    fun_prop
  have hmap := (hasSum_infiniteControllabilityGramian hA B).map f hcont
  have hterm : ∀ k : ℕ,
      f ((A ^ k * B) * (A ^ k * B)ᵀ) =
        ((Q * A * P) ^ k * (Q * B)) * ((Q * A * P) ^ k * (Q * B))ᵀ := by
    intro k
    have hPB : P * (Q * B) = B := by rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    have hL : (Q * A * P) ^ k * (Q * B) = Q * (A ^ k * B) := by
      rw [hpow k, Matrix.mul_assoc, Matrix.mul_assoc, hPB]
    simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, hL, Matrix.transpose_mul]
    rw [Matrix.mul_assoc Q, Matrix.mul_assoc (A ^ k * B), ← Matrix.mul_assoc Q]
  exact (hasSum_infiniteControllabilityGramian hA_conj (Q * B)).unique
    (hmap.congr_fun fun k ↦ (hterm k).symm)

end Gramians

/-! ### 2. Hypersphere volume coefficient -/

section HypersphereVolume

/-- The $n$-dimensional unit-ball volume coefficient $H_n = \pi^{n/2} / \Gamma(n/2 + 1)$
(Eq. (18)). -/
noncomputable def hypersphereVolumeCoeff (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)

/-- Definitional equation for `hypersphereVolumeCoeff`. -/
theorem hypersphereVolumeCoeff_def (n : ℕ) :
    hypersphereVolumeCoeff n = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
  rfl

/-- Strict positivity of $H_n$ for every dimension $n \in \mathbb{N}$. -/
theorem hypersphereVolumeCoeff_pos (n : ℕ) : 0 < hypersphereVolumeCoeff n := by
  rw [hypersphereVolumeCoeff_def]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- Gamma function recursion $\Gamma(s) = (s - 1)\Gamma(s - 1)$ for $s > 1$ (Eq. (19)). -/
theorem gamma_recurrence_of_one_lt {s : ℝ} (hs : 1 < s) :
    Real.Gamma s = (s - 1) * Real.Gamma (s - 1) := by
  have hne : s - 1 ≠ 0 := by linarith
  simpa [sub_add_cancel] using Real.Gamma_add_one hne

/-- Half-integer base value $\Gamma(1/2) = \sqrt{\pi}$ (Eq. (19)). -/
theorem gamma_one_half : Real.Gamma (1 / 2 : ℝ) = √Real.pi :=
  Real.Gamma_one_half_eq

/-- Identification of $H_n$ with the Lebesgue volume of the closed unit ball in
`EuclideanSpace ℝ (Fin n)`. -/
theorem hypersphereVolumeCoeff_eq_volume_closedBall (n : ℕ) :
    hypersphereVolumeCoeff n =
      MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  cases n with
  | zero =>
    have huniv : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0]
    have hvol : (MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))) = 1 := by
      have hmp := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet
      have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ ↦ Set.univ) := by simp
      rw [← hmp, Set.preimage_univ, hpi, MeasureTheory.volume_pi_pi]
      simp
    rw [hypersphereVolumeCoeff_def, huniv, MeasureTheory.Measure.real, hvol, ENNReal.toReal_one]
    simp
  | succ n =>
    rw [MeasureTheory.Measure.real,
      EuclideanSpace.volume_closedBall (ι := Fin (n + 1)) (0 : EuclideanSpace ℝ (Fin (n + 1))) 1]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity), hypersphereVolumeCoeff_def]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    ring_nf

/-- $H_0 = 1$. -/
theorem hypersphereVolumeCoeff_zero : hypersphereVolumeCoeff 0 = 1 := by
  simp [hypersphereVolumeCoeff_def]

/-- $H_1 = 2$. -/
theorem hypersphereVolumeCoeff_one : hypersphereVolumeCoeff 1 = 2 := by
  rw [hypersphereVolumeCoeff_def]
  have hpi : Real.pi ^ ((1 : ℝ) / 2) = √Real.pi := by
    rw [Real.sqrt_eq_rpow]
  have hg : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2) * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [Nat.cast_one, hpi, hg]
  have hpi_ne : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi_ne]

/-- $H_2 = \pi$. -/
theorem hypersphereVolumeCoeff_two : hypersphereVolumeCoeff 2 = Real.pi := by
  rw [hypersphereVolumeCoeff_eq_volume_closedBall, MeasureTheory.Measure.real,
    EuclideanSpace.volume_closedBall_fin_two]
  simp [ENNReal.toReal_ofReal Real.pi_nonneg]

/-- $H_3 = \frac{4}{3}\pi$. -/
theorem hypersphereVolumeCoeff_three : hypersphereVolumeCoeff 3 = 4 / 3 * Real.pi := by
  rw [hypersphereVolumeCoeff_eq_volume_closedBall, MeasureTheory.Measure.real,
    EuclideanSpace.volume_closedBall_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

end HypersphereVolume

/-! ### 3. Symmetric positive-semidefinite square root and controllability ellipsoid -/

section Ellipsoid

/-- The symmetric positive-semidefinite square root $G^{1/2}$ of a positive-semidefinite real
matrix $G \in \mathbb{R}^{n \times n}$, constructed via the spectral theorem for real symmetric
matrices. -/
noncomputable def psdMatrixSqrt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hG.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.diagonal (fun i ↦ Real.sqrt (hG.isHermitian.eigenvalues i)) *
    star (hG.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

private lemma eigenvalues_nonneg_of_posSemidef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosSemidef) (i : Fin n) : 0 ≤ hG.isHermitian.eigenvalues i := by
  rw [hG.isHermitian.eigenvalues_eq i]
  simpa using hG.dotProduct_mulVec_nonneg (⇑(hG.isHermitian.eigenvectorBasis i))

/-- `psdMatrixSqrt G hG` is symmetric. -/
theorem isSymm_psdMatrixSqrt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) :
    (psdMatrixSqrt G hG).IsSymm := by
  unfold psdMatrixSqrt Matrix.IsSymm
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- `psdMatrixSqrt G hG` is positive semidefinite. -/
theorem posSemidef_psdMatrixSqrt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) :
    (psdMatrixSqrt G hG).PosSemidef := by
  unfold psdMatrixSqrt
  have hdiag : (Matrix.diagonal (fun i ↦ Real.sqrt (hG.isHermitian.eigenvalues i))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _
  simpa [Matrix.star_eq_conjTranspose] using
    hdiag.mul_mul_conjTranspose_same
      (hG.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

/-- Squaring `psdMatrixSqrt G hG` recovers `G`. -/
theorem psdMatrixSqrt_mul_self {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) :
    psdMatrixSqrt G hG * psdMatrixSqrt G hG = G := by
  let U : Matrix (Fin n) (Fin n) ℝ :=
    (hG.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := fun i ↦ Real.sqrt (hG.isHermitian.eigenvalues i)
  have hstarU : star U * U = 1 := by
    simp [U]
  have hd_sq : Matrix.diagonal d * Matrix.diagonal d =
      Matrix.diagonal (RCLike.ofReal ∘ hG.isHermitian.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, d]
    split_ifs with hij
    · exact Real.mul_self_sqrt (eigenvalues_nonneg_of_posSemidef hG i)
    · rfl
  have hspec := hG.isHermitian.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hspec
  calc U * Matrix.diagonal d * star U * (U * Matrix.diagonal d * star U)
      = U * (Matrix.diagonal d * ((star U * U) * Matrix.diagonal d)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * star U := by
        rw [hstarU, Matrix.one_mul]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hG.isHermitian.eigenvalues) * star U := by
        rw [hd_sq]
    _ = G := hspec.symm

/-- The determinant of `psdMatrixSqrt G hG` equals $\sqrt{\det G}$. -/
theorem det_psdMatrixSqrt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) :
    (psdMatrixSqrt G hG).det = Real.sqrt G.det := by
  have hnonneg : 0 ≤ (psdMatrixSqrt G hG).det := by
    let U : Matrix (Fin n) (Fin n) ℝ :=
      (hG.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hU : star U * U = 1 := by
      simp [U]
    have hdetU : (star U).det * U.det = 1 := by
      rw [← Matrix.det_mul, hU, Matrix.det_one]
    have hdet_eq :
        (psdMatrixSqrt G hG).det =
          ∏ i : Fin n, Real.sqrt (hG.isHermitian.eigenvalues i) := by
      change
        (U * Matrix.diagonal (fun i ↦ Real.sqrt (hG.isHermitian.eigenvalues i)) * star U).det = _
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      calc U.det * (∏ i, Real.sqrt (hG.isHermitian.eigenvalues i)) * (star U).det
          = ((star U).det * U.det) * ∏ i, Real.sqrt (hG.isHermitian.eigenvalues i) := by ring
        _ = ∏ i, Real.sqrt (hG.isHermitian.eigenvalues i) := by rw [hdetU, one_mul]
    rw [hdet_eq]
    exact Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hsq : (psdMatrixSqrt G hG).det ^ 2 = G.det := by
    rw [sq, ← Matrix.det_mul, psdMatrixSqrt_mul_self]
  rw [← hsq, Real.sqrt_sq hnonneg]

/-- When `G` is positive definite, `psdMatrixSqrt G hG` is positive definite. -/
theorem posDef_psdMatrixSqrt_of_posDef {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosSemidef) (hG_pd : G.PosDef) :
    (psdMatrixSqrt G hG).PosDef := by
  rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective]
  refine ⟨posSemidef_psdMatrixSqrt G hG, fun x y hxy ↦ ?_⟩
  apply hG_pd.mulVec_injective
  calc G *ᵥ x = (psdMatrixSqrt G hG * psdMatrixSqrt G hG) *ᵥ x := by
        rw [psdMatrixSqrt_mul_self]
    _ = psdMatrixSqrt G hG *ᵥ (psdMatrixSqrt G hG *ᵥ x) := by
        rw [Matrix.mulVec_mulVec]
    _ = psdMatrixSqrt G hG *ᵥ (psdMatrixSqrt G hG *ᵥ y) := by
        rw [hxy]
    _ = (psdMatrixSqrt G hG * psdMatrixSqrt G hG) *ᵥ y := by
        rw [Matrix.mulVec_mulVec]
    _ = G *ᵥ y := by
        rw [psdMatrixSqrt_mul_self]

/-- The controllability ellipsoid $E(G) = \{ G^{1/2} z \in \mathbb{R}^n : \|z\|_2 \le 1 \}$
associated with a positive-semidefinite Gramian $G$ (Eq. (3)). -/
noncomputable def controllabilityEllipsoid {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosSemidef) : Set (EuclideanSpace ℝ (Fin n)) :=
  (Matrix.toEuclideanLin (psdMatrixSqrt G hG)) '' Metric.closedBall 0 1

/-- Membership characterization of `controllabilityEllipsoid`. -/
theorem mem_controllabilityEllipsoid_iff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ controllabilityEllipsoid G hG ↔
      ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ 1 ∧
        Matrix.toEuclideanLin (psdMatrixSqrt G hG) z = x := by
  simp [controllabilityEllipsoid, dist_zero_right]

private lemma toEuclideanLin_ofLp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin M z).ofLp = M *ᵥ z.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Quadratic-form characterization $x \in E(G) \iff x^{\mathrm{T}} G^{-1} x \le 1$ when $G$ is
positive definite (repairing Eqs. (24)–(25)). -/
theorem mem_controllabilityEllipsoid_iff_quadForm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosSemidef) (hG_pd : G.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ controllabilityEllipsoid G hG ↔ x.ofLp ⬝ᵥ (G⁻¹ *ᵥ x.ofLp) ≤ 1 := by
  let M := psdMatrixSqrt G hG
  have hM_pd : M.PosDef := posDef_psdMatrixSqrt_of_posDef G hG hG_pd
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit
  have hMM : M * M = G := psdMatrixSqrt_mul_self G hG
  have hG_inv : G⁻¹ = M⁻¹ * M⁻¹ := by
    rw [← hMM, Matrix.mul_inv_rev]
  have hMinv_symm : M⁻¹ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, isSymm_psdMatrixSqrt]
  rw [mem_controllabilityEllipsoid_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz_sq : z.ofLp ⬝ᵥ z.ofLp ≤ 1 := by
      have hnorm : ‖z‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [dotProduct, sq]
      nlinarith [norm_nonneg z]
    rw [toEuclideanLin_ofLp]
    dsimp only [M] at hG_inv hMinv_symm hM_det ⊢
    rw [hG_inv, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hM_det, Matrix.mul_one,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMinv_symm,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mulVec]
    exact hz_sq
  · intro hx
    refine ⟨WithLp.toLp 2 (M⁻¹ *ᵥ x.ofLp), ?_, ?_⟩
    · have hnorm_sq : ‖WithLp.toLp 2 (M⁻¹ *ᵥ x.ofLp)‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hdot : (M⁻¹ *ᵥ x.ofLp) ⬝ᵥ (M⁻¹ *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (G⁻¹ *ᵥ x.ofLp) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMinv_symm,
            Matrix.mulVec_mulVec, ← hG_inv, dotProduct_comm]
        simpa [dotProduct, sq] using hdot.trans_le hx
      nlinarith [norm_nonneg (WithLp.toLp 2 (M⁻¹ *ᵥ x.ofLp))]
    · ext i
      change (Matrix.toEuclideanLin M (WithLp.toLp 2 (M⁻¹ *ᵥ x.ofLp))).ofLp i = x.ofLp i
      rw [toEuclideanLin_ofLp]
      change (M *ᵥ (M⁻¹ *ᵥ x.ofLp)) i = x.ofLp i
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mulVec]

/-- Exact Lebesgue volume of the controllability ellipsoid:
$\mathrm{vol}(E(G)) = H_n \sqrt{\det G}$ (Eq. (17)). -/
theorem volume_controllabilityEllipsoid {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosSemidef) :
    MeasureTheory.volume.real (controllabilityEllipsoid G hG) =
      hypersphereVolumeCoeff n * Real.sqrt G.det := by
  rw [controllabilityEllipsoid, MeasureTheory.Measure.real,
    MeasureTheory.Measure.addHaar_image_linearMap]
  have hdet : LinearMap.det (Matrix.toEuclideanLin (psdMatrixSqrt G hG)) =
      (psdMatrixSqrt G hG).det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  rw [hdet, det_psdMatrixSqrt, abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← MeasureTheory.Measure.real,
    ← hypersphereVolumeCoeff_eq_volume_closedBall, mul_comm]

/-- Determinant transformation under congruence $\overline{G} = Q G Q^{\mathrm{T}}$ with
$P Q = 1$ (Eq. (4)). -/
theorem det_congr_gramian {n : ℕ} (G P Q : Matrix (Fin n) (Fin n) ℝ) (hPQ : P * Q = 1) :
    (Q * G * Qᵀ).det = P.det⁻¹ ^ 2 * G.det := by
  have hdetPQ : P.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  have hdetQ : Q.det = P.det⁻¹ := eq_inv_of_mul_eq_one_right hdetPQ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetQ]
  ring

/-- Ellipsoid volume transformation under similarity coordinate change: for
$\overline{G} = Q G Q^{\mathrm{T}}$ with $P Q = 1$,
$\mathrm{vol}(E(\overline{G})) = |\det P|^{-1} \mathrm{vol}(E(G))$ (Eq. (4)). -/
theorem volume_controllabilityEllipsoid_congr {n : ℕ} (G P Q : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosSemidef) (hG_bar : (Q * G * Qᵀ).PosSemidef) (hPQ : P * Q = 1) :
    MeasureTheory.volume.real (controllabilityEllipsoid (Q * G * Qᵀ) hG_bar) =
      |P.det|⁻¹ * MeasureTheory.volume.real (controllabilityEllipsoid G hG) := by
  rw [volume_controllabilityEllipsoid, volume_controllabilityEllipsoid, det_congr_gramian G P Q hPQ,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_inv]
  ring

private lemma quadForm_conj_eq {n : ℕ} (G Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (Q *ᵥ v) ⬝ᵥ (G *ᵥ (Q *ᵥ v)) = v ⬝ᵥ ((Qᵀ * G * Q) *ᵥ v) := by
  have h1 : Q *ᵥ v = v ᵥ* Qᵀ := by
    rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [h1, ← Matrix.dotProduct_mulVec, ← h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Set-level image transformation $E(Q G Q^{\mathrm{T}}) = Q(E(G))$ for positive-definite $G$
and mutually inverse $P, Q$ (Eq. (4)). -/
theorem controllabilityEllipsoid_congr_of_posDef {n : ℕ} (G P Q : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosSemidef) (hG_pd : G.PosDef) (hG_bar : (Q * G * Qᵀ).PosSemidef)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    controllabilityEllipsoid (Q * G * Qᵀ) hG_bar =
      (Matrix.toEuclideanLin Q) '' controllabilityEllipsoid G hG := by
  have hQ_inv : Q⁻¹ = P := Matrix.inv_eq_right_inv hQP
  have hQt_inv : Qᵀ⁻¹ = Pᵀ := by
    rw [← Matrix.transpose_nonsing_inv, hQ_inv]
  have hG_bar_pd : (Q * G * Qᵀ).PosDef := by
    have h := hG_pd.mul_mul_conjTranspose_same (fun x y hxy ↦ by
      have h1 : (x ᵥ* Q) ᵥ* P = (y ᵥ* Q) ᵥ* P := congrArg (· ᵥ* P) hxy
      rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hQP,
        Matrix.vecMul_one, Matrix.vecMul_one] at h1)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hbar_inv : (Q * G * Qᵀ)⁻¹ = Pᵀ * G⁻¹ * P := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hQt_inv, hQ_inv, Matrix.mul_assoc]
  ext y
  rw [mem_controllabilityEllipsoid_iff_quadForm _ hG_bar hG_bar_pd]
  simp only [Set.mem_image, mem_controllabilityEllipsoid_iff_quadForm _ hG hG_pd]
  constructor
  · intro hy
    refine ⟨Matrix.toEuclideanLin P y, ?_, ?_⟩
    · rw [toEuclideanLin_ofLp, quadForm_conj_eq, ← hbar_inv]
      exact hy
    · ext i
      rw [toEuclideanLin_ofLp, toEuclideanLin_ofLp, Matrix.mulVec_mulVec,
        hQP, Matrix.one_mulVec]
  · rintro ⟨x, hx, rfl⟩
    rw [toEuclideanLin_ofLp, hbar_inv, quadForm_conj_eq]
    have hmat : Qᵀ * (Pᵀ * G⁻¹ * P) * Q = G⁻¹ := by
      calc Qᵀ * (Pᵀ * G⁻¹ * P) * Q
          = ((Qᵀ * Pᵀ) * G⁻¹) * (P * Q) := by simp only [Matrix.mul_assoc]
        _ = ((P * Q)ᵀ * G⁻¹) * (P * Q) := by rw [Matrix.transpose_mul]
        _ = G⁻¹ := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [hmat]

end Ellipsoid

/-! ### 4. Pick kernel matrix and deconstructed analytical volume/shape/size factors -/

section Factors

/-- The Pick (Szegő) kernel matrix `[(1 - x i * y j)⁻¹]` (Eq. (8)). -/
def pickMatrix {n : ℕ} {R : Type*} [Mul R] [One R] [Sub R] [Inv R]
    (x y : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (1 - x i * y j)⁻¹

/-- Entrywise evaluation of `pickMatrix`. -/
theorem pickMatrix_apply {n : ℕ} {R : Type*} [Mul R] [One R] [Sub R] [Inv R]
    (x y : Fin n → R) (i j : Fin n) :
    pickMatrix x y i j = (1 - x i * y j)⁻¹ := by
  rfl

/-- The diagonal-system Pick determinant factor
$F_\infty^{\lambda_1, \dots, \lambda_n} = \det\left[(1 - \lambda_i \lambda_j)^{-1}\right]$
(Eq. (8)). -/
noncomputable def realPickDetFactor {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  (pickMatrix lam lam).det

/-- Definitional equation for `realPickDetFactor`. -/
theorem realPickDetFactor_def {n : ℕ} (lam : Fin n → ℝ) :
    realPickDetFactor lam = (pickMatrix lam lam).det := by
  rfl

/-- Two-dimensional section shape factor
$F_{1, i, j} = \left|\frac{\lambda_j - \lambda_i}{1 - \lambda_i \lambda_j}\right|$ (Eq. (26)). -/
noncomputable def sectionShapeFactor2D {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) : ℝ :=
  |(lam j - lam i) / (1 - lam i * lam j)|

/-- Definitional equation for `sectionShapeFactor2D`. -/
theorem sectionShapeFactor2D_def {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) :
    sectionShapeFactor2D lam i j = |(lam j - lam i) / (1 - lam i * lam j)| := by
  rfl

/-- Ellipsoid shape / eigenvalue evenness factor
$F_1 = \left|\prod_{1 \le i < j \le n}
\frac{\lambda_j - \lambda_i}{1 - \lambda_i \lambda_j}\right|$ (Eq. (22)). -/
noncomputable def ellipsoidShapeFactor {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  |∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) / (1 - lam i * lam j)|

/-- Definitional equation for `ellipsoidShapeFactor`. -/
theorem ellipsoidShapeFactor_def {n : ℕ} (lam : Fin n → ℝ) :
    ellipsoidShapeFactor lam =
      |∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) / (1 - lam i * lam j)| := by
  rfl

/-- Directional size / circumscribed hypercube half-side-length factor
$F_{2, i} = \frac{|q_i B|}{\sqrt{1 - \lambda_i^2}}$ (Eq. (23)). -/
noncomputable def directionalSizeFactor {n : ℕ} (lam qB : Fin n → ℝ) (i : Fin n) : ℝ :=
  |qB i| / Real.sqrt (1 - lam i ^ 2)

/-- Definitional equation for `directionalSizeFactor`. -/
theorem directionalSizeFactor_def {n : ℕ} (lam qB : Fin n → ℝ) (i : Fin n) :
    directionalSizeFactor lam qB i = |qB i| / Real.sqrt (1 - lam i ^ 2) := by
  rfl

/-- Complex-eigenvalue 2D section shape factor
$F_{1, i, j}^{\mathbb{C}} =
\frac{\|\lambda_j - \lambda_i\|}{\|1 - \lambda_i \overline{\lambda_j}\|}$
(Hermitian form of Eq. (31)). -/
noncomputable def complexSectionShapeFactor2D {n : ℕ} (lam : Fin n → ℂ) (i j : Fin n) : ℝ :=
  ‖lam j - lam i‖ / ‖1 - lam i * star (lam j)‖

/-- Definitional equation for `complexSectionShapeFactor2D`. -/
theorem complexSectionShapeFactor2D_def {n : ℕ} (lam : Fin n → ℂ) (i j : Fin n) :
    complexSectionShapeFactor2D lam i j = ‖lam j - lam i‖ / ‖1 - lam i * star (lam j)‖ := by
  rfl

/-- Complex-eigenvalue ellipsoid shape factor
$F_1^{\mathbb{C}} = \prod_{1 \le i < j \le n}
\frac{\|\lambda_j - \lambda_i\|}{\|1 - \lambda_i \overline{\lambda_j}\|}$
(Hermitian form of Eq. (29)). -/
noncomputable def complexEllipsoidShapeFactor {n : ℕ} (lam : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, complexSectionShapeFactor2D lam i j

/-- Definitional equation for `complexEllipsoidShapeFactor`. -/
theorem complexEllipsoidShapeFactor_def {n : ℕ} (lam : Fin n → ℂ) :
    complexEllipsoidShapeFactor lam =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, complexSectionShapeFactor2D lam i j := by
  rfl

/-- Complex-eigenvalue directional size factor
$F_{2, i}^{\mathbb{C}} = \frac{\|q_i B\|}{\sqrt{1 - \|\lambda_i\|^2}}$ (Eq. (30)). -/
noncomputable def complexDirectionalSizeFactor {n : ℕ} (lam qB : Fin n → ℂ) (i : Fin n) : ℝ :=
  ‖qB i‖ / Real.sqrt (1 - ‖lam i‖ ^ 2)

/-- Definitional equation for `complexDirectionalSizeFactor`. -/
theorem complexDirectionalSizeFactor_def {n : ℕ} (lam qB : Fin n → ℂ) (i : Fin n) :
    complexDirectionalSizeFactor lam qB i = ‖qB i‖ / Real.sqrt (1 - ‖lam i‖ ^ 2) := by
  rfl

/-- The literal expression written in Eq. (27) of `arXiv:2004.05528v1` without complex
conjugation on $\lambda_j$ in $1 - \lambda_i \lambda_j$. -/
noncomputable def paperComplexDetFormula {n : ℕ} (lam qB : Fin n → ℂ) (detP : ℂ) : ℂ :=
  (detP * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) / (1 - lam i * lam j)) ^ 2 *
    ∏ i : Fin n, (qB i) ^ 2 / ((1 - ‖lam i‖ ^ 2 : ℝ) : ℂ)

/-- Definitional equation for `paperComplexDetFormula`. -/
theorem paperComplexDetFormula_def {n : ℕ} (lam qB : Fin n → ℂ) (detP : ℂ) :
    paperComplexDetFormula lam qB detP =
      (detP * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) / (1 - lam i * lam j)) ^ 2 *
        ∏ i : Fin n, (qB i) ^ 2 / ((1 - ‖lam i‖ ^ 2 : ℝ) : ℂ) := by
  rfl

end Factors

end Papers.arxiv_2004_05528
