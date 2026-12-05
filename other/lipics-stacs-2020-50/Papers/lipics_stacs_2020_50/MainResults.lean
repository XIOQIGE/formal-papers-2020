module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and Pedro
   Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.TraceMethodMain
public import Papers.lipics_stacs_2020_50.QuantumAndExamples
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Main Theorems: Spectra, SDP Values, Forrelation, Sort₄ Threshold, and Source Notes

This module assembles the headline results of the paper from the Ihara–Bass spectral transfer
(`SpectralTransfer.lean`), the Gaussian-wave SDP witness construction (`RandomLifts.lean`), and the
trace-method nomadic spectral radius bound (`TraceMethodMain.lean`):

1. **Theorem 23 / Theorem 46** (`prob_maxEigenvalue_gt_le`, `prob_minEigenvalue_lt_le`,
   `instanceAdjMatrix_spectrum_whp`): concentration of all eigenvalues of `instanceAdjMatrix A H ξ`
   within `[λ₁ + λ₂ - r_X - ε, λ₁ + λ₂ + r_X + ε]` whp under the sharp multiplicity thresholds
   `(c - 1) λ₁ ≥ -λ₂` (upper edge) and `(c - 1) (-λ₂) ≥ λ₁` (lower edge);
2. **Theorem 88** (`sdp_trace_bounds_whp`): tight whp upper and lower bounds on the SDP trace
   optimum over PSD unit-diagonal matrices with exact vertex-count factor `|V(I_n)| = r · n`;
3. **Theorem 25** (`sdpVal_and_eigVal_concentrate_whp`): simultaneous whp concentration of
   `SDP(I_n)` and `EIG(I_n)` around `(λ₁ + λ₂ + r_X) / (c (-λ₁ λ₂))`;
4. **Theorem 2** (`forrelation_sdp_eig_whp`): specialization to random `c`-constraint-regular
   `Forrelation_k` CSPs (`2 √(c - 1) / (c · 2^{k/2}) ± ε`);
5. **Theorem 1** (`sort4_sdp_threshold_unsat`, `sort4_sdp_threshold_sat`, `sort4_sdp_c_eq_one`):
   the exact SDP-satisfiability threshold at `c = 4 + 2√2` for random `c`-constraint-regular
   `Sort_4` CSPs (`c ≥ 7` certified unsatisfiable by `EIG`, `1 ≤ c ≤ 6` SDP-value strictly `> 1`);
6. **Joint non-vacuity witnesses** and **compiling Case-1 counterexample theorems** documenting the
   sharp repairs recorded in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators Matrix RealInnerProductSpace
open Matrix Filter Topology TwoXORInstance

/-! ### Helper bridges between Hermitian eigenvalues, determinants, and spectral radius -/

/-- Every eigenvalue of a finite real Hermitian matrix is a root of `det (A - μ I) = 0`. -/
private theorem isHermitian_eigenvalue_det_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (i : α) :
    (M - hM.eigenvalues i • (1 : Matrix α α ℝ)).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  let v : α → ℝ := (hM.eigenvectorBasis i).ofLp
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have hzero : hM.eigenvectorBasis i = 0 := by ext k; exact congr_fun h0 k
    simp [hzero] at hnorm
  refine ⟨v, hv_ne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hM.mulVec_eigenvectorBasis i,
    sub_self]

/-- Any real root `μ` of `det (μ I - B) = 0` satisfies `|μ| ≤ matrixSpectralRadius B`. -/
private theorem abs_le_matrixSpectralRadius_of_det_zero {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℝ} {μ : ℝ} (hdet : (μ • (1 : Matrix α α ℝ) - B).det = 0) :
    |μ| ≤ matrixSpectralRadius B := by
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hBv : B *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq.symm
  let vC : α → ℂ := fun i ↦ (v i : ℂ)
  have hvC_ne : vC ≠ 0 := fun h ↦ hv_ne (funext fun i ↦ Complex.ofReal_injective (congr_fun h i))
  have hBvC : B.map Complex.ofReal *ᵥ vC = (μ : ℂ) • vC := by
    ext i
    have hi := congr_fun hBv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, vC] at hi ⊢
    rw [← Complex.ofReal_mul, ← hi]
    simp
  have hnorm := norm_le_matrixSpectralRadius_of_eigenvector hvC_ne hBvC
  simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm

/-- Sum of `randomSignedLiftPMF ν n` over all `(H, ξ)` equals `1`. -/
private theorem sum_randomSignedLiftPMF_toReal {r c : ℕ}
    (ν : Fin c → PMF (Fin r → ℤˣ)) (n : ℕ) :
    ∑ p : ConstraintLift r c n × SignAssignment r c n,
      (randomSignedLiftPMF ν n p).toReal = 1 := by
  have hsum := (randomSignedLiftPMF ν n).tsum_coe
  rw [tsum_fintype] at hsum
  rw [← ENNReal.toReal_sum (fun p _ ↦ (randomSignedLiftPMF ν n).apply_ne_top p), hsum,
    ENNReal.toReal_one]

/-- Union bound for two events under `randomSignedLiftPMF ν n`: if `P → 1` and `Q → 1`, then
`P ∧ Q → 1`. -/
private theorem tendsto_prob_and_one {r c : ℕ} {ν : Fin c → PMF (Fin r → ℤˣ)}
    {P Q : ∀ n, ConstraintLift r c n × SignAssignment r c n → Prop}
    [∀ n, DecidablePred (P n)] [∀ n, DecidablePred (Q n)]
    (hP : Tendsto (fun n ↦ ∑ p, if P n p then (randomSignedLiftPMF ν n p).toReal else 0)
      atTop (𝓝 1))
    (hQ : Tendsto (fun n ↦ ∑ p, if Q n p then (randomSignedLiftPMF ν n p).toReal else 0)
      atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∑ p, if P n p ∧ Q n p then (randomSignedLiftPMF ν n p).toReal else 0)
      atTop (𝓝 1) := by
  have hlb : Tendsto (fun n ↦
      (∑ p, if P n p then (randomSignedLiftPMF ν n p).toReal else 0) +
      (∑ p, if Q n p then (randomSignedLiftPMF ν n p).toReal else 0) - 1) atTop (𝓝 1) := by
    have h1 := (hP.add hQ).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [show (1 : ℝ) + 1 - 1 = 1 by norm_num] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb tendsto_const_nhds
    (Filter.Eventually.of_forall fun n ↦ ?_) (Filter.Eventually.of_forall fun n ↦ ?_)
  · have htot := sum_randomSignedLiftPMF_toReal ν n
    have hsum_le :
        (∑ p, if P n p then (randomSignedLiftPMF ν n p).toReal else 0) +
        (∑ p, if Q n p then (randomSignedLiftPMF ν n p).toReal else 0) ≤
        (∑ p, if P n p ∧ Q n p then (randomSignedLiftPMF ν n p).toReal else 0) +
        (∑ p, (randomSignedLiftPMF ν n p).toReal) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hnn : 0 ≤ (randomSignedLiftPMF ν n p).toReal := ENNReal.toReal_nonneg
      by_cases hp : P n p <;> by_cases hq : Q n p <;> simp [hp, hq, hnn]
    linarith
  · calc _ ≤ ∑ p, (randomSignedLiftPMF ν n p).toReal :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      _ = 1 := sum_randomSignedLiftPMF_toReal ν n

/-- Complement relation: if `Pr[¬ P] → 0` then `Pr[P] → 1`. -/
private theorem tendsto_prob_one_of_compl_zero {r c : ℕ} {ν : Fin c → PMF (Fin r → ℤˣ)}
    {P : ∀ n, ConstraintLift r c n × SignAssignment r c n → Prop}
    [∀ n, DecidablePred (P n)]
    (hcompl : Tendsto (fun n ↦ ∑ p, if ¬ P n p then (randomSignedLiftPMF ν n p).toReal else 0)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ p, if P n p then (randomSignedLiftPMF ν n p).toReal else 0)
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun n ↦ 1 - ∑ p, if ¬ P n p then (randomSignedLiftPMF ν n p).toReal else 0)
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hcompl
  refine h1.congr fun n ↦ ?_
  have hadd : (∑ p, if P n p then (randomSignedLiftPMF ν n p).toReal else 0) +
      (∑ p, if ¬ P n p then (randomSignedLiftPMF ν n p).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_randomSignedLiftPMF_toReal ν n]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : P n p <;> simp [hp]
  linarith

/-! ### Theorem 23 / Theorem 46: Spectrum of random signed two-eigenvalue additive lifts -/

/-- **Theorem 23 / Theorem 46 (upper spectral edge, quantitative `O(1 / n^{99/100})`)**:
Under the sharp multiplicity threshold `(c - 1) λ₁ ≥ -λ₂` (equivalently `c · m₂ ≥ r`),
`Pr[λ_max(A_{I_n}) ≥ λ₁ + λ₂ + r_X + ε] ≤ C_prob / n^{99/100}`. -/
theorem prob_maxEigenvalue_ge_le {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hc : 2 ≤ c) (hr : 1 ≤ r)
    (h1pos : 0 < lam₁) (h2neg : lam₂ < 0) (hthresh : -lam₂ ≤ ((c : ℝ) - 1) * lam₁)
    {ν : Fin c → PMF (Fin r → ℤˣ)} (hν : IsEdgeUniformNegationLaw A ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_prob : ℝ, 0 < C_prob ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
      (∑ p : ConstraintLift r c n × SignAssignment r c n,
        @ite ℝ (lam₁ + lam₂ + rX lam₁ lam₂ c + ε ≤
          maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2))
          (Classical.propDecidable _)
          (randomSignedLiftPMF ν n p).toReal
          0) ≤ C_prob / ((n : ℝ) ^ (99 / 100 : ℝ)) := by
  classical
  let α := alphaGr lam₁ lam₂ c
  have hα_pos : 0 < α := by
    rw [show α = ((c : ℝ) - 1) * (-(lam₁ * lam₂)) from alphaGr_eq lam₁ lam₂ c]
    have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    have hneg : 0 < -(lam₁ * lam₂) := by nlinarith
    exact mul_pos hc1 hneg
  let δ : ℝ := (ε + Real.sqrt (4 * ε * Real.sqrt α + ε ^ 2)) / 2
  have hδ_pos : 0 < δ := by
    have : 0 ≤ Real.sqrt (4 * ε * Real.sqrt α + ε ^ 2) := Real.sqrt_nonneg _
    dsimp [δ]; linarith
  obtain ⟨C_prob, hC_pos, hC⟩ := prob_nomadicSpectralRadius_twoEig_ge_le hA hpm hc hν hδ_pos
  refine ⟨C_prob, hC_pos, fun n hn ↦ ?_⟩
  have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  refine (Finset.sum_le_sum fun p _ ↦ ?_).trans (hC n hn)
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    let hM := instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2
    obtain ⟨i, hi⟩ := exists_eigenvalue_eq_maxEigenvalue hM
    have hdet := isHermitian_eigenvalue_det_zero hM i
    have hgt : lam₁ + lam₂ + 2 * Real.sqrt α < hM.eigenvalues i := by
      rw [hi]; dsimp [α]; rw [← rX_eq]; linarith
    obtain ⟨hμ_gt, hμ_det⟩ := exists_nomadic_eigenvalue_of_adj_gt hA hc h1pos h2neg hthresh p.1 p.2
      hdet hgt
    have hgap := nomadic_eigenvalue_gap_lower hα_pos hε
      (d := hM.eigenvalues i - (lam₁ + lam₂)) (by rw [hi]; dsimp [α]; rw [← rX_eq]; linarith)
    have hμ_abs := abs_le_matrixSpectralRadius_of_det_zero hμ_det
    have hμ_nn : 0 ≤ ((hM.eigenvalues i - (lam₁ + lam₂)) +
        Real.sqrt ((hM.eigenvalues i - (lam₁ + lam₂)) ^ 2 - 4 * α)) / 2 := by
      have : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
      linarith
    rw [abs_of_nonneg hμ_nn] at hμ_abs
    dsimp [α, δ] at hgap hμ_abs ⊢
    linarith
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- **Theorem 23 / Theorem 46 (lower spectral edge, quantitative `O(1 / n^{99/100})`)**:
Under the sharp multiplicity threshold `(c - 1) (-λ₂) ≥ λ₁` (equivalently `c · m₁ ≥ r`),
`Pr[λ_min(A_{I_n}) ≤ λ₁ + λ₂ - r_X - ε] ≤ C_prob / n^{99/100}`. -/
theorem prob_minEigenvalue_le_le {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hc : 2 ≤ c) (hr : 1 ≤ r)
    (h1pos : 0 < lam₁) (h2neg : lam₂ < 0) (hthresh : lam₁ ≤ ((c : ℝ) - 1) * (-lam₂))
    {ν : Fin c → PMF (Fin r → ℤˣ)} (hν : IsEdgeUniformNegationLaw A ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_prob : ℝ, 0 < C_prob ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
      (∑ p : ConstraintLift r c n × SignAssignment r c n,
        @ite ℝ (minEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2) ≤
          lam₁ + lam₂ - rX lam₁ lam₂ c - ε)
          (Classical.propDecidable _)
          (randomSignedLiftPMF ν n p).toReal
          0) ≤ C_prob / ((n : ℝ) ^ (99 / 100 : ℝ)) := by
  classical
  let α := alphaGr lam₁ lam₂ c
  have hα_pos : 0 < α := by
    rw [show α = ((c : ℝ) - 1) * (-(lam₁ * lam₂)) from alphaGr_eq lam₁ lam₂ c]
    have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    have hneg : 0 < -(lam₁ * lam₂) := by nlinarith
    exact mul_pos hc1 hneg
  let δ : ℝ := (ε + Real.sqrt (4 * ε * Real.sqrt α + ε ^ 2)) / 2
  have hδ_pos : 0 < δ := by
    have : 0 ≤ Real.sqrt (4 * ε * Real.sqrt α + ε ^ 2) := Real.sqrt_nonneg _
    dsimp [δ]; linarith
  obtain ⟨C_prob, hC_pos, hC⟩ := prob_nomadicSpectralRadius_twoEig_ge_le hA hpm hc hν hδ_pos
  refine ⟨C_prob, hC_pos, fun n hn ↦ ?_⟩
  have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  refine (Finset.sum_le_sum fun p _ ↦ ?_).trans (hC n hn)
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    let hM := instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2
    obtain ⟨i, hi⟩ := exists_eigenvalue_eq_minEigenvalue hM
    have hdet := isHermitian_eigenvalue_det_zero hM i
    have hlt : hM.eigenvalues i < lam₁ + lam₂ - 2 * Real.sqrt α := by
      rw [hi]; dsimp [α]; rw [← rX_eq]; linarith
    obtain ⟨hμ_lt, hμ_det⟩ := exists_nomadic_eigenvalue_of_adj_lt hA hc h1pos h2neg hthresh p.1 p.2
      hdet hlt
    have hgap := nomadic_eigenvalue_gap_upper hα_pos hε
      (d := hM.eigenvalues i - (lam₁ + lam₂)) (by rw [hi]; dsimp [α]; rw [← rX_eq]; linarith)
    have hμ_abs := abs_le_matrixSpectralRadius_of_det_zero hμ_det
    have hμ_neg : ((hM.eigenvalues i - (lam₁ + lam₂)) -
        Real.sqrt ((hM.eigenvalues i - (lam₁ + lam₂)) ^ 2 - 4 * α)) / 2 ≤ 0 := by
      have : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
      linarith
    rw [abs_of_nonpos hμ_neg] at hμ_abs
    dsimp [α, δ] at hgap hμ_abs ⊢
    linarith
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- **Theorem 23 / Theorem 46 (two-sided spectral containment whp)**:
Under both sharp multiplicity thresholds `(c - 1) λ₁ ≥ -λ₂` and `(c - 1) (-λ₂) ≥ λ₁`, with
probability `1 - o_n(1)` every eigenvalue of `instanceAdjMatrix A H ξ` lies in
`(λ₁ + λ₂ - r_X - ε, λ₁ + λ₂ + r_X + ε)`. -/
theorem instanceAdjMatrix_spectrum_whp {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hc : 2 ≤ c) (hr : 1 ≤ r)
    (h1pos : 0 < lam₁) (h2neg : lam₂ < 0)
    (hthresh_hi : -lam₂ ≤ ((c : ℝ) - 1) * lam₁)
    (hthresh_lo : lam₁ ≤ ((c : ℝ) - 1) * (-lam₂))
    {ν : Fin c → PMF (Fin r → ℤˣ)} (hν : IsEdgeUniformNegationLaw A ν)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ∑ p : ConstraintLift r c n × SignAssignment r c n,
        @ite ℝ (∀ i : Fin r × Fin n,
          lam₁ + lam₂ - rX lam₁ lam₂ c - ε <
            (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i ∧
          (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i <
            lam₁ + lam₂ + rX lam₁ lam₂ c + ε)
          (Classical.propDecidable _)
          (randomSignedLiftPMF ν n p).toReal
          0) atTop (𝓝 1) := by
  classical
  obtain ⟨Chi, _, hChi⟩ := prob_maxEigenvalue_ge_le hA hpm hc hr h1pos h2neg hthresh_hi hν hε
  obtain ⟨Clo, _, hClo⟩ := prob_minEigenvalue_le_le hA hpm hc hr h1pos h2neg hthresh_lo hν hε
  refine (tendsto_prob_one_of_compl_zero (ν := ν)
    (P := fun n p ↦ ∀ i : Fin r × Fin n,
      lam₁ + lam₂ - rX lam₁ lam₂ c - ε <
        (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i ∧
      (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i <
        lam₁ + lam₂ + rX lam₁ lam₂ c + ε) ?_).congr fun n ↦
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (Chi + Clo) / (n : ℝ) ^ (99 / 100 : ℝ)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    have hnn : 0 ≤ ∑ p : ConstraintLift r c n × SignAssignment r c n,
        if ¬ ∀ i : Fin r × Fin n,
          lam₁ + lam₂ - rX lam₁ lam₂ c - ε <
            (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i ∧
          (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i <
            lam₁ + lam₂ + rX lam₁ lam₂ c + ε
        then (randomSignedLiftPMF ν n p).toReal else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    rw [Real.norm_of_nonneg hnn]
    have hsub : (∑ p : ConstraintLift r c n × SignAssignment r c n,
          if ¬ ∀ i : Fin r × Fin n,
            lam₁ + lam₂ - rX lam₁ lam₂ c - ε <
              (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i ∧
            (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i <
              lam₁ + lam₂ + rX lam₁ lam₂ c + ε
          then (randomSignedLiftPMF ν n p).toReal else 0) ≤
        (∑ p : ConstraintLift r c n × SignAssignment r c n,
          if lam₁ + lam₂ + rX lam₁ lam₂ c + ε ≤
            maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2)
          then (randomSignedLiftPMF ν n p).toReal else 0) +
        (∑ p : ConstraintLift r c n × SignAssignment r c n,
          if minEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2) ≤
            lam₁ + lam₂ - rX lam₁ lam₂ c - ε
          then (randomSignedLiftPMF ν n p).toReal else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hnn_p : 0 ≤ (randomSignedLiftPMF ν n p).toReal := ENNReal.toReal_nonneg
      by_cases hall : ∀ i : Fin r × Fin n,
          lam₁ + lam₂ - rX lam₁ lam₂ c - ε <
            (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i ∧
          (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i <
            lam₁ + lam₂ + rX lam₁ lam₂ c + ε
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd hall h]
        refine add_nonneg ?_ ?_ <;> (split_ifs <;> [exact hnn_p; exact le_rfl])
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
        push Not at hall
        obtain ⟨i, hi⟩ := hall
        by_cases hlo : (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i
            ≤ lam₁ + lam₂ - rX lam₁ lam₂ c - ε
        · have hmin : minEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2)
              ≤ lam₁ + lam₂ - rX lam₁ lam₂ c - ε :=
            (minEigenvalue_le _ i).trans hlo
          simp only [hmin, ↓reduceIte]; split_ifs <;> linarith
        · have hhi : lam₁ + lam₂ + rX lam₁ lam₂ c + ε ≤
              (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i :=
            hi (lt_of_not_ge hlo)
          have hmax : lam₁ + lam₂ + rX lam₁ lam₂ c + ε ≤
              maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2) :=
            hhi.trans (le_maxEigenvalue _ i)
          simp only [hmax, ↓reduceIte]; split_ifs <;> linarith
    calc _ ≤ Chi / (n : ℝ) ^ (99 / 100 : ℝ) + Clo / (n : ℝ) ^ (99 / 100 : ℝ) :=
          hsub.trans (add_le_add (hChi n hn) (hClo n hn))
      _ = (Chi + Clo) / (n : ℝ) ^ (99 / 100 : ℝ) := by ring
  · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (99 / 100 : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).inv_tendsto_atTop.comp
        tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using h0.const_mul (Chi + Clo)

/-! ### Theorem 88: SDP trace concentration (with exact vertex count `|V(I_n)| = r · n`) -/

/-- **Theorem 88** (with exact vertex count `|V(I_n)| = r · n` and sharp multiplicity thresholds):
With probability `1 - o_n(1)` over `(H, ξ) ~ randomSignedLiftPMF ν n`:
1. Every PSD unit-diagonal matrix `X` satisfies
   `(λ₁ + λ₂ - r_X - ε)(r n) ≤ tr(A_n X) ≤ (λ₁ + λ₂ + r_X + ε)(r n)`;
2. There exist PSD unit-diagonal matrices `M₊, M₋` achieving
   `tr(A_n M₊) ≥ (λ₁ + λ₂ + r_X - ε)(r n)` and `tr(A_n M₋) ≤ (λ₁ + λ₂ - r_X + ε)(r n)`. -/
theorem sdp_trace_bounds_whp {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hc : 2 ≤ c) (hr : 1 ≤ r)
    (h1pos : 0 < lam₁) (h2neg : lam₂ < 0)
    (hthresh_hi : -lam₂ ≤ ((c : ℝ) - 1) * lam₁)
    (hthresh_lo : lam₁ ≤ ((c : ℝ) - 1) * (-lam₂))
    {ν : Fin c → PMF (Fin r → ℤˣ)} (hν : IsEdgeUniformNegationLaw A ν)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ∑ p : ConstraintLift r c n × SignAssignment r c n,
        @ite ℝ ((∀ X : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ,
              X.PosSemidef → (∀ u, X u u = 1) →
              (lam₁ + lam₂ - rX lam₁ lam₂ c - ε) * ((r * n : ℕ) : ℝ) ≤
                (instanceAdjMatrix A p.1 p.2 * X).trace ∧
              (instanceAdjMatrix A p.1 p.2 * X).trace ≤
                (lam₁ + lam₂ + rX lam₁ lam₂ c + ε) * ((r * n : ℕ) : ℝ)) ∧
            (∃ M_pos M_neg : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ,
              M_pos.PosSemidef ∧ (∀ u, M_pos u u = 1) ∧
              (lam₁ + lam₂ + rX lam₁ lam₂ c - ε) * ((r * n : ℕ) : ℝ) ≤
                (instanceAdjMatrix A p.1 p.2 * M_pos).trace ∧
              M_neg.PosSemidef ∧ (∀ u, M_neg u u = 1) ∧
              (instanceAdjMatrix A p.1 p.2 * M_neg).trace ≤
                (lam₁ + lam₂ - rX lam₁ lam₂ c + ε) * ((r * n : ℕ) : ℝ)))
          (Classical.propDecidable _)
          (randomSignedLiftPMF ν n p).toReal
          0) atTop (𝓝 1) := by
  classical
  have hspec := instanceAdjMatrix_spectrum_whp hA hpm hc hr h1pos h2neg hthresh_hi hthresh_lo hν hε
  have hwit := exists_sdp_witness_whp hA hpm hc hr ν hε
  have hwit' : Tendsto (fun n : ℕ ↦
      ∑ p : ConstraintLift r c n × SignAssignment r c n,
        if (∃ M_pos M_neg : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ,
            M_pos.PosSemidef ∧ (∀ u, M_pos u u = 1) ∧
            (lam₁ + lam₂ + rX lam₁ lam₂ c - ε) * ((r * n : ℕ) : ℝ) ≤
              (instanceAdjMatrix A p.1 p.2 * M_pos).trace ∧
            M_neg.PosSemidef ∧ (∀ u, M_neg u u = 1) ∧
            (instanceAdjMatrix A p.1 p.2 * M_neg).trace ≤
              (lam₁ + lam₂ - rX lam₁ lam₂ c + ε) * ((r * n : ℕ) : ℝ))
        then (randomSignedLiftPMF ν n p).toReal else 0) atTop (𝓝 1) := by
    refine hwit.congr fun n ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [decide_eq_true_eq]
  have hspec' : Tendsto (fun n : ℕ ↦
      ∑ p : ConstraintLift r c n × SignAssignment r c n,
        if ∀ i : Fin r × Fin n,
          lam₁ + lam₂ - rX lam₁ lam₂ c - ε <
            (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i ∧
          (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2).eigenvalues i <
            lam₁ + lam₂ + rX lam₁ lam₂ c + ε
        then (randomSignedLiftPMF ν n p).toReal else 0) atTop (𝓝 1) :=
    hspec.congr fun n ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  have hcomb := tendsto_prob_and_one hspec' hwit'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomb tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun n ↦ ?_)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      refine ⟨fun X hX hXdiag ↦ ?_, h1.2⟩
      let hM := instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2
      have hcard : (Fintype.card (Fin r × Fin n) : ℝ) = ((r * n : ℕ) : ℝ) := by
        simp [Fintype.card_prod]
      have hhi := sdp_trace_le_card_mul_maxEigenvalue hM hX hXdiag
      have hlo := card_mul_minEigenvalue_le_sdp_trace hM hX hXdiag
      obtain ⟨iMax, hiMax⟩ := exists_eigenvalue_eq_maxEigenvalue hM
      obtain ⟨iMin, hiMin⟩ := exists_eigenvalue_eq_minEigenvalue hM
      have hmax_lt : maxEigenvalue hM < lam₁ + lam₂ + rX lam₁ lam₂ c + ε :=
        hiMax ▸ (h1.1 iMax).2
      have hmin_gt : lam₁ + lam₂ - rX lam₁ lam₂ c - ε < minEigenvalue hM :=
        hiMin ▸ (h1.1 iMin).1
      rw [hcard] at hhi hlo
      have hrn_nn : (0 : ℝ) ≤ ((r * n : ℕ) : ℝ) := Nat.cast_nonneg _
      exact ⟨by nlinarith, by nlinarith⟩
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · calc _ ≤ ∑ p, (randomSignedLiftPMF ν n p).toReal :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      _ = 1 := sum_randomSignedLiftPMF_toReal ν n

/-! ### Theorem 25: SDP and EIG values of random two-eigenvalue 2XOR CSPs -/

/-- **Theorem 25**: For any `c ≥ 2` two-eigenvalue `±1`-weighted atoms `A` with `λ₂ < 0 < λ₁`,
under the sharp upper multiplicity threshold `(c - 1) λ₁ ≥ -λ₂` and any 1-wise edge-uniform
negation law `ν`, both `SDP(I_n)` and `EIG(I_n)` concentrate within `± ε` of
`(λ₁ + λ₂ + 2 √((c - 1)(-λ₁ λ₂))) / (c (-λ₁ λ₂))` with probability `1 - o_n(1)`. -/
theorem sdpVal_and_eigVal_concentrate_whp {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hc : 2 ≤ c) (hr : 1 ≤ r)
    (h1pos : 0 < lam₁) (h2neg : lam₂ < 0) (hthresh_hi : -lam₂ ≤ ((c : ℝ) - 1) * lam₁)
    {ν : Fin c → PMF (Fin r → ℤˣ)} (hν : IsEdgeUniformNegationLaw A ν)
    {ε : ℝ} (hε : 0 < ε) :
    let target : ℝ := (lam₁ + lam₂ + rX lam₁ lam₂ c) / ((c : ℝ) * (-(lam₁ * lam₂)))
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
        ∑ p : ConstraintLift r c n × SignAssignment r c n,
          @ite ℝ (|(instanceTwoXOR A p.1 p.2).sdpVal - target| ≤ ε ∧
             |(instanceTwoXOR A p.1 p.2).eigVal - target| ≤ ε)
            (Classical.propDecidable _)
            (randomSignedLiftPMF ν n p).toReal
            0
      else 0) atTop (𝓝 1) := by
  classical
  intro target
  have hden_pos : 0 < (c : ℝ) * (-(lam₁ * lam₂)) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hneg : 0 < -(lam₁ * lam₂) := by nlinarith
    exact mul_pos hc_pos hneg
  let ε' : ℝ := ε * ((c : ℝ) * (-(lam₁ * lam₂)))
  have hε'_pos : 0 < ε' := mul_pos hε hden_pos
  obtain ⟨Chi, _, hChi⟩ := prob_maxEigenvalue_ge_le hA hpm hc hr h1pos h2neg hthresh_hi hν hε'_pos
  have hupper : Tendsto (fun n : ℕ ↦
      ∑ p : ConstraintLift r c n × SignAssignment r c n,
        if hn : 1 ≤ n then
          have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
          if maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2) <
            lam₁ + lam₂ + rX lam₁ lam₂ c + ε'
          then (randomSignedLiftPMF ν n p).toReal else 0
        else 0) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦
        ∑ p : ConstraintLift r c n × SignAssignment r c n,
          if (∃ hn : 1 ≤ n,
            let _ : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
            maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2) <
              lam₁ + lam₂ + rX lam₁ lam₂ c + ε')
          then (randomSignedLiftPMF ν n p).toReal else 0) atTop (𝓝 1) := by
      refine tendsto_prob_one_of_compl_zero (ν := ν)
        (P := fun n p ↦ ∃ hn : 1 ≤ n,
          let _ : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
          maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2) <
            lam₁ + lam₂ + rX lam₁ lam₂ c + ε') ?_
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ Chi / (n : ℝ) ^ (99 / 100 : ℝ)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
        have hnn : 0 ≤ ∑ p : ConstraintLift r c n × SignAssignment r c n,
            if ¬ ∃ hn' : 1 ≤ n,
              let _ : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
              maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2) <
                lam₁ + lam₂ + rX lam₁ lam₂ c + ε'
            then (randomSignedLiftPMF ν n p).toReal else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        rw [Real.norm_of_nonneg hnn]
        refine (Finset.sum_le_sum fun p _ ↦ ?_).trans (hChi n hn)
        by_cases hlt : maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2)
            < lam₁ + lam₂ + rX lam₁ lam₂ c + ε'
        · have hex : ∃ hn' : 1 ≤ n,
              let _ : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
              maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2) <
                lam₁ + lam₂ + rX lam₁ lam₂ c + ε' := ⟨hn, hlt⟩
          simp [hex, not_le.mpr hlt]
        · have hge : lam₁ + lam₂ + rX lam₁ lam₂ c + ε' ≤
              maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2) :=
            not_lt.mp hlt
          simp [hge]
      · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (99 / 100 : ℝ))⁻¹) atTop (𝓝 0) :=
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).inv_tendsto_atTop.comp
            tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using h0.const_mul Chi
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [hn]
  have hwit := exists_sdp_witness_whp hA hpm hc hr ν hε'_pos
  have hwit' : Tendsto (fun n : ℕ ↦
      ∑ p : ConstraintLift r c n × SignAssignment r c n,
        if ∃ M_pos : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ,
            M_pos.PosSemidef ∧ (∀ u, M_pos u u = 1) ∧
            (lam₁ + lam₂ + rX lam₁ lam₂ c - ε') * ((r * n : ℕ) : ℝ) ≤
              (instanceAdjMatrix A p.1 p.2 * M_pos).trace
        then (randomSignedLiftPMF ν n p).toReal else 0) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hwit tendsto_const_nhds
      (Filter.Eventually.of_forall fun n ↦ Finset.sum_le_sum fun p _ ↦ ?_)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    · simp only [decide_eq_true_eq]
      by_cases h : ∃ M_pos M_neg : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ,
          M_pos.PosSemidef ∧ (∀ u, M_pos u u = 1) ∧
          (lam₁ + lam₂ + rX lam₁ lam₂ c - ε') * ((r * n : ℕ) : ℝ) ≤
            (instanceAdjMatrix A p.1 p.2 * M_pos).trace ∧
          M_neg.PosSemidef ∧ (∀ u, M_neg u u = 1) ∧
          (instanceAdjMatrix A p.1 p.2 * M_neg).trace ≤
            (lam₁ + lam₂ - rX lam₁ lam₂ c + ε') * ((r * n : ℕ) : ℝ)
      · obtain ⟨M_pos, _, h1, h2, h3, _⟩ := h
        have hpos : ∃ M_pos : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ,
            M_pos.PosSemidef ∧ (∀ u, M_pos u u = 1) ∧
            (lam₁ + lam₂ + rX lam₁ lam₂ c - ε') * ((r * n : ℕ) : ℝ) ≤
              (instanceAdjMatrix A p.1 p.2 * M_pos).trace := ⟨M_pos, h1, h2, h3⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hpos hc]
        split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    · calc _ ≤ ∑ p, (randomSignedLiftPMF ν n p).toReal :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        _ = 1 := sum_randomSignedLiftPMF_toReal ν n
  have hup_pred : Tendsto (fun n : ℕ ↦
      ∑ p : ConstraintLift r c n × SignAssignment r c n,
        if (∃ hn : 1 ≤ n,
          let _ : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
          maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2) <
            lam₁ + lam₂ + rX lam₁ lam₂ c + ε')
        then (randomSignedLiftPMF ν n p).toReal else 0) atTop (𝓝 1) := by
    refine hupper.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    refine Finset.sum_congr rfl fun p _ ↦ by simp [hn]
  have hcomb := tendsto_prob_and_one hup_pred hwit'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomb tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp only [hn, ↓reduceDIte]
    have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    have h2E := two_mul_card_instanceEdge (n := n) hA hpm
    have hrn_pos : (0 : ℝ) < ((r * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hr hn
    have hE_pos : 0 < (Fintype.card (InstanceEdge (n := n) A) : ℝ) := by
      have : 0 < ((r * n : ℕ) : ℝ) * (c : ℝ) * (-(lam₁ * lam₂)) := by nlinarith
      linarith
    have hE_ne : Nonempty (InstanceEdge (n := n) A) :=
      Fintype.card_pos_iff.mp (by exact_mod_cast hE_pos)
    refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      obtain ⟨⟨_, hmax_lt⟩, ⟨M_pos, hMp_psd, hMp_diag, hMp_tr⟩⟩ := h1
      let I := instanceTwoXOR A p.1 p.2
      have hadj : I.adjMatrix = instanceAdjMatrix A p.1 p.2 :=
        instanceTwoXOR_adjMatrix (fun j ↦ (hA j).isSymm) (fun j i ↦ (hA j).diag_zero i) p.1 p.2
      have hcardV : (Fintype.card (Fin r × Fin n) : ℝ) = ((r * n : ℕ) : ℝ) := by
        simp [Fintype.card_prod]
      have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      have heig_eq : I.eigVal =
          maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2) /
            ((c : ℝ) * (-(lam₁ * lam₂))) := by
        rw [TwoXORInstance.eigVal_eq, hcardV, h2E]
        have hmax_eq : maxEigenvalue I.adjMatrix_isHermitian =
            maxEigenvalue (instanceAdjMatrix_isHermitian (fun j ↦ (hA j).isSymm) p.1 p.2) :=
          (show ∀ (M₁ M₂ : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)
              (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
              M₁ = M₂ → maxEigenvalue h₁ = maxEigenvalue h₂ by rintro _ _ _ _ rfl; rfl)
            _ _ _ _ hadj
        rw [hmax_eq]
        field_simp [hrn_pos.ne', hc_ne, h1pos.ne', h2neg.ne]
      have heig_ub : I.eigVal ≤ target + ε := by
        rw [heig_eq]
        have hdiv : (lam₁ + lam₂ + rX lam₁ lam₂ c + ε') / ((c : ℝ) * (-(lam₁ * lam₂))) =
            target + ε := by
          dsimp only [target, ε']; field_simp [hc_ne, h1pos.ne', h2neg.ne]; ring
        rw [← hdiv]
        exact div_le_div_of_nonneg_right hmax_lt.le hden_pos.le
      -- `target - ε ≤ sdpVal` via `M_pos`!
      have hsdp_lb : target - ε ≤ I.sdpVal := by
        rw [I.sdpVal_eq_sdpMatVal, TwoXORInstance.sdpMatVal_eq_sSup]
        have hbdd : BddAbove {x : ℝ | ∃ X : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ,
            X.PosSemidef ∧ (∀ v, X v v = 1) ∧
            x = (I.adjMatrix * X).trace / (2 * (Fintype.card (InstanceEdge (n := n) A) : ℝ))} := by
          refine ⟨I.eigVal, ?_⟩
          rintro _ ⟨X, hX, hXd, rfl⟩
          rw [TwoXORInstance.eigVal_eq, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (sdp_trace_le_card_mul_maxEigenvalue I.adjMatrix_isHermitian hX hXd) (by positivity)
        have hmem : (I.adjMatrix * M_pos).trace /
              (2 * (Fintype.card (InstanceEdge (n := n) A) : ℝ)) ∈
            {x : ℝ | ∃ X : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ,
              X.PosSemidef ∧ (∀ v, X v v = 1) ∧
              x = (I.adjMatrix * X).trace / (2 * (Fintype.card (InstanceEdge (n := n) A) : ℝ))} :=
          ⟨M_pos, hMp_psd, hMp_diag, rfl⟩
        have hle_sup := le_csSup hbdd hmem
        have hlb_eq : ((lam₁ + lam₂ + rX lam₁ lam₂ c - ε') * ((r * n : ℕ) : ℝ)) /
            (((r * n : ℕ) : ℝ) * (c : ℝ) * (-(lam₁ * lam₂))) = target - ε := by
          dsimp only [target, ε']; field_simp [hrn_pos.ne', hc_ne, h1pos.ne', h2neg.ne]; ring
        have htr_div : target - ε ≤ (I.adjMatrix * M_pos).trace /
            (2 * (Fintype.card (InstanceEdge (n := n) A) : ℝ)) := by
          rw [hadj, h2E, ← hlb_eq]
          have hden_tot : 0 < ((r * n : ℕ) : ℝ) * (c : ℝ) * (-(lam₁ * lam₂)) := by
            have := mul_pos hrn_pos hden_pos; linarith
          exact div_le_div_of_nonneg_right hMp_tr hden_tot.le
        exact htr_div.trans hle_sup
      have hsdp_le_eig : I.sdpVal ≤ I.eigVal := I.sdpVal_le_eigVal
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    split_ifs with hn
    · calc _ ≤ ∑ p, (randomSignedLiftPMF ν n p).toReal :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        _ = 1 := sum_randomSignedLiftPMF_toReal ν n
    · norm_num

/-! ### Theorem 2: Random `c`-constraint-regular `Forrelation_k` CSPs -/

/-- **Theorem 2**: For random `c`-constraint-regular (`c ≥ 2`) instances of the `Forrelation_k` CSP
under any 1-wise edge-uniform negation law `ν` (such as variable negations or bipartite constraint
negations) and any `ε > 0`, both `SDP(I_n)` and `EIG(I_n)` lie within `± ε` of
`2 √(c - 1) / (c · 2^{k/2})` with probability `1 - o_n(1)`. -/
theorem forrelation_sdp_eig_whp (k c : ℕ) (hc : 2 ≤ c)
    {ν : Fin c → PMF (Fin (2 ^ (k + 1)) → ℤˣ)}
    (hν : IsEdgeUniformNegationLaw (fun _ : Fin c ↦ forrelationAtom k) ν)
    {ε : ℝ} (hε : 0 < ε) :
    let A : Fin c → Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℝ := fun _ ↦ forrelationAtom k
    let target : ℝ := (2 * Real.sqrt ((c : ℝ) - 1)) / ((c : ℝ) * ((2 : ℝ) ^ ((k : ℝ) / 2)))
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        have : Nonempty (Fin (2 ^ (k + 1)) × Fin n) :=
          ⟨(⟨0, by positivity⟩, ⟨0, by omega⟩)⟩
        ∑ p : ConstraintLift (2 ^ (k + 1)) c n × SignAssignment (2 ^ (k + 1)) c n,
          @ite ℝ (|(instanceTwoXOR A p.1 p.2).sdpVal - target| ≤ ε ∧
             |(instanceTwoXOR A p.1 p.2).eigVal - target| ≤ ε)
            (Classical.propDecidable _)
            (randomSignedLiftPMF ν n p).toReal
            0
      else 0) atTop (𝓝 1) := by
  classical
  intro A target
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((2 ^ k : ℕ) : ℝ) := Real.sqrt_pos.mpr h2k_pos
  have hc1_ge1 : (1 : ℝ) ≤ (c : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  have h2k_rpow : Real.sqrt ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have htarget_eq :
      (Real.sqrt ((2 ^ k : ℕ) : ℝ) + (-Real.sqrt ((2 ^ k : ℕ) : ℝ)) +
        rX (Real.sqrt ((2 ^ k : ℕ) : ℝ)) (-Real.sqrt ((2 ^ k : ℕ) : ℝ)) c) /
        ((c : ℝ) * (-(Real.sqrt ((2 ^ k : ℕ) : ℝ) * (-Real.sqrt ((2 ^ k : ℕ) : ℝ))))) = target := by
    rw [rX_eq, alphaGr_eq]
    have hmul : -(Real.sqrt ((2 ^ k : ℕ) : ℝ) * (-Real.sqrt ((2 ^ k : ℕ) : ℝ))) =
        ((2 ^ k : ℕ) : ℝ) := by
      rw [mul_neg, neg_neg, Real.mul_self_sqrt h2k_pos.le]
    rw [hmul, add_neg_cancel, zero_add, Real.sqrt_mul (by linarith : (0 : ℝ) ≤ (c : ℝ) - 1)]
    dsimp [target]
    rw [← h2k_rpow]
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hsq : Real.sqrt ((2 ^ k : ℕ) : ℝ) * Real.sqrt ((2 ^ k : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) :=
      Real.mul_self_sqrt h2k_pos.le
    field_simp [hc_pos.ne', h2k_pos.ne', hsqrt_pos.ne']
    nlinarith [hsq]
  have hmain := sdpVal_and_eigVal_concentrate_whp
    (A := A) (lam₁ := Real.sqrt ((2 ^ k : ℕ) : ℝ)) (lam₂ := -Real.sqrt ((2 ^ k : ℕ) : ℝ))
    (fun _ ↦ isTwoEigenvalueAtom_forrelation k) (fun _ ↦ forrelationAtom_isPmOne k)
    hc Nat.one_le_two_pow hsqrt_pos (by linarith) (by nlinarith) hν hε
  refine hmain.congr fun n ↦ ?_
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceDIte]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [htarget_eq]
  · simp [hn]

/-! ### Theorem 1: SDP-satisfiability threshold for random `Sort_4` CSPs (`c = 4 + 2√2`) -/

/-- **Theorem 1(a) (`c ≥ 7`)**: For random `c`-constraint-regular instances of the `Sort_4` CSP
with `c ≥ 7`, the eigenvalue bound `1/2 + EIG(I_n)` is strictly less than `1` (certifying
unsatisfiability, and hence `1/2 + SDP(I_n) < 1`) with probability `1 - o_n(1)`. -/
theorem sort4_sdp_threshold_unsat (c : ℕ) (hc : 7 ≤ c)
    {ν : Fin c → PMF (Fin 4 → ℤˣ)}
    (hν : IsEdgeUniformNegationLaw (fun _ : Fin c ↦ sort4Atom) ν) :
    let A : Fin c → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ sort4Atom
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        have : Nonempty (Fin 4 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
        ∑ p : ConstraintLift 4 c n × SignAssignment 4 c n,
          @ite ℝ ((1 / 2 : ℝ) + (instanceTwoXOR A p.1 p.2).eigVal < 1 ∧
             (1 / 2 : ℝ) + (instanceTwoXOR A p.1 p.2).sdpVal < 1)
            (Classical.propDecidable _)
            (randomSignedLiftPMF ν n p).toReal
            0
      else 0) atTop (𝓝 1) := by
  classical
  intro A
  let target : ℝ := (2 * Real.sqrt ((c : ℝ) - 1)) / ((c : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 2)))
  have hc_ge7 : (7 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have htarget_lt : target < 1 / 2 := by
    have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 2)) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
    dsimp [target]; rw [h2]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hsq1 : (4 * Real.sqrt ((c : ℝ) - 1)) ^ 2 = 16 * ((c : ℝ) - 1) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hsq2 : ((c : ℝ) * Real.sqrt 2) ^ 2 = 2 * (c : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hpoly : 16 * ((c : ℝ) - 1) < 2 * (c : ℝ) ^ 2 := by nlinarith
    have hnn : 0 ≤ (c : ℝ) * Real.sqrt 2 := by positivity
    nlinarith [Real.sqrt_nonneg ((c : ℝ) - 1)]
  let ε : ℝ := (1 / 2 - target) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hν' : IsEdgeUniformNegationLaw (fun _ : Fin c ↦ forrelationAtom 1) ν := by
    rwa [← sort4Atom_eq_forrelationAtom]
  have hforr := forrelation_sdp_eig_whp 1 c (by omega) hν' hε_pos
  have htarget_cast : ((2 * Real.sqrt ((c : ℝ) - 1)) / ((c : ℝ) * (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2)))
      = target := by simp [target]
  rw [htarget_cast, ← sort4Atom_eq_forrelationAtom] at hforr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hforr tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp only [hn, ↓reduceDIte]
    have : Nonempty (Fin 4 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
    refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have hs := (abs_le.mp h1.1).2
      have he := (abs_le.mp h1.2).2
      dsimp [ε] at hs he
      exact ⟨by linarith, by linarith⟩
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    split_ifs with hn
    · calc _ ≤ ∑ p, (randomSignedLiftPMF ν n p).toReal :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        _ = 1 := sum_randomSignedLiftPMF_toReal ν n
    · norm_num

/-- **Theorem 1(b) (`2 ≤ c ≤ 6`)**: For random `c`-constraint-regular instances of the `Sort_4` CSP
with `2 ≤ c ≤ 6`, the basic SDP relaxation achieves value `1/2 + SDP(I_n) > 1` (failing to certify
unsatisfiability) with probability `1 - o_n(1)`. -/
theorem sort4_sdp_threshold_sat (c : ℕ) (hc2 : 2 ≤ c) (hc6 : c ≤ 6)
    {ν : Fin c → PMF (Fin 4 → ℤˣ)}
    (hν : IsEdgeUniformNegationLaw (fun _ : Fin c ↦ sort4Atom) ν) :
    let A : Fin c → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ sort4Atom
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        have : Nonempty (Fin 4 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
        ∑ p : ConstraintLift 4 c n × SignAssignment 4 c n,
          @ite ℝ (1 < (1 / 2 : ℝ) + (instanceTwoXOR A p.1 p.2).sdpVal)
            (Classical.propDecidable _)
            (randomSignedLiftPMF ν n p).toReal
            0
      else 0) atTop (𝓝 1) := by
  classical
  intro A
  let target : ℝ := (2 * Real.sqrt ((c : ℝ) - 1)) / ((c : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 2)))
  have hc_ge2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
  have hc_le6 : (c : ℝ) ≤ (6 : ℝ) := by exact_mod_cast hc6
  have htarget_gt : 1 / 2 < target := by
    have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 2)) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
    dsimp [target]; rw [h2]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hsq1 : (4 * Real.sqrt ((c : ℝ) - 1)) ^ 2 = 16 * ((c : ℝ) - 1) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hsq2 : ((c : ℝ) * Real.sqrt 2) ^ 2 = 2 * (c : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hpoly : 2 * (c : ℝ) ^ 2 < 16 * ((c : ℝ) - 1) := by nlinarith
    have hnn : 0 ≤ 4 * Real.sqrt ((c : ℝ) - 1) := by positivity
    nlinarith [Real.sqrt_nonneg 2]
  let ε : ℝ := (target - 1 / 2) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hν' : IsEdgeUniformNegationLaw (fun _ : Fin c ↦ forrelationAtom 1) ν := by
    rwa [← sort4Atom_eq_forrelationAtom]
  have hforr := forrelation_sdp_eig_whp 1 c hc2 hν' hε_pos
  have htarget_cast : ((2 * Real.sqrt ((c : ℝ) - 1)) / ((c : ℝ) * (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2)))
      = target := by simp [target]
  rw [htarget_cast, ← sort4Atom_eq_forrelationAtom] at hforr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hforr tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp only [hn, ↓reduceDIte]
    have : Nonempty (Fin 4 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
    refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have hs := (abs_le.mp h1.1).1
      dsimp [ε] at hs
      linarith
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    split_ifs with hn
    · calc _ ≤ ∑ p, (randomSignedLiftPMF ν n p).toReal :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        _ = 1 := sum_randomSignedLiftPMF_toReal ν n
    · norm_num

/-- **Theorem 1(c) (`c = 1`)**: For `c = 1`, every `n`-lifted signed `Sort_4` instance is a disjoint
union of `n` signed CHSH constraints and deterministically satisfies
`1/2 + SDP(I_n) ≥ 1/2 + 1/√2 > 1`. -/
theorem sort4_sdp_c_eq_one {n : ℕ} (hn : 1 ≤ n) (H : ConstraintLift 4 1 n)
    (ξ : SignAssignment 4 1 n) :
    let A : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ sort4Atom
    1 < (1 / 2 : ℝ) + (instanceTwoXOR A H ξ).sdpVal := by
  intro A
  have : Nonempty (Fin 4 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
  have h2E := two_mul_card_instanceEdge (n := n) (A := A) (lam₁ := Real.sqrt 2)
    (lam₂ := -Real.sqrt 2) (fun _ ↦ isTwoEigenvalueAtom_sort4)
    (fun _ ↦ by dsimp [A]; rw [sort4Atom_eq_forrelationAtom]; exact forrelationAtom_isPmOne 1)
  have hcardE : (Fintype.card (InstanceEdge (n := n) A) : ℝ) = 4 * (n : ℝ) := by
    have hsq : -(Real.sqrt 2 * -Real.sqrt 2) = 2 := by
      rw [mul_neg, neg_neg, Real.mul_self_sqrt (by norm_num)]
    rw [hsq] at h2E
    push_cast at h2E
    linarith
  have hE_ne : Nonempty (InstanceEdge (n := n) A) := by
    apply Fintype.card_pos_iff.mp
    have : (0 : ℝ) < (Fintype.card (InstanceEdge (n := n) A) : ℝ) := by
      rw [hcardE]; positivity
    exact_mod_cast this
  -- Place the optimal 2D CHSH unit vectors on each copy `b`, twisted by `ξ (0, b) i`!
  let s : ℝ := 1 / Real.sqrt 2
  have hs2 : s ^ 2 = 1 / 2 := by
    simp only [s, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let baseVec : Fin 4 → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![0, 1]
    | 2 => WithLp.toLp 2 ![s, s]
    | 3 => WithLp.toLp 2 ![s, -s]
  let vec : Fin 4 × Fin n → EuclideanSpace ℝ (Fin 2) := fun u ↦
    ((ξ (0, H u.1 0 u.2) u.1 : ℤ) : ℝ) • baseVec u.1
  have hnorm : ∀ u : Fin 4 × Fin n, ‖vec u‖ = 1 := by
    rintro ⟨i, a⟩
    have hsig : |((ξ (0, H i 0 a) i : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (ξ (0, H i 0 a) i) with h | h <;> simp [h]
    have hbase : ‖baseVec i‖ = 1 := by
      have hsq : ‖baseVec i‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        fin_cases i <;> simp [baseVec, Real.norm_eq_abs, sq_abs] <;> linarith [hs2]
      nlinarith [norm_nonneg (baseVec i)]
    rw [norm_smul, Real.norm_eq_abs, hsig, hbase, mul_one]
  -- Evaluate via the Gram matrix `X u v = ⟪vec u, vec v⟫` and `instanceTwoXOR_adjMatrix`!
  let X : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ := Matrix.of fun u v ↦ ⟪vec u, vec v⟫
  have hX_psd : X.PosSemidef := TwoXORInstance.posSemidef_gram vec
  have hX_diag : ∀ u, X u u = 1 := fun u ↦ by simp [X, hnorm u]
  let I := instanceTwoXOR A H ξ
  have hadj : I.adjMatrix = instanceAdjMatrix A H ξ :=
    instanceTwoXOR_adjMatrix (fun _ ↦ isTwoEigenvalueAtom_sort4.isSymm)
      (fun _ i ↦ isTwoEigenvalueAtom_sort4.diag_zero i) H ξ
  have hinner_base : ∀ i j : Fin 4, sort4Atom i j * ⟪baseVec i, baseVec j⟫ =
      if sort4Atom i j = 0 then 0 else s := by
    intro i j
    rw [sort4Atom_eq_matrix]
    fin_cases i <;> fin_cases j <;>
      simp [baseVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have htr : (I.adjMatrix * X).trace = 8 * (n : ℝ) * s := by
    rw [hadj]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, instanceAdjMatrix_apply,
      Fin.sum_univ_one, Fintype.sum_prod_type]
    have hrow : ∀ (i : Fin 4) (a : Fin n),
        (∑ j : Fin 4, ∑ a' : Fin n,
          (if H i 0 a = H j 0 a' then signedAtomWeight A ξ 0 (H i 0 a) i j else 0) *
            X (j, a') (i, a)) = 2 * s := by
      intro i a
      set b := H i 0 a with hb_def
      have hinner : ∀ j : Fin 4,
          (∑ a' : Fin n,
            (if b = H j 0 a' then signedAtomWeight A ξ 0 b i j else 0) * X (j, a') (i, a)) =
          sort4Atom i j * ⟪baseVec i, baseVec j⟫ := by
        intro j
        rw [Finset.sum_eq_single ((H j 0).symm b)]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte, signedAtomWeight_eq, X, Matrix.of_apply,
            vec, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, ← hb_def]
          rw [real_inner_comm (baseVec i) (baseVec j)]
          have hsq1 : ((ξ (0, b) i : ℤ) : ℝ) ^ 2 = 1 := by
            rcases Int.units_eq_one_or (ξ (0, b) i) with h | h <;> simp [h]
          have hsq2 : ((ξ (0, b) j : ℤ) : ℝ) ^ 2 = 1 := by
            rcases Int.units_eq_one_or (ξ (0, b) j) with h | h <;> simp [h]
          dsimp only [A]
          linear_combination sort4Atom i j * ⟪baseVec i, baseVec j⟫ *
            ((ξ (0, b) j : ℤ) : ℝ) ^ 2 * hsq1 +
            sort4Atom i j * ⟪baseVec i, baseVec j⟫ * hsq2
        · intro a' _ hne
          have hne' : b ≠ H j 0 a' := fun h ↦ hne ((Equiv.symm_apply_eq _).mpr h).symm
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, hinner_base, sort4Atom_eq_matrix]
      fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsdp_ge : s ≤ I.sdpVal := by
    rw [I.sdpVal_eq_sdpMatVal, TwoXORInstance.sdpMatVal_eq_sSup]
    have hbdd : BddAbove {x : ℝ | ∃ Y : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ,
        Y.PosSemidef ∧ (∀ v, Y v v = 1) ∧
        x = (I.adjMatrix * Y).trace / (2 * (Fintype.card (InstanceEdge (n := n) A) : ℝ))} := by
      refine ⟨I.eigVal, ?_⟩
      rintro _ ⟨Y, hY, hYd, rfl⟩
      rw [TwoXORInstance.eigVal_eq, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (sdp_trace_le_card_mul_maxEigenvalue I.adjMatrix_isHermitian hY hYd) (by positivity)
    have hmem : (I.adjMatrix * X).trace / (2 * (Fintype.card (InstanceEdge (n := n) A) : ℝ)) ∈
        {x : ℝ | ∃ Y : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ,
          Y.PosSemidef ∧ (∀ v, Y v v = 1) ∧
          x = (I.adjMatrix * Y).trace / (2 * (Fintype.card (InstanceEdge (n := n) A) : ℝ))} :=
      ⟨X, hX_psd, hX_diag, rfl⟩
    have hle := le_csSup hbdd hmem
    have hval : (I.adjMatrix * X).trace / (2 * (Fintype.card (InstanceEdge (n := n) A) : ℝ)) =
        s := by
      rw [htr, hcardE]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      field_simp [hn_pos.ne']; ring
    linarith
  have hs_gt : (1 / 2 : ℝ) < s := by
    dsimp [s]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  linarith

/-! ### Joint non-vacuity witnesses for headline theorems -/

/-- Joint non-vacuity witness for **Theorem 1(a)** (`Sort_4` at `c = 7`, bipartite constraint
negations). -/
theorem witness_sort4_c7_bipartiteNegation :
    IsEdgeUniformNegationLaw (fun _ : Fin 7 ↦ sort4Atom)
      (bipartiteConstraintNegationLaw (fun _ ↦ forrelationSide 1)) :=
  isEdgeUniformNegationLaw_bipartiteConstraint _ fun _ i j hnz ↦
    forrelationAtom_bipartite 1 i j (by rwa [← sort4Atom_eq_forrelationAtom])

/-- Joint non-vacuity witness for **Theorem 1(b)** (`Sort_4` at `c = 2`, variable negations). -/
theorem witness_sort4_c2_variableNegation :
    IsEdgeUniformNegationLaw (fun _ : Fin 2 ↦ sort4Atom) (variableNegationLaw 4 2) :=
  isEdgeUniformNegationLaw_variableNegationLaw fun _ i ↦ isTwoEigenvalueAtom_sort4.diag_zero i

/-- Joint non-vacuity witness for **Theorem 25** and **Theorem 88** on the NAE-3SAT atom `-K_3` at
`c = 3` (`(c - 1) λ₁ = 2 ≥ 2 = -λ₂` and `(c - 1)(-λ₂) = 4 ≥ 1 = λ₁`). -/
theorem witness_nae3sat_c3_joint :
    let A : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ negCompleteAtom 3
    (∀ j, IsTwoEigenvalueAtom (A j) 1 (-2)) ∧
    (∀ j, IsPmOneMatrix (A j)) ∧
    (2 : ℕ) ≤ 3 ∧ (1 : ℕ) ≤ 3 ∧
    (0 : ℝ) < 1 ∧ (-2 : ℝ) < 0 ∧
    -(-2 : ℝ) ≤ ((3 : ℕ) - 1 : ℝ) * 1 ∧
    (1 : ℝ) ≤ ((3 : ℕ) - 1 : ℝ) * (-(-2 : ℝ)) ∧
    IsEdgeUniformNegationLaw A (variableNegationLaw 3 3) := by
  have hneg3 : IsTwoEigenvalueAtom (negCompleteAtom 3) 1 (-2) := by
    have h := isTwoEigenvalueAtom_negCompleteAtom (r := 3) (by norm_num)
    norm_num at h
    exact h
  refine ⟨fun _ ↦ hneg3, fun _ ↦ negCompleteAtom_isPmOne 3, by omega, by omega, by norm_num,
    by norm_num, by norm_num, by norm_num,
    isEdgeUniformNegationLaw_variableNegationLaw fun _ i ↦ hneg3.diag_zero i⟩

/-! ### Case-1 source-discrepancy counterexamples (documented in `README.md`) -/

/-- **Counterexample 1 (Ihara–Bass unparenthesized exponent, Theorem 21 / Theorem 38)**:
For `K_2` (`r = 2, c = 2, λ₁ = 1, λ₂ = -1, n = 1, t = 1/2`), the literal unparenthesized exponent
`|V| · c · λ₂ / (λ₂ - λ₁) - 1 = 1` gives `(1 + t)^1 (1 - t)^1 = 3/4`, whereas the true
parenthesized factor `(1 + t)^{|V|(c λ₂ / (λ₂ - λ₁) - 1)} (1 - t)^{|V|(c λ₁ / (λ₁ - λ₂) - 1)}
= (1 + t)^0 (1 - t)^0 = 1` satisfies `det(1 - B t) = det L(t)`! -/
theorem counterexample_ihara_bass_unparenthesized_exponent :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ completeAtom 2
    let H : ConstraintLift 2 2 1 := fun _ _ ↦ Equiv.refl (Fin 1)
    let ξ : SignAssignment 2 2 1 := fun _ _ ↦ 1
    let t : ℝ := 1 / 2
    (1 + (1 : ℝ) * t) ^ 1 * (1 + (-1 : ℝ) * t) ^ 1 *
      (deformedLaplacian A H ξ 1 (-1) t).det ≠
      (1 - t • nomadicMatrix A H ξ).det := by
  intro A H ξ t
  have hA0 : IsTwoEigenvalueAtom (completeAtom 2) 1 (-1) := by
    have h := isTwoEigenvalueAtom_completeAtom (r := 2) (by norm_num)
    norm_num at h
    exact h
  have hib := ihara_bass_real (A := A) (lam₁ := 1) (lam₂ := -1) (fun _ ↦ hA0) H ξ t
  have hdetL : (deformedLaplacian A H ξ 1 (-1) t).det = 9 / 16 := by
    let e2 : Fin 2 ≃ Fin 2 × Fin 1 :=
      { toFun := fun i ↦ (i, 0), invFun := Prod.fst,
        left_inv := fun _ ↦ rfl, right_inv := fun ⟨i, a⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _) }
    rw [← Matrix.det_reindex_self e2.symm]
    rw [Matrix.det_fin_two]
    have hval : ∀ i j : Fin 2,
        deformedLaplacian A H ξ 1 (-1) t (i, 0) (j, 0) =
          if i = j then (5 / 4 : ℝ) else -1 := by
      intro i j
      rw [deformedLaplacian_eq]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        instanceAdjMatrix_apply, signedAtomWeight_eq, ξ, Units.val_one, Int.cast_one,
        one_mul, A, completeAtom_apply, H, Equiv.refl_apply, ↓reduceIte,
        Fin.sum_univ_two, alphaGr_eq, t, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp; norm_num
      · have hne : (i, (0 : Fin 1)) ≠ (j, (0 : Fin 1)) := fun h ↦ hij (congr_arg Prod.fst h)
        simp [hij, hne]; norm_num
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e2]
    change deformedLaplacian A H ξ 1 (-1) t (0, 0) (0, 0) *
        deformedLaplacian A H ξ 1 (-1) t (1, 0) (1, 0) -
      deformedLaplacian A H ξ 1 (-1) t (0, 0) (1, 0) *
        deformedLaplacian A H ξ 1 (-1) t (1, 0) (0, 0) = 9 / 16
    rw [hval 0 0, hval 1 1, hval 0 1, hval 1 0]
    norm_num
  have hM1 : (∑ _j : Fin 2, 1 * hA0.mult₁) = 2 := by
    have hm1 := hA0.mult₁_add_mult₂
    have htr := hA0.mult_trace_eq_zero
    have h1 : hA0.mult₁ = 1 := by
      have hm1R : (hA0.mult₁ : ℝ) + (hA0.mult₂ : ℝ) = 2 := by exact_mod_cast hm1
      have : (hA0.mult₁ : ℝ) = 1 := by linarith
      exact_mod_cast this
    simp [h1]
  have hM2 : (∑ _j : Fin 2, 1 * hA0.mult₂) = 2 := by
    have hm1 := hA0.mult₁_add_mult₂
    have htr := hA0.mult_trace_eq_zero
    have h2 : hA0.mult₂ = 1 := by
      have hm1R : (hA0.mult₁ : ℝ) + (hA0.mult₂ : ℝ) = 2 := by exact_mod_cast hm1
      have : (hA0.mult₂ : ℝ) = 1 := by linarith
      exact_mod_cast this
    simp [h2]
  have hdet_eq : (1 - t • nomadicMatrix A H ξ).det = (deformedLaplacian A H ξ 1 (-1) t).det := by
    have hpref : ((1 + (1 : ℝ) * t) ^ (2 * 1) * (1 + (-1 : ℝ) * t) ^ (2 * 1)) ≠ 0 := by
      dsimp [t]; norm_num
    have hib' : ((1 + (1 : ℝ) * t) ^ (2 * 1) * (1 + (-1 : ℝ) * t) ^ (2 * 1)) *
        (1 - t • nomadicMatrix A H ξ).det =
        ((1 + (1 : ℝ) * t) ^ (2 * 1) * (1 + (-1 : ℝ) * t) ^ (2 * 1)) *
        (deformedLaplacian A H ξ 1 (-1) t).det := by
      simpa only [hM1, hM2, mul_one] using hib
    exact mul_left_cancel₀ hpref hib'
  rw [hdet_eq, hdetL]
  dsimp [t]
  norm_num

/-- **Counterexample 2a (Upper multiplicity threshold `(c - 1) λ₁ ≥ -λ₂`, Theorems 23 / 46)**:
For the `-K_3` (NAE-3SAT) atom (`r = 3, λ₁ = 1, λ₂ = -2`) at `c = 2`, which violates
`(c - 1) λ₁ ≥ -λ₂` (`1 < 2`), **every** `n`-lift `H` (`n ≥ 1`) and **every** signing `ξ`
deterministically has `λ_max(A_{I_n}) ≥ 2 > λ₁ + λ₂ + r_X = -1 + 2√2`! -/
theorem counterexample_negComplete3_c2_upper_threshold {n : ℕ} (hn : 1 ≤ n)
    (H : ConstraintLift 3 2 n) (ξ : SignAssignment 3 2 n) :
    have : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
    (1 + (-2 : ℝ) + rX 1 (-2) 2 <
      maxEigenvalue (instanceAdjMatrix_isHermitian
        (fun _ ↦ (isTwoEigenvalueAtom_negCompleteAtom (r := 3) (by norm_num)).isSymm) H ξ)) ∧
    (2 : ℝ) ≤ maxEigenvalue (instanceAdjMatrix_isHermitian
        (fun _ ↦ (isTwoEigenvalueAtom_negCompleteAtom (r := 3) (by norm_num)).isSymm) H ξ) := by
  let A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ negCompleteAtom 3
  have : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
  let L : ((Fin 3 × Fin n) → ℝ) →ₗ[ℝ] ((Fin 2 × Fin n) → ℝ) :=
    { toFun := fun v f ↦ ∑ i : Fin 3, ((ξ f i : ℤ) : ℝ) * v (i, (H i f.1).symm f.2)
      map_add' := fun v w ↦ by ext f; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        ext f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ ((Fin 3 × Fin n) → ℝ) = 3 * n := by
      simp [Fintype.card_prod]
    have hcod : Module.finrank ℝ (LinearMap.range L) ≤ 2 * n := by
      calc Module.finrank ℝ (LinearMap.range L)
          ≤ Module.finrank ℝ ((Fin 2 × Fin n) → ℝ) := Submodule.finrank_le _
        _ = 2 * n := by simp [Fintype.card_prod]
    omega
  have hker_nontriv : ∃ v : (Fin 3 × Fin n) → ℝ, v ≠ 0 ∧ L v = 0 := by
    by_contra hall
    push Not at hall
    have hbot : LinearMap.ker L = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      by_contra hne
      exact hall v hne (LinearMap.mem_ker.mp hv)
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨v, hv_ne, hv_ker⟩ := hker_nontriv
  have heig : instanceAdjMatrix A H ξ *ᵥ v = (2 : ℝ) • v := by
    ext ⟨i, a⟩
    simp only [Matrix.mulVec, dotProduct, instanceAdjMatrix_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin 2,
        (∑ u : Fin 3 × Fin n,
          (if H i j a = H u.1 j u.2 then signedAtomWeight A ξ j (H i j a) i u.1 else 0) * v u) =
        v (i, a) := by
      intro j
      let b : Fin n := H i j a
      have hsum_eq : (∑ u : Fin 3 × Fin n,
            (if b = H u.1 j u.2 then signedAtomWeight A ξ j b i u.1 else 0) * v u) =
          ∑ i' : Fin 3, signedAtomWeight A ξ j b i i' * v (i', (H i' j).symm b) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Finset.sum_eq_single ((H i' j).symm b)]
        · simp
        · intro a' _ hne
          have hne' : b ≠ H i' j a' := fun h ↦ hne ((Equiv.symm_apply_eq _).mpr h).symm
          simp [hne']
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum_eq]
      have hL0 : ∑ i' : Fin 3, ((ξ (j, b) i' : ℤ) : ℝ) * v (i', (H i' j).symm b) = 0 :=
        congr_fun hv_ker (j, b)
      have hsig_sq : ((ξ (j, b) i : ℤ) : ℝ) * ((ξ (j, b) i : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (ξ (j, b) i) with h | h <;> simp [h]
      have hexp : ∀ i' : Fin 3, signedAtomWeight A ξ j b i i' * v (i', (H i' j).symm b) =
          -((ξ (j, b) i : ℤ) : ℝ) * (((ξ (j, b) i' : ℤ) : ℝ) * v (i', (H i' j).symm b)) +
          if i' = i then v (i, a) else 0 := by
        intro i'
        simp only [signedAtomWeight_eq, A, negCompleteAtom_eq, Matrix.neg_apply,
          completeAtom_apply]
        by_cases hii' : i' = i
        · subst hii'
          have hba : (H i' j).symm b = a := by simp [b]
          simp only [↓reduceIte, neg_zero, mul_zero, zero_mul, hba]
          have hmul : ((ξ (j, b) i' : ℤ) : ℝ) * (((ξ (j, b) i' : ℤ) : ℝ) * v (i', a)) =
              v (i', a) := by
            rw [← mul_assoc, hsig_sq, one_mul]
          linarith
        · have hne : i ≠ i' := Ne.symm hii'
          simp only [hne, hii', ↓reduceIte, add_zero]
          ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hL0, mul_zero, zero_add]
      simp
    simp_rw [hterm, Fin.sum_univ_two]
    ring
  have h2_le : (2 : ℝ) ≤ maxEigenvalue (instanceAdjMatrix_isHermitian
      (fun _ ↦ (isTwoEigenvalueAtom_negCompleteAtom (r := 3) (by norm_num)).isSymm) H ξ) := by
    let hM := instanceAdjMatrix_isHermitian
      (fun _ ↦ (isTwoEigenvalueAtom_negCompleteAtom (r := 3) (by norm_num)).isSymm) H ξ
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_maxEigenvalue_smul_one_sub hM)).2 v
    have hv_pos : 0 < v ⬝ᵥ v := by
      have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (v u)
      by_contra hle
      have hz : v ⬝ᵥ v = 0 := le_antisymm (not_lt.mp hle) hnn
      apply hv_ne; ext u
      have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ mul_self_nonneg (v w))).mp hz u
        (Finset.mem_univ u)
      exact mul_self_eq_zero.mp hu
    dsimp only [A] at heig
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpsd
    nlinarith
  have hbound_lt : (1 : ℝ) + (-2 : ℝ) + rX 1 (-2) 2 < 2 := by
    rw [rX_eq, alphaGr_eq]
    have hsq : (2 * Real.sqrt (((2 : ℕ) - 1 : ℝ) * -(1 * -2))) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (((2 : ℕ) - 1 : ℝ) * -(1 * -2))]
  exact ⟨lt_of_lt_of_le hbound_lt h2_le, h2_le⟩

/-- **Counterexample 2b (Lower multiplicity threshold `(c - 1)(-λ₂) ≥ λ₁`, Theorems 23 / 46)**:
For `K_3` (`r = 3, λ₁ = 2, λ₂ = -1`) at `c = 2`, which violates `(c - 1)(-λ₂) ≥ λ₁` (`1 < 2`),
**every** `n`-lift `H` (`n ≥ 1`) and **every** signing `ξ` deterministically has
`λ_min(A_{I_n}) ≤ -2 < λ₁ + λ₂ - r_X = 1 - 2√2`! -/
theorem counterexample_complete3_c2_lower_threshold {n : ℕ} (hn : 1 ≤ n)
    (H : ConstraintLift 3 2 n) (ξ : SignAssignment 3 2 n) :
    have : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
    minEigenvalue (instanceAdjMatrix_isHermitian
        (fun _ ↦ (isTwoEigenvalueAtom_completeAtom (r := 3) (by norm_num)).isSymm) H ξ) <
      2 + (-1 : ℝ) - rX 2 (-1) 2 := by
  let A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ completeAtom 3
  have : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
  let Aneg : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ negCompleteAtom 3
  have hneg_eq : instanceAdjMatrix Aneg H ξ = -instanceAdjMatrix A H ξ := by
    ext u v
    simp only [Matrix.neg_apply, instanceAdjMatrix_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp [signedAtomWeight_eq, Aneg, A, negCompleteAtom_eq]
    · simp
  have h2 := (counterexample_negComplete3_c2_upper_threshold hn H ξ).2
  let hM := instanceAdjMatrix_isHermitian
    (fun _ ↦ (isTwoEigenvalueAtom_completeAtom (r := 3) (by norm_num)).isSymm) H ξ
  let hMneg := instanceAdjMatrix_isHermitian
    (fun _ ↦ (isTwoEigenvalueAtom_negCompleteAtom (r := 3) (by norm_num)).isSymm) H ξ
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_maxEigenvalue hMneg
  let v : Fin 3 × Fin n → ℝ := (hMneg.eigenvectorBasis i).ofLp
  have hv_pos : 0 < v ⬝ᵥ v := by
    have h1 := hMneg.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at h1
    have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) h1
    simp only [one_pow] at hsq
    rw [Real.sq_sqrt (Finset.sum_nonneg fun u _ ↦ sq_nonneg _)] at hsq
    have : v ⬝ᵥ v = 1 := by simpa [dotProduct, sq, v, Real.norm_eq_abs, sq_abs] using hsq
    linarith
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (posSemidef_sub_minEigenvalue_smul_one hM)).2 v
  have hAv : instanceAdjMatrix (fun _ ↦ completeAtom 3) H ξ *ᵥ v =
      (-(maxEigenvalue hMneg)) • v := by
    have h1 := hMneg.mulVec_eigenvectorBasis i
    rw [hi] at h1
    dsimp only [A, Aneg] at hneg_eq
    have h2' : -(instanceAdjMatrix (fun _ ↦ completeAtom 3) H ξ *ᵥ v) =
        maxEigenvalue hMneg • v := by
      simpa [v, hneg_eq, Matrix.neg_mulVec] using h1
    have h3 := congr_arg Neg.neg h2'
    simpa [neg_smul] using h3
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpsd
  have hmin_le : minEigenvalue hM ≤ -2 := by nlinarith
  have hgt : (-2 : ℝ) < 2 + (-1 : ℝ) - rX 2 (-1) 2 := by
    rw [rX_eq, alphaGr_eq]
    have hsq : (2 * Real.sqrt (((2 : ℕ) - 1 : ℝ) * -(2 * -1))) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (((2 : ℕ) - 1 : ℝ) * -(2 * -1))]
  exact lt_of_le_of_lt hmin_le hgt

/-- **Counterexample 3 (Vertex-count factor `|V(I_n)| = r · n` vs. `n`, Theorems 24 / 48 / 88)**:
For `K_2` (`r = 2, c = 2, λ₁ = 1, λ₂ = -1, r_X = 2`) at `n = 1` with `H = id`, `ξ = 1`, the
unit-diagonal PSD matrix `J_2` achieves `tr(A_I J_2) = 4 = (λ₁ + λ₂ + r_X) · (r · n)`, which
strictly exceeds `(λ₁ + λ₂ + r_X + 1/2) · n = 2.5`. -/
theorem counterexample_vertex_count_factor :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ completeAtom 2
    let H : ConstraintLift 2 2 1 := fun _ _ ↦ Equiv.refl (Fin 1)
    let ξ : SignAssignment 2 2 1 := fun _ _ ↦ 1
    ∃ X : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ,
      X.PosSemidef ∧ (∀ u, X u u = 1) ∧
      (1 + (-1 : ℝ) + rX 1 (-1) 2 + 1 / 2) * (1 : ℝ) <
        (instanceAdjMatrix A H ξ * X).trace := by
  intro A H ξ
  let X : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hX : X.PosSemidef := by
    have hgram : X = Matrix.of fun (_ _ : Fin 2 × Fin 1) ↦ ⟪(1 : ℝ), (1 : ℝ)⟫ := by
      ext u v; simp [X]
    rw [hgram]
    exact TwoXORInstance.posSemidef_gram (fun _ : Fin 2 × Fin 1 ↦ (1 : ℝ))
  refine ⟨X, hX, fun _ ↦ rfl, ?_⟩
  have htr : (instanceAdjMatrix A H ξ * X).trace = 4 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X, Matrix.of_apply, mul_one,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, instanceAdjMatrix_apply,
      signedAtomWeight_eq, ξ, Units.val_one, Int.cast_one, one_mul, H, Equiv.refl_apply,
      ↓reduceIte, A, completeAtom_apply]
    norm_num
  have hrX : rX 1 (-1) 2 = 2 := by
    rw [rX_eq, alphaGr_eq]; norm_num
  rw [htr, hrX]
  norm_num

/-- **Counterexample 4 (Literal vertex-level Definition 17 allows correlated equal vertex signs)**:
On `K_2` at `c = 3` (`λ₁ = 1, λ₂ = -1, r_X = 2√2 < 3`), the correlated vertex-sign law
`ξ^{(f)}_0 = ξ^{(f)}_1 = σ_f ~ Unif({±1})` is 1-wise uniform on every individual vertex slot
`i ∈ Fin 2`, yet produces edge signs `σ_f^2 = +1` identically, so **every** `n`-lift `H` (`n ≥ 1`)
deterministically has top eigenvalue `≥ 3 > 2√2 = λ₁ + λ₂ + r_X`. -/
theorem counterexample_correlated_vertex_signs_def17 {n : ℕ} (hn : 1 ≤ n)
    (H : ConstraintLift 2 3 n) (σ : Fin 3 × Fin n → ℤˣ) :
    let ξ : SignAssignment 2 3 n := fun f _ ↦ σ f
    have : Nonempty (Fin 2 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
    1 + (-1 : ℝ) + rX 1 (-1) 3 <
      maxEigenvalue (instanceAdjMatrix_isHermitian
        (fun _ ↦ (isTwoEigenvalueAtom_completeAtom (r := 2) (by norm_num)).isSymm) H ξ) := by
  intro ξ
  let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ completeAtom 2
  have : Nonempty (Fin 2 × Fin n) := ⟨(0, ⟨0, by omega⟩)⟩
  let ones : Fin 2 × Fin n → ℝ := fun _ ↦ 1
  have heig : instanceAdjMatrix A H ξ *ᵥ ones = (3 : ℝ) • ones := by
    ext ⟨i, a⟩
    simp only [Matrix.mulVec, dotProduct, instanceAdjMatrix_apply, ones, mul_one, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin 3,
        (∑ u : Fin 2 × Fin n,
          if H i j a = H u.1 j u.2 then signedAtomWeight A ξ j (H i j a) i u.1 else 0) = 1 := by
      intro j
      set b := H i j a
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i' : Fin 2,
          (∑ a' : Fin n, if b = H i' j a' then signedAtomWeight A ξ j b i i' else 0) =
          if i' = i then 0 else 1 := by
        intro i'
        rw [Finset.sum_eq_single ((H i' j).symm b)]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte, signedAtomWeight_eq, ξ, A,
            completeAtom_apply]
          have hsq : ((σ (j, b) : ℤ) : ℝ) * ((σ (j, b) : ℤ) : ℝ) = 1 := by
            rcases Int.units_eq_one_or (σ (j, b)) with h | h <;> simp [h]
          by_cases h : i' = i
          · subst h; simp
          · have hne : i ≠ i' := Ne.symm h
            simp [h, hne, hsq]
        · intro a' _ hne
          have hne' : b ≠ H i' j a' := fun h ↦ hne ((Equiv.symm_apply_eq _).mpr h).symm
          simp [hne']
        · intro h
          exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      fin_cases i <;> simp [Fin.sum_univ_two]
    simp_rw [hterm, Fin.sum_univ_three]
    norm_num
  have h3_le : (3 : ℝ) ≤ maxEigenvalue (instanceAdjMatrix_isHermitian
      (fun _ ↦ (isTwoEigenvalueAtom_completeAtom (r := 2) (by norm_num)).isSymm) H ξ) := by
    let hM := instanceAdjMatrix_isHermitian
      (fun _ ↦ (isTwoEigenvalueAtom_completeAtom (r := 2) (by norm_num)).isSymm) H ξ
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_maxEigenvalue_smul_one_sub hM)).2 ones
    have hv_pos : 0 < ones ⬝ᵥ ones := by
      simp only [dotProduct, ones, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    dsimp only [A] at heig
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpsd
    nlinarith
  have hlt : 1 + (-1 : ℝ) + rX 1 (-1) 3 < 3 := by
    rw [rX_eq, alphaGr_eq]
    have hsq : (2 * Real.sqrt (((3 : ℕ) - 1 : ℝ) * -(1 * -1))) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (((3 : ℕ) - 1 : ℝ) * -(1 * -1))]
  exact lt_of_lt_of_le hlt h3_le

end Papers.lipics_stacs_2020_50
