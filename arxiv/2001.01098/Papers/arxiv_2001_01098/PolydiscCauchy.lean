module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.MeasurableSpace

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2001_01098.MagnusRecursion
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Polydisc Cauchy Coefficient Extraction

Bivariate Cauchy integral Taylor coefficient extraction on a polydisc for matrix-valued functions
in Kamm, Pagliarani, and Pascucci, *On the stochastic Magnus expansion and its application to
SPDEs* (`arXiv:2001.01098v5`):

1. `polydiscBivCoeff`, `polydiscBivCoeff_def`: real part of the bivariate Cauchy integral Taylor
   coefficient on the bidisc of radius `R` centered at `0`.
2. `norm_polydiscBivCoeff_le`: uniform Cauchy spectral-norm bound on `polydiscBivCoeff`.
3. `polydisc_real_taylor_representation`: convergent homogeneous bivariate real Taylor expansion on
   `(-R, R)²` for functions continuous on the closed bidisc, separately holomorphic on the open
   bidisc, and real-valued on `(-R, R)²`.
4. `measurable_and_continuousOn_polydiscBivCoeff`: adaptedness and a.s. path continuity of the
   extracted Cauchy coefficients `polydiscBivCoeff`.

All proofs use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2001_01098.polydiscBivCoeff`, `polydiscBivCoeff_def`
- `Papers.arxiv_2001_01098.norm_polydiscBivCoeff_le`
- `Papers.arxiv_2001_01098.polydisc_real_taylor_representation`
- `Papers.arxiv_2001_01098.measurable_and_continuousOn_polydiscBivCoeff`

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`):
  Cauchy bivariate coefficient extraction for the proof of Theorem `\label{th:convergence}`
  Part (ii).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-! ### Polydisc Cauchy Coefficient Extraction -/

section PolydiscCauchy

private lemma opNorm_re_matrix_le' {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M.map Complex.re‖ ≤ ‖M‖ := by
  let Mre : Matrix (Fin d) (Fin d) ℝ := M.map Complex.re
  rw [← l2_opNorm_toEuclideanCLM (A := Mre)]
  refine (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Mre).opNorm_le_bound (norm_nonneg M) fun x ↦ ?_
  let z : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i ↦ (x.ofLp i : ℂ))
  have hz_eq : ‖z‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [z])
  have hle : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Mre x‖ ≤
      ‖toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M z‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hre : (Mre *ᵥ x.ofLp) i = ((M *ᵥ z.ofLp) i).re := by
        simp [Mre, z, mulVec, dotProduct]
      rw [ofLp_toEuclideanCLM, ofLp_toEuclideanCLM, hre, Real.norm_eq_abs, sq_abs]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  have hop := (toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M).le_opNorm z
  rw [l2_opNorm_toEuclideanCLM, hz_eq] at hop; exact hle.trans hop

private lemma opNorm_im_matrix_le' {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M.map Complex.im‖ ≤ ‖M‖ := by
  rw [show M.map Complex.im = ((-Complex.I) • M).map Complex.re by ext i j; simp]
  refine (opNorm_re_matrix_le' _).trans ?_
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]

private def fin2NatEquiv : (Fin 2 → ℕ) ≃ ℕ × ℕ where
  toFun α := (α 0, α 1)
  invFun p := ![p.1, p.2]
  left_inv α := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

/-- Real part of the bivariate Cauchy integral Taylor coefficient of `f` on the bidisc of radius
`R` centered at `0`. -/
def polydiscBivCoeff {d : ℕ} (f : (Fin 2 → ℂ) → Matrix (Fin d) (Fin d) ℂ) (R : ℝ) (a b : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2) •
    ∯ z in T(0, fun _ : Fin 2 ↦ R), ((z 0 ^ (a + 1) * z 1 ^ (b + 1))⁻¹) • f z).map Complex.re

/-- Definitional expansion of `polydiscBivCoeff`. -/
theorem polydiscBivCoeff_def {d : ℕ} (f : (Fin 2 → ℂ) → Matrix (Fin d) (Fin d) ℂ) (R : ℝ)
    (a b : ℕ) :
    polydiscBivCoeff f R a b =
      (((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2) •
        ∯ z in T(0, fun _ : Fin 2 ↦ R),
          ((z 0 ^ (a + 1) * z 1 ^ (b + 1))⁻¹) • f z).map Complex.re := by
  unfold polydiscBivCoeff; rfl

/-- Cauchy estimate for `polydiscBivCoeff` from a uniform spectral-norm bound on the distinguished
boundary `T(0, (R, R))`. -/
theorem norm_polydiscBivCoeff_le {d : ℕ} {f : (Fin 2 → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    {R M : ℝ} (hR : 0 < R)
    (hf : ∀ z ∈ Set.univ.pi (fun _ : Fin 2 ↦ Metric.sphere (0 : ℂ) R), ‖f z‖ ≤ M) (a b : ℕ) :
    ‖polydiscBivCoeff f R a b‖ ≤ M / R ^ (a + b) := by
  rw [polydiscBivCoeff_def]
  refine (opNorm_re_matrix_le' _).trans ?_
  have hc := norm_torusIntegral_cauchyCoeff_le (f := f) (c := 0) (R := fun _ : Fin 2 ↦ R)
    (M := M) (fun _ ↦ hR) hf ![a, b]
  have hprod : (fun z : Fin 2 → ℂ ↦
      (∏ i : Fin 2, (z i - (0 : Fin 2 → ℂ) i) ^ (![a, b] i + 1))⁻¹ • f z) =
      fun z : Fin 2 → ℂ ↦ (z 0 ^ (a + 1) * z 1 ^ (b + 1))⁻¹ • f z := by
    ext z i j; simp [Fin.prod_univ_two]
  rw [hprod] at hc
  refine hc.trans_eq ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    inv_pow, div_eq_mul_inv, pow_add, mul_inv]

/-- On the real bidisc `(-R, R)²`, a matrix-valued function continuous on the closed bidisc,
separately holomorphic on the open bidisc, and real-valued on `(-R, R)²` equals the complexified
homogeneous bivariate Taylor series with real coefficients `polydiscBivCoeff f R`. -/
theorem polydisc_real_taylor_representation {d : ℕ} {R : ℝ} (hR : 0 < R)
    {f : (Fin 2 → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hf_cont : ContinuousOn f (Set.univ.pi fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) R))
    (hf_diff : ∀ z ∈ Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) R), ∀ i : Fin 2,
      z i ∈ Metric.ball (0 : ℂ) R →
        DifferentiableAt ℂ (fun x ↦ f (Function.update z i x)) (z i))
    (hf_real : ∀ ε δ : ℝ, |ε| < R → |δ| < R → (f ![((ε : ℂ)), ((δ : ℂ))]).map Complex.im = 0) :
    (∀ r : ℝ, 0 < r → r < R →
      Summable (fun p : ℕ × ℕ ↦ ‖polydiscBivCoeff f R p.1 p.2‖ * r ^ (p.1 + p.2))) ∧
    (∀ ε δ : ℝ, |ε| < R → |δ| < R →
      f ![((ε : ℂ)), ((δ : ℂ))] =
        (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1),
          (ε ^ r * δ ^ (n - r)) • polydiscBivCoeff f R r (n - r)).map Complex.ofRealHom) := by
  let cC : ℕ → ℕ → Matrix (Fin d) (Fin d) ℂ := fun a b ↦
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2) •
      ∯ z in T(0, fun _ : Fin 2 ↦ R), ((z 0 ^ (a + 1) * z 1 ^ (b + 1))⁻¹) • f z
  let cIm : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ := fun a b ↦ (cC a b).map Complex.im
  have hK : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) R
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf_cont
  have hM_nn : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 fun _ _ ↦ by simp [hR.le])
  have hM_sph : ∀ z ∈ Set.univ.pi (fun _ : Fin 2 ↦ Metric.sphere (0 : ℂ) R), ‖f z‖ ≤ M :=
    fun z hz ↦ hM z fun i _ ↦ Metric.sphere_subset_closedBall (hz i trivial)
  have hcC_bd (a b : ℕ) : ‖cC a b‖ ≤ M / R ^ (a + b) := by
    have hc := norm_torusIntegral_cauchyCoeff_le (f := f) (c := 0) (R := fun _ : Fin 2 ↦ R)
      (M := M) (fun _ ↦ hR) hM_sph ![a, b]
    have hprod : (fun z : Fin 2 → ℂ ↦
        (∏ i : Fin 2, (z i - (0 : Fin 2 → ℂ) i) ^ (![a, b] i + 1))⁻¹ • f z) =
        fun z : Fin 2 → ℂ ↦ (z 0 ^ (a + 1) * z 1 ^ (b + 1))⁻¹ • f z := by
      ext z i j; simp [Fin.prod_univ_two]
    rw [hprod] at hc
    refine hc.trans_eq ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      inv_pow, div_eq_mul_inv, pow_add, mul_inv]
  have hsum_geom {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
      Summable (fun p : ℕ × ℕ ↦ (M / R ^ (p.1 + p.2)) * r ^ (p.1 + p.2)) := by
    have hq : 0 ≤ r / R ∧ r / R < 1 := ⟨div_nonneg hr0 hR.le, (div_lt_one hR).mpr hrR⟩
    have hg : Summable (fun k : ℕ ↦ (r / R) ^ k) := summable_geometric_of_lt_one hq.1 hq.2
    have hprod : Summable (fun p : ℕ × ℕ ↦ (r / R) ^ p.1 * (r / R) ^ p.2) :=
      summable_mul_of_summable_norm (hg.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm)
        (hg.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm)
    refine (hprod.mul_left M).congr fun p ↦ ?_
    rw [pow_add, pow_add, div_pow, div_pow]; field_simp [hR.ne']
  have hsum_re : ∀ r : ℝ, 0 < r → r < R →
      Summable (fun p : ℕ × ℕ ↦ ‖polydiscBivCoeff f R p.1 p.2‖ * r ^ (p.1 + p.2)) :=
    fun r hr0 hrR ↦ (hsum_geom hr0.le hrR).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦
      mul_le_mul_of_nonneg_right
        (norm_polydiscBivCoeff_le hR hM_sph p.1 p.2) (by positivity)
  have hhasSum (ε δ : ℝ) (hε : |ε| < R) (hδ : |δ| < R) :
      HasSum (fun p : ℕ × ℕ ↦ (((ε : ℂ) ^ p.1 * (δ : ℂ) ^ p.2) • cC p.1 p.2))
        (f ![((ε : ℂ)), ((δ : ℂ))]) := by
    have hw : ∀ i : Fin 2, ‖(![((ε : ℂ)), ((δ : ℂ))] : Fin 2 → ℂ) i‖ < R := by
      intro i; fin_cases i
      · simpa using hε
      · simpa using hδ
    have hs := hf_cont.hasSum_torusIntegral_cauchyCoeff (c := 0) hf_diff hw
    rw [show (0 : Fin 2 → ℂ) + ![((ε : ℂ)), ((δ : ℂ))] = ![((ε : ℂ)), ((δ : ℂ))] from
      zero_add _] at hs
    refine (fin2NatEquiv.symm.hasSum_iff.mpr hs).congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, fin2NatEquiv, Equiv.coe_fn_symm_mk, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero, cC]
  have himCLM : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ ↦ A.map Complex.im) :=
    continuous_matrix fun i j ↦ Complex.continuous_im.comp (continuous_id.matrix_elem i j)
  have him_zero (a b : ℕ) : cIm a b = 0 := by
    have hsum_im : Summable (fun p : ℕ × ℕ ↦ ‖cIm p.1 p.2‖ * (R / 2) ^ (p.1 + p.2)) :=
      (hsum_geom (by positivity) (by linarith)).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦
        mul_le_mul_of_nonneg_right
          ((opNorm_im_matrix_le' _).trans (hcC_bd p.1 p.2)) (by positivity)
    refine bivPowerSeries_coeff_eq_zero_of_eq_zero (R := R / 2) (by positivity) hsum_im ?_ a b
    intro ε δ hε hδ
    have hεR : |ε| < R := hε.trans (by linarith)
    have hδR : |δ| < R := hδ.trans (by linarith)
    let imMap : Matrix (Fin d) (Fin d) ℂ →+ Matrix (Fin d) (Fin d) ℝ :=
      { toFun := fun A ↦ A.map Complex.im
        map_zero' := by ext i j; simp
        map_add' := fun A B ↦ by ext i j; simp }
    have hs_im : HasSum (fun p : ℕ × ℕ ↦ (ε ^ p.1 * δ ^ p.2) • cIm p.1 p.2) 0 := by
      have h1 := (hhasSum ε δ hεR hδR).map imMap himCLM
      rw [show imMap (f ![((ε : ℂ)), ((δ : ℂ))]) = 0 from hf_real ε δ hεR hδR] at h1
      refine h1.congr_fun fun p ↦ ?_
      ext i j; simp [imMap, cIm, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hnorm_im : Summable (fun p : ℕ × ℕ ↦ ‖(ε ^ p.1 * δ ^ p.2) • cIm p.1 p.2‖) := by
      refine hsum_im.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, pow_add]
      have h1 : |ε| ^ p.1 * |δ| ^ p.2 ≤ (R / 2) ^ p.1 * (R / 2) ^ p.2 :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hε.le _)
          (pow_le_pow_left₀ (abs_nonneg _) hδ.le _) (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring)
    have hhom_im := summable_and_tsum_hom_of_summable_norm
      (f := fun a b ↦ (ε ^ a * δ ^ b) • cIm a b) hnorm_im
    rw [← hhom_im.2, hs_im.tsum_eq]
  refine ⟨hsum_re, fun ε δ hε hδ ↦ ?_⟩
  set r := max (max |ε| |δ|) (R / 2)
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hrR : r < R := max_lt (max_lt hε hδ) (by linarith)
  have hεr : |ε| ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hδr : |δ| ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hnorm_re :
      Summable (fun p : ℕ × ℕ ↦ ‖(ε ^ p.1 * δ ^ p.2) • polydiscBivCoeff f R p.1 p.2‖) :=
    (hsum_re r hr0 hrR).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, pow_add]
      have h1 : |ε| ^ p.1 * |δ| ^ p.2 ≤ r ^ p.1 * r ^ p.2 :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hεr _)
          (pow_le_pow_left₀ (abs_nonneg _) hδr _) (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring)
  let ofRealMap : Matrix (Fin d) (Fin d) ℝ →+ Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun A ↦ A.map Complex.ofRealHom
      map_zero' := by ext i j; simp
      map_add' := fun A B ↦ by ext i j; simp }
  have hofRealCont : Continuous ofRealMap :=
    continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_id.matrix_elem i j)
  have hhom := summable_and_tsum_hom_of_summable_norm
    (f := fun a b ↦ (ε ^ a * δ ^ b) • polydiscBivCoeff f R a b) hnorm_re
  have hhs_re : HasSum (fun p : ℕ × ℕ ↦ (ε ^ p.1 * δ ^ p.2) • polydiscBivCoeff f R p.1 p.2)
      (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (ε ^ k * δ ^ (n - k)) • polydiscBivCoeff f R k (n - k)) := by
    rw [← hhom.2]; exact hnorm_re.of_norm.hasSum
  have hhs_C' : HasSum (fun p : ℕ × ℕ ↦ (((ε : ℂ) ^ p.1 * (δ : ℂ) ^ p.2) • cC p.1 p.2))
      ((∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (ε ^ k * δ ^ (n - k)) • polydiscBivCoeff f R k (n - k)).map Complex.ofRealHom) := by
    refine (hhs_re.map ofRealMap hofRealCont).congr_fun fun p ↦ ?_
    ext i j
    have himij : (cC p.1 p.2 i j).im = 0 := by
      simpa [cIm] using congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) (him_zero p.1 p.2)
    have hreij : (polydiscBivCoeff f R p.1 p.2 i j : ℂ) = cC p.1 p.2 i j :=
      Complex.ext (by simp [polydiscBivCoeff_def, cC]) (by simp [himij])
    simp [ofRealMap, hreij]
  exact (hhasSum ε δ hε hδ).unique hhs_C'

private lemma measurable_uncurry_caratheodory {X E : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {m : MeasurableSpace Ω} {G : Ω → X → E}
    (hG_meas : ∀ x, Measurable[m] (fun ω ↦ G ω x)) (hG_cont : ∀ ω, Continuous (G ω)) :
    @Measurable (Ω × X) E (m.prod inferInstance) _ (Function.uncurry G) := by
  classical
  let : MeasurableSpace Ω := m
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq X
  have hex (n : ℕ) (x : X) : ∃ k : ℕ, dist x (q k) < 1 / ((n : ℝ) + 1) :=
    hq_dense.exists_dist_lt x (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  let idx (n : ℕ) (x : X) : ℕ := Nat.find (hex n x)
  have hidx_sing (n k : ℕ) : MeasurableSet (idx n ⁻¹' {k}) := by
    have hset : idx n ⁻¹' {k} =
        Metric.ball (q k) (1 / ((n : ℝ) + 1)) \
          ⋃ j ∈ Finset.range k, Metric.ball (q j) (1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, Metric.mem_ball, mem_iUnion,
        Finset.mem_range, not_exists, idx]
      rw [Nat.find_eq_iff]
    rw [hset]
    exact Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.biUnion (to_countable _) fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  let Gn (n : ℕ) (p : Ω × X) : E := G p.1 (q (idx n p.2))
  have hGn_meas (n : ℕ) : Measurable (Gn n) := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hpre : Gn n ⁻¹' U = ⋃ k : ℕ, ((fun ω ↦ G ω (q k)) ⁻¹' U) ×ˢ (idx n ⁻¹' {k}) := by
      ext ⟨ω, x⟩
      simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff, Gn]
      exact ⟨fun h ↦ ⟨idx n x, h, rfl⟩, fun ⟨k, hk, hkx⟩ ↦ hkx ▸ hk⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      MeasurableSet.prod (hG_meas (q k) hU.measurableSet) (hidx_sing n k)
  refine measurable_of_tendsto_metrizable hGn_meas (tendsto_pi_nhds.mpr fun ⟨ω, x⟩ ↦ ?_)
  have hq_tend : Tendsto (fun n ↦ q (idx n x)) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_comm]
    exact (Nat.find_spec (hex n x)).trans_le
      ((one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)).trans hN.le)
  exact ((hG_cont ω).tendsto x).comp hq_tend

/-- Adaptedness and a.s. path continuity of the polydisc Cauchy coefficients `polydiscBivCoeff`. -/
theorem measurable_and_continuousOn_polydiscBivCoeff {d : ℕ} {T : ℝ≥0} {R : ℝ} (hR : 0 < R)
    {F : ℝ≥0 → Ω → (Fin 2 → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hF_meas : ∀ t ≤ T, ∀ z ∈ Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) R),
      Measurable[ℱ t] (fun ω ↦ F t ω z))
    (hF_cont_z : ∀ t ≤ T, ∀ ω,
      ContinuousOn (F t ω) (Set.univ.pi fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) R))
    (hF_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun p : ℝ≥0 × (Fin 2 → ℂ) ↦ F p.1 ω p.2)
        (Icc 0 T ×ˢ Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) R)))
    (a b : ℕ) :
    (∀ t ≤ T, Measurable[ℱ t] (fun ω ↦ polydiscBivCoeff (F t ω) R a b)) ∧
    (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ polydiscBivCoeff (F t ω) R a b) (Icc 0 T)) := by
  let φ : (Fin 2 → ℝ) → (Fin 2 → ℂ) := torusMap 0 (fun _ : Fin 2 ↦ R)
  have hφ_cont : Continuous φ := continuous_torusMap 0 (fun _ : Fin 2 ↦ R)
  have hφ_mem (θ : Fin 2 → ℝ) :
      φ θ ∈ Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) R) :=
    fun i _ ↦ Metric.sphere_subset_closedBall
      (torusMap_mem_pi_sphere (c := 0) (R := fun _ : Fin 2 ↦ R) (fun _ ↦ hR.le) θ i trivial)
  let K_wt : (Fin 2 → ℝ) → ℂ := fun θ ↦
    (∏ i : Fin 2, (R : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I) * Complex.I) *
      (φ θ 0 ^ (a + 1) * φ θ 1 ^ (b + 1))⁻¹
  have hK_cont : Continuous K_wt := by
    have hfac (i : Fin 2) : Continuous (fun θ : Fin 2 → ℝ ↦
        (R : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I) * Complex.I) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const))).mul
        continuous_const
    have h1 : Continuous (fun θ : Fin 2 → ℝ ↦
        ∏ i : Fin 2, (R : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I) * Complex.I) :=
      ((hfac 0).mul (hfac 1)).congr fun θ ↦ by simp only [Pi.mul_apply, Fin.prod_univ_two]
    have h2 : Continuous (fun θ : Fin 2 → ℝ ↦ (φ θ 0 ^ (a + 1) * φ θ 1 ^ (b + 1))⁻¹) := by
      refine Continuous.inv₀
        ((((continuous_apply 0).comp hφ_cont).pow (a + 1)).mul
          (((continuous_apply 1).comp hφ_cont).pow (b + 1))) fun θ ↦ mul_ne_zero ?_ ?_
      · exact pow_ne_zero _ (norm_ne_zero_iff.mp (by
          simpa [φ] using (norm_torusMap_apply_sub_center (c := 0) (R := fun _ : Fin 2 ↦ R)
            θ 0 hR.le).trans_ne hR.ne'))
      · exact pow_ne_zero _ (norm_ne_zero_iff.mp (by
          simpa [φ] using (norm_torusMap_apply_sub_center (c := 0) (R := fun _ : Fin 2 ↦ R)
            θ 1 hR.le).trans_ne hR.ne'))
    exact h1.mul h2
  have hre_cont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M.map Complex.re) :=
    continuous_matrix fun i j ↦ Complex.continuous_re.comp (continuous_id.matrix_elem i j)
  let S_box : Set (Fin 2 → ℝ) := Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2 * Real.pi)
  have hcoeff_eq (g : (Fin 2 → ℂ) → Matrix (Fin d) (Fin d) ℂ) :
      polydiscBivCoeff g R a b =
        (((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2) •
          ∫ θ in S_box, K_wt θ • g (φ θ)).map Complex.re := by
    rw [polydiscBivCoeff_def, torusIntegral]
    congr 2; refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
    simp [K_wt, φ, smul_smul]
  have hcoeff_entry (g : (Fin 2 → ℂ) → Matrix (Fin d) (Fin d) ℂ) (i j : Fin d)
      (hg_cont : Continuous (fun θ : Fin 2 → ℝ ↦ K_wt θ • g (φ θ))) :
      polydiscBivCoeff g R a b i j =
        (((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2) *
          ∫ θ in S_box, K_wt θ * g (φ θ) i j).re := by
    rw [hcoeff_eq]
    let eCLM : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have heval : eCLM (∫ θ in S_box, K_wt θ • g (φ θ)) =
        ∫ θ in S_box, eCLM (K_wt θ • g (φ θ)) :=
      (eCLM.integral_comp_comm
        (hg_cont.integrableOn_Icc (a := (0 : Fin 2 → ℝ)) (b := fun _ ↦ 2 * Real.pi)
          (μ := volume))).symm
    change (((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2) * eCLM (∫ θ in S_box, K_wt θ • g (φ θ))).re = _
    rw [heval]; rfl
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · let : MeasurableSpace Ω := ℱ t
    have hG_meas : ∀ θ : Fin 2 → ℝ, Measurable (fun ω ↦ K_wt θ • F t ω (φ θ)) := fun θ ↦
      (continuous_const_smul (K_wt θ)).measurable.comp (hF_meas t ht (φ θ) (hφ_mem θ))
    have hG_cont : ∀ ω, Continuous (fun θ : Fin 2 → ℝ ↦ K_wt θ • F t ω (φ θ)) := fun ω ↦
      hK_cont.smul ((hF_cont_z t ht ω).comp_continuous hφ_cont hφ_mem)
    have hjoint : StronglyMeasurable (Function.uncurry fun ω θ ↦ K_wt θ • F t ω (φ θ)) :=
      (measurable_uncurry_caratheodory hG_meas hG_cont).stronglyMeasurable
    have hint_meas : StronglyMeasurable (fun ω ↦ ∫ θ in S_box, K_wt θ • F t ω (φ θ)) :=
      hjoint.integral_prod_right
    rw [show (fun ω ↦ polydiscBivCoeff (F t ω) R a b) =
        (fun M : Matrix (Fin d) (Fin d) ℂ ↦
          (((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2) • M).map Complex.re) ∘
        (fun ω ↦ ∫ θ in S_box, K_wt θ • F t ω (φ θ)) from funext fun ω ↦ hcoeff_eq (F t ω)]
    exact (hre_cont.comp (continuous_const_smul _)).measurable.comp hint_meas.measurable
  · filter_upwards [hF_cont] with ω hcω
    have hbox_comp : IsCompact S_box := isCompact_Icc
    have hcomp_prod : IsCompact (Icc (0 : ℝ≥0) T ×ˢ S_box) := isCompact_Icc.prod hbox_comp
    have hμ_fin : IsFiniteMeasure (volume.restrict S_box) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hbox_comp.measure_lt_top⟩
    have hentry_cont (i j : Fin d) :
        ContinuousOn (fun t ↦ polydiscBivCoeff (F t ω) R a b i j) (Icc 0 T) := by
      let Ψ : ℝ≥0 × (Fin 2 → ℝ) → ℂ := fun p ↦ K_wt p.2 * F p.1 ω (φ p.2) i j
      have hΨ_cont : ContinuousOn Ψ (Icc 0 T ×ˢ S_box) :=
        (hK_cont.comp continuous_snd).continuousOn.mul
          ((continuous_id.matrix_elem i j).comp_continuousOn
            (hcω.comp (continuous_fst.prodMk (hφ_cont.comp continuous_snd)).continuousOn
              fun p hp ↦ ⟨hp.1, hφ_mem p.2⟩))
      obtain ⟨C, hC⟩ := hcomp_prod.exists_bound_of_continuousOn hΨ_cont
      have hint_cont :
          ContinuousOn (fun t ↦ ∫ θ in S_box, K_wt θ * F t ω (φ θ) i j) (Icc 0 T) := by
        have hF_meas' : ∀ t ∈ Icc (0 : ℝ≥0) T,
            AEStronglyMeasurable (fun θ ↦ K_wt θ * F t ω (φ θ) i j) (volume.restrict S_box) := by
          intro t ht
          have h1 : Continuous (fun θ : Fin 2 → ℝ ↦ K_wt θ • F t ω (φ θ)) :=
            hK_cont.smul ((hF_cont_z t ht.2 ω).comp_continuous hφ_cont hφ_mem)
          have h2 : Continuous (fun θ : Fin 2 → ℝ ↦ K_wt θ * F t ω (φ θ) i j) :=
            (continuous_id.matrix_elem i j).comp h1
          exact h2.aestronglyMeasurable
        have hF_bd' : ∀ t ∈ Icc (0 : ℝ≥0) T,
            ∀ᵐ θ ∂volume.restrict S_box, ‖K_wt θ * F t ω (φ θ) i j‖ ≤ C :=
          fun t ht ↦ (ae_restrict_mem measurableSet_Icc).mono fun θ hθ ↦ hC (t, θ) ⟨ht, hθ⟩
        have hF_ct' : ∀ᵐ θ ∂volume.restrict S_box,
            ContinuousOn (fun t ↦ K_wt θ * F t ω (φ θ) i j) (Icc 0 T) := by
          refine .of_forall fun θ ↦ continuousOn_const.mul ?_
          have hslice : ContinuousOn (fun t : ℝ≥0 ↦ F t ω (φ θ)) (Icc 0 T) :=
            hcω.comp (continuous_id.prodMk (continuous_const (y := φ θ))).continuousOn
              fun t ht ↦ ⟨ht, hφ_mem θ⟩
          exact (continuous_id.matrix_elem i j).comp_continuousOn hslice
        exact continuousOn_of_dominated (F := fun t θ ↦ K_wt θ * F t ω (φ θ) i j)
          hF_meas' hF_bd' (integrable_const C) hF_ct'
      have hcongr : EqOn (fun t ↦ polydiscBivCoeff (F t ω) R a b i j)
          (fun t ↦ (((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2) *
            ∫ θ in S_box, K_wt θ * F t ω (φ θ) i j).re) (Icc 0 T) := fun t ht ↦
        hcoeff_entry (F t ω) i j
          (hK_cont.smul ((hF_cont_z t ht.2 ω).comp_continuous hφ_cont hφ_mem))
      exact ((Complex.continuous_re.comp
        (continuous_const.mul continuous_id)).comp_continuousOn hint_cont).congr hcongr
    exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_matrix fun i j ↦ continuousOn_iff_continuous_domRestrict.mp (hentry_cont i j))

end PolydiscCauchy

end Papers.arxiv_2001_01098

end
end
