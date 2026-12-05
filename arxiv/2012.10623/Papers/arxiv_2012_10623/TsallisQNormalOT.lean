module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Tong, Kei Kobayashi,
   "Entropy-regularized optimal transport on multivariate normal and q-normal distributions",
   arXiv:2012.10623 (submitted 2020-12-19, updated 2021-03-09), https://arxiv.org/abs/2012.10623.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2012_10623.StudentTAndQNormal
import PaperLib.InformationTheory.Renyi.Barenblatt
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2012_10623.MatrixBures
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Tsallis-Regularized Optimal Transport on Multivariate $q$-Normal Distributions

Global optimality, strict uniqueness, and regularization-parameter characterization for
Tsallis-entropy-regularized quadratic optimal transport between multivariate $q$-normal probability
measures on `EuclideanSpace ℝ ι`, together with a genuine-carrier counterexample refuting the
unrepaired coupling parameter formula under standard Lean axioms.

## Main declarations

- `tsallisJointCoupling`, `tsallisJointCoupling_def`, `isCoupling_tsallisJointCoupling`: joint
  `(1 - correctedTildeQ |ι| q)`-normal coupling on `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` and
  verification that its marginals equal `qNormalMeasure q μ₁ S₁` and `qNormalMeasure q μ₂ S₂`.
- `existsUnique_tsallis_tilde_lambda`: existence and uniqueness of `lam_tilde > 0` solving the
  Tsallis normalization fixed-point equation.
- `tsallisOTPlanObj_tsallisJointCoupling_lt_top`, `tsallisOTPlanObj_tsallisJointCoupling_le`,
  `tsallisOTPlanObj_eq_tsallisJointCoupling_iff`, `tsallisOTCost_qNormalMeasure_eq`: finiteness,
  global Tsallis OT optimality, strict uniqueness over `Π(P, Q)`, and exact infimum evaluation.
- `paperTildeQ_marginal_mismatch_counterexample`: genuine-carrier counterexample on `Fin 1` at
  `q = 3 / 2` proving that no positive-definite joint matrix makes the `(1 - paperTildeQ 1 (3/2))`
  marginal match `qNormalMeasure (3 / 2) 0 1`.

## Source correspondence

- `paper_eng.tex`, Theorem 4.6 (L666--747): `tsallisJointCoupling`,
  `existsUnique_tsallis_tilde_lambda`, `tsallisOTPlanObj_tsallisJointCoupling_le`,
  `tsallisOTPlanObj_eq_tsallisJointCoupling_iff`, `tsallisOTCost_qNormalMeasure_eq`.

## Formalization notes

See `README.md#formalization-notes` for the sign discrepancy in `paperTildeQ` and joint scale
factor `qNormalJointScaleFactor` in Theorem 4.6, refuted by
`paperTildeQ_marginal_mismatch_counterexample`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2012_10623

/-! ### 1. Joint $(1 - \tilde{q})$-Normal Coupling and Marginal Closure -/

section JointCoupling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Joint `(1 - correctedTildeQ |ι| q)`-normal coupling on `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`
with location `(μ₁, μ₂)` and rescaled Bures block scale matrix
`qNormalJointScaleFactor |ι| q • jointCovOpt lam_tilde S₁ S₂`. -/
def tsallisJointCoupling (q lam_tilde : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    (S₁ S₂ : Matrix ι ι ℝ) : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (qNormalMeasure (1 - correctedTildeQ (Fintype.card ι) q)
    (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
    (qNormalJointScaleFactor (Fintype.card ι) q • jointCovOpt lam_tilde S₁ S₂)).map
    EuclideanSpace.sumEquivProd

/-- Definitional unfolding of `tsallisJointCoupling`. -/
theorem tsallisJointCoupling_def (q lam_tilde : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    (S₁ S₂ : Matrix ι ι ℝ) :
    tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂ =
      (qNormalMeasure (1 - correctedTildeQ (Fintype.card ι) q)
        (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
        (qNormalJointScaleFactor (Fintype.card ι) q • jointCovOpt lam_tilde S₁ S₂)).map
        EuclideanSpace.sumEquivProd := by
  rfl

private lemma tsallis_param_identities {n : ℕ} {q : ℝ} (hq1 : 1 < q)
    (hq2 : q < 1 + 2 / ((n : ℝ) + 2)) :
    let qtilde := correctedTildeQ n q
    let γ_scale := qNormalJointScaleFactor n q
    0 < γ_scale ∧ qtilde < 0 ∧
      (2 * (n : ℝ)) / (2 * (n : ℝ) + 2) < 1 + qtilde ∧ 1 + qtilde < 1 ∧
      1 < 1 - qtilde ∧ 1 - qtilde < 1 + 2 / (2 * (n : ℝ) + 2) ∧
      ((n + n : ℕ) : ℝ) * ((1 - qtilde) - 1) < 2 ∧
      qNormalMarginalParam (n + n) n (1 - qtilde) = q ∧
      qNormalMarginalScaleFactor (n + n) n (1 - qtilde) * γ_scale = 1 ∧
      1 + (n : ℝ) * qtilde / 2 = γ_scale := by
  intro qtilde γ_scale
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hmul2 : ((n : ℝ) + 2) * (q - 1) < 2 := (lt_div_iff₀' hn2).mp (by linarith)
  have hden : 0 < 2 + (n : ℝ) * (q - 1) := by positivity
  have h2n2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hγ : 0 < γ_scale := by
    dsimp only [γ_scale]; rw [qNormalJointScaleFactor_def]; exact div_pos two_pos hden
  have hqt_neg : qtilde < 0 := by
    dsimp only [qtilde]; rw [correctedTildeQ_def]; exact div_neg_of_neg_of_pos (by linarith) hden
  have hgap : 0 < (1 + qtilde) - (2 * (n : ℝ)) / (2 * (n : ℝ) + 2) := by
    have heq : (1 + qtilde) - (2 * (n : ℝ)) / (2 * (n : ℝ) + 2) =
        2 * (2 - ((n : ℝ) + 2) * (q - 1)) / ((2 * (n : ℝ) + 2) * (2 + (n : ℝ) * (q - 1))) := by
      dsimp only [qtilde]; rw [correctedTildeQ_def]; field_simp [hden.ne', h2n2.ne']; ring
    rw [heq]; exact div_pos (by linarith) (mul_pos h2n2 hden)
  have h1mqt_hi : 1 - qtilde < 1 + 2 / (2 * (n : ℝ) + 2) := by
    have hsum : (2 * (n : ℝ)) / (2 * (n : ℝ) + 2) + 2 / (2 * (n : ℝ) + 2) = 1 := by
      field_simp [h2n2.ne']
    linarith
  have h2n_lt : ((n + n : ℕ) : ℝ) * ((1 - qtilde) - 1) < 2 := by
    rw [Nat.cast_add, ← two_mul]
    have hlt : (2 * (n : ℝ) + 2) * ((1 - qtilde) - 1) < 2 :=
      (lt_div_iff₀' h2n2).mp (by linarith)
    nlinarith
  have hm_den : 2 - (((n + n : ℕ) : ℝ) - (n : ℝ)) * ((1 - qtilde) - 1) =
      4 / (2 + (n : ℝ) * (q - 1)) := by
    rw [Nat.cast_add]; dsimp only [qtilde]; rw [correctedTildeQ_def]
    field_simp [hden.ne']; ring
  refine ⟨hγ, hqt_neg, by linarith, by linarith, by linarith, h1mqt_hi, h2n_lt, ?_, ?_, ?_⟩
  · rw [qNormalMarginalParam_def, hm_den]
    dsimp only [qtilde]; rw [correctedTildeQ_def]; field_simp [hden.ne']; ring
  · rw [qNormalMarginalScaleFactor_def, hm_den]
    dsimp only [γ_scale]; rw [qNormalJointScaleFactor_def]; field_simp [hden.ne']; ring
  · dsimp only [qtilde, γ_scale]; rw [correctedTildeQ_def, qNormalJointScaleFactor_def]
    field_simp [hden.ne']; ring

/-- For every `0 < lam_tilde`, `tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂` is a coupling of
`qNormalMeasure q μ₁ S₁` and `qNormalMeasure q μ₂ S₂` across `1 < q < 1 + 2 / (|ι| + 2)`. -/
theorem isCoupling_tsallisJointCoupling {q lam_tilde : ℝ}
    (hq1 : 1 < q) (hq2 : q < 1 + 2 / ((Fintype.card ι : ℝ) + 2)) (hlam_tilde : 0 < lam_tilde)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    TauCeti.IsCoupling (tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂)
      (qNormalMeasure q μ₁ S₁) (qNormalMeasure q μ₂ S₂) := by
  obtain ⟨hγ, _, _, _, h1mqt, _, h2n_lt, hm_param, hm_scale, _⟩ := tsallis_param_identities hq1 hq2
  set qtilde := correctedTildeQ (Fintype.card ι) q
  set γ_scale := qNormalJointScaleFactor (Fintype.card ι) q
  set e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)
  have hS_joint : (γ_scale • jointCovOpt lam_tilde S₁ S₂).PosDef :=
    (posDef_jointCovOpt hlam_tilde hS₁ hS₂).smul hγ
  have hb1 : (γ_scale • jointCovOpt lam_tilde S₁ S₂).toBlocks₁₁ = γ_scale • S₁ := by
    ext i j; simp [jointCovOpt_def, Matrix.toBlocks₁₁]
  have hb2 : (γ_scale • jointCovOpt lam_tilde S₁ S₂).toBlocks₂₂ = γ_scale • S₂ := by
    ext i j; simp [jointCovOpt_def, Matrix.toBlocks₂₂]
  refine ⟨?_, ?_⟩
  · rw [tsallisJointCoupling_def, Measure.fst,
      Measure.map_map measurable_fst e.continuous.measurable]
    change (qNormalMeasure (1 - qtilde) (e.symm (μ₁, μ₂))
      (γ_scale • jointCovOpt lam_tilde S₁ S₂)).map (fun z ↦ (e z).1) = _
    rw [qNormalMeasure_map_fst h1mqt h2n_lt (e.symm (μ₁, μ₂)) hS_joint,
      ContinuousLinearEquiv.apply_symm_apply, hb1, smul_smul, hm_param, hm_scale, one_smul]
  · rw [tsallisJointCoupling_def, Measure.snd,
      Measure.map_map measurable_snd e.continuous.measurable]
    change (qNormalMeasure (1 - qtilde) (e.symm (μ₁, μ₂))
      (γ_scale • jointCovOpt lam_tilde S₁ S₂)).map (fun z ↦ (e z).2) = _
    rw [qNormalMeasure_map_snd h1mqt h2n_lt (e.symm (μ₁, μ₂)) hS_joint,
      ContinuousLinearEquiv.apply_symm_apply, hb2, smul_smul, hm_param, hm_scale, one_smul]

end JointCoupling

/-! ### 2. Existence and Uniqueness of the Tsallis Regularization Parameter $\tilde{\lambda}$ -/

section ExistsUniqueTildeLambda

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sqrt_add_sq_sub_eq_div_pos {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    Real.sqrt (a + x ^ 2) - x = a / (Real.sqrt (a + x ^ 2) + x) := by
  have hden : 0 < Real.sqrt (a + x ^ 2) + x :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) hx
  rw [eq_div_iff hden.ne']
  calc (Real.sqrt (a + x ^ 2) - x) * (Real.sqrt (a + x ^ 2) + x)
      = Real.sqrt (a + x ^ 2) ^ 2 - x ^ 2 := by ring
    _ = a := by rw [Real.sq_sqrt (by positivity)]; ring

/-- Existence and uniqueness of `lam_tilde > 0` solving the Tsallis normalization equation
`γ_scale * lam_tilde * (C_{1 - qtilde}(γ_scale • jointCovOpt lam_tilde S₁ S₂)) ^ qtilde =
lam * (1 + qtilde)` for `1 < q < 1 + 2 / (|ι| + 2)` and `0 < lam`. -/
theorem existsUnique_tsallis_tilde_lambda {q lam : ℝ}
    (hq1 : 1 < q) (hq2 : q < 1 + 2 / ((Fintype.card ι : ℝ) + 2)) (hlam : 0 < lam)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let n := Fintype.card ι
    let qtilde := correctedTildeQ n q
    let γ_scale := qNormalJointScaleFactor n q
    ∃! lam_tilde : ℝ, 0 < lam_tilde ∧
      γ_scale * lam_tilde *
        (qNormalNormConst (1 - qtilde) (γ_scale • jointCovOpt lam_tilde S₁ S₂)) ^ qtilde =
        lam * (1 + qtilde) := by
  intro n qtilde γ_scale
  obtain ⟨hγ, hqt_neg, h1qt_lo, _, h1mqt, _, h2n_lt, _, _, hexp_eq⟩ :=
    tsallis_param_identities hq1 hq2
  have h1qt_pos : 0 < 1 + qtilde :=
    lt_of_le_of_lt (div_nonneg (by positivity) (by positivity)) h1qt_lo
  have hcard_sum : Fintype.card (ι ⊕ ι) = n + n := Fintype.card_sum
  have hq_dom : (1 - qtilde) < 1 ∨
      (1 < 1 - qtilde ∧ (Fintype.card (ι ⊕ ι) : ℝ) * ((1 - qtilde) - 1) < 2) :=
    Or.inr ⟨h1mqt, hcard_sum ▸ h2n_lt⟩
  set K₀ := qNormalNormConst (1 - qtilde) (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
  have hK₀ : 0 < K₀ := qNormalNormConst_pos hq_dom Matrix.PosDef.one
  let hProd := (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian
  let eFin := Fintype.equivOfCardEq (Fintype.card_fin n)
  let ν : Fin n → ℝ := hProd.eigenvalues₀
  have hν_pos : ∀ i : Fin n, 0 < ν i := fun i ↦ by
    have h1 := (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).eigenvalues_pos (eFin i)
    rwa [hProd.eigenvalues_apply_equivOfCardEq] at h1
  let c₀ : ℝ := Real.log γ_scale + qtilde * (Real.log K₀ +
    ((2 * (n : ℝ)) * Real.log γ_scale + (n : ℝ) * Real.log 2 +
      ∑ i : Fin n, Real.log (ν i)) / 2)
  let L : ℝ → ℝ := fun t ↦ c₀ + γ_scale * Real.log t +
    (-qtilde / 2) * ∑ i : Fin n, Real.log (Real.sqrt (ν i + t ^ 2) + t)
  let Φ : ℝ → ℝ := fun t ↦
    γ_scale * t * (qNormalNormConst (1 - qtilde) (γ_scale • jointCovOpt t S₁ S₂)) ^ qtilde
  have hΦ_pos_and_log : ∀ {t : ℝ}, 0 < t → 0 < Φ t ∧ Real.log (Φ t) = L t := by
    intro t ht
    have hSj : (γ_scale • jointCovOpt t S₁ S₂).PosDef :=
      (posDef_jointCovOpt ht hS₁ hS₂).smul hγ
    have hCt : 0 < qNormalNormConst (1 - qtilde) (γ_scale • jointCovOpt t S₁ S₂) :=
      qNormalNormConst_pos hq_dom hSj
    have hΦ_pos : 0 < Φ t := mul_pos (mul_pos hγ ht) (Real.rpow_pos_of_pos hCt qtilde)
    refine ⟨hΦ_pos, ?_⟩
    have hfac : ∀ i : Fin n,
        Real.sqrt (ν i + t ^ 2) - t = ν i / (Real.sqrt (ν i + t ^ 2) + t) :=
      fun i ↦ sqrt_add_sq_sub_eq_div_pos (hν_pos i) ht.le
    have hterm_pos : ∀ i : Fin n, 0 < ν i / (Real.sqrt (ν i + t ^ 2) + t) := fun i ↦
      div_pos (hν_pos i) (add_pos (Real.sqrt_pos.mpr (add_pos (hν_pos i) (sq_pos_of_pos ht))) ht)
    have hdet_eq : (γ_scale • jointCovOpt t S₁ S₂).det = γ_scale ^ (n + n) *
        ((2 * t) ^ n * ∏ i : Fin n, (ν i / (Real.sqrt (ν i + t ^ 2) + t))) := by
      rw [Matrix.det_smul, hcard_sum, det_jointCovOpt t hS₁ hS₂,
        det_symCrossCovOpt_eq_prod_eigenvalues₀ t hS₁ hS₂ hProd]
      congr 2; exact Finset.prod_congr rfl fun i _ ↦ hfac i
    have hprod_pos : 0 < ∏ i : Fin n, (ν i / (Real.sqrt (ν i + t ^ 2) + t)) :=
      Finset.prod_pos fun i _ ↦ hterm_pos i
    have hsum_div : ∑ i : Fin n, Real.log (ν i / (Real.sqrt (ν i + t ^ 2) + t)) =
        (∑ i : Fin n, Real.log (ν i)) -
          ∑ i : Fin n, Real.log (Real.sqrt (ν i + t ^ 2) + t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Real.log_div (hν_pos i).ne' ?_
      exact (add_pos (Real.sqrt_pos.mpr (add_pos (hν_pos i) (sq_pos_of_pos ht))) ht).ne'
    have hlog_det : Real.log (γ_scale • jointCovOpt t S₁ S₂).det =
        (2 * (n : ℝ)) * Real.log γ_scale + (n : ℝ) * (Real.log 2 + Real.log t) +
          ((∑ i : Fin n, Real.log (ν i)) -
            ∑ i : Fin n, Real.log (Real.sqrt (ν i + t ^ 2) + t)) := by
      rw [hdet_eq, Real.log_mul (pow_ne_zero _ hγ.ne')
          (mul_pos (pow_pos (by positivity) _) hprod_pos).ne',
        Real.log_mul (pow_ne_zero _ (by positivity)) hprod_pos.ne',
        Real.log_pow, Real.log_pow, Real.log_mul two_ne_zero ht.ne', Nat.cast_add, two_mul,
        Real.log_prod fun i _ ↦ (hterm_pos i).ne', hsum_div]
      dsimp only [n, γ_scale]; ring
    dsimp only [Φ, L, c₀]
    rw [Real.log_mul (mul_pos hγ ht).ne' (Real.rpow_pos_of_pos hCt qtilde).ne',
      Real.log_mul hγ.ne' ht.ne', Real.log_rpow hCt,
      qNormalNormConst_eq_sqrt_det_mul (1 - qtilde) hSj,
      Real.log_mul (Real.sqrt_pos.mpr hSj.det_pos).ne' hK₀.ne',
      Real.log_sqrt hSj.det_pos.le, hlog_det]
    dsimp only [n, qtilde, γ_scale] at hexp_eq ⊢
    linear_combination (Real.log t) * hexp_eq
  have hL_strict : StrictMonoOn L (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have h1 : c₀ + γ_scale * Real.log x < c₀ + γ_scale * Real.log y := by
      have hmul := mul_lt_mul_of_pos_left (Real.log_lt_log hx0 hxy) hγ
      dsimp only [γ_scale]; linarith
    have h2 : (-qtilde / 2) * ∑ i : Fin n, Real.log (Real.sqrt (ν i + x ^ 2) + x) ≤
        (-qtilde / 2) * ∑ i : Fin n, Real.log (Real.sqrt (ν i + y ^ 2) + y) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by linarith)
      have hden_x : 0 < Real.sqrt (ν i + x ^ 2) + x :=
        add_pos (Real.sqrt_pos.mpr (add_pos (hν_pos i) (sq_pos_of_pos hx0))) hx0
      have hsq : x ^ 2 ≤ y ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hx0, abs_of_pos hy]; exact hxy.le)
      exact Real.log_le_log hden_x
        (add_le_add (Real.sqrt_le_sqrt (add_le_add_right hsq (ν i))) hxy.le)
    dsimp only [L]; exact add_lt_add_of_lt_of_le h1 h2
  have hL_cont : ContinuousOn L (Set.Ioi 0) := by
    have hlog_c : ContinuousOn Real.log (Set.Ioi 0) :=
      Real.continuousOn_log.mono fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦
        Set.mem_compl_singleton_iff.mpr hx.out.ne'
    have hterm_c : ∀ i : Fin n,
        Continuous (fun t : ℝ ↦ Real.log (Real.sqrt (ν i + t ^ 2) + t)) := fun i ↦ by
      refine (show Continuous (fun t : ℝ ↦ Real.sqrt (ν i + t ^ 2) + t) by fun_prop).log fun t ↦ ?_
      have hlt : |t| < Real.sqrt (ν i + t ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith [hν_pos i])
      linarith [neg_le_abs t]
    have hsum_c : Continuous (fun t : ℝ ↦
        ∑ i : Fin n, Real.log (Real.sqrt (ν i + t ^ 2) + t)) := by fun_prop
    exact (continuousOn_const.add (continuousOn_const.mul hlog_c)).add
      (continuousOn_const.mul hsum_c.continuousOn)
  set target := Real.log (lam * (1 + qtilde))
  set M_hi := c₀ + (-qtilde / 2) * ∑ i : Fin n, Real.log (Real.sqrt (ν i + 1) + 1)
  set t_lo := min 1 (Real.exp ((target - M_hi) / γ_scale))
  set t_hi := max 1 (Real.exp ((target - c₀) / γ_scale))
  have ht_lo_pos : 0 < t_lo := lt_min zero_lt_one (Real.exp_pos _)
  have ht_lo_le1 : t_lo ≤ 1 := min_le_left _ _
  have ht1_le_hi : 1 ≤ t_hi := le_max_left _ _
  have hL_lo : L t_lo ≤ target := by
    have hsum_le : ∑ i : Fin n, Real.log (Real.sqrt (ν i + t_lo ^ 2) + t_lo) ≤
        ∑ i : Fin n, Real.log (Real.sqrt (ν i + 1) + 1) := by
      refine Finset.sum_le_sum fun i _ ↦ Real.log_le_log
        (add_pos (Real.sqrt_pos.mpr (add_pos (hν_pos i) (sq_pos_of_pos ht_lo_pos))) ht_lo_pos) ?_
      have hsq : t_lo ^ 2 ≤ 1 := by nlinarith
      exact add_le_add (Real.sqrt_le_sqrt (by linarith)) ht_lo_le1
    have hlog_lo : γ_scale * Real.log t_lo ≤ target - M_hi := by
      have h1 : Real.log t_lo ≤ (target - M_hi) / γ_scale :=
        (Real.log_le_iff_le_exp ht_lo_pos).mpr (min_le_right _ _)
      exact (le_div_iff₀' hγ).mp h1
    have hmul_le := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ -qtilde / 2)
    dsimp only [L, M_hi] at hlog_lo ⊢; linarith
  have hL_hi : target ≤ L t_hi := by
    have hsum_nn : 0 ≤ ∑ i : Fin n, Real.log (Real.sqrt (ν i + t_hi ^ 2) + t_hi) :=
      Finset.sum_nonneg fun i _ ↦ Real.log_nonneg
        (by linarith [Real.sqrt_nonneg (ν i + t_hi ^ 2)])
    have hlog_hi : target - c₀ ≤ γ_scale * Real.log t_hi := by
      have h1 : (target - c₀) / γ_scale ≤ Real.log t_hi := by
        rw [← Real.log_exp ((target - c₀) / γ_scale)]
        exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
      exact (div_le_iff₀' hγ).mp h1
    have hmul_nn := mul_nonneg (by linarith : 0 ≤ -qtilde / 2) hsum_nn
    dsimp only [L]; linarith
  obtain ⟨lam_tilde, hmem, hL_eq⟩ := intermediate_value_Icc (ht_lo_le1.trans ht1_le_hi)
    (hL_cont.mono fun x hx ↦ lt_of_lt_of_le ht_lo_pos hx.1) ⟨hL_lo, hL_hi⟩
  have hlt_pos : 0 < lam_tilde := lt_of_lt_of_le ht_lo_pos hmem.1
  have hrhs_pos : 0 < lam * (1 + qtilde) := mul_pos hlam h1qt_pos
  refine ⟨lam_tilde, ⟨hlt_pos, ?_⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  · obtain ⟨hΦ_pos, hlog⟩ := hΦ_pos_and_log hlt_pos
    exact (Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr hΦ_pos) (Set.mem_Ioi.mpr hrhs_pos)).mp
      (hlog.trans hL_eq)
  · obtain ⟨_, hlog_y⟩ := hΦ_pos_and_log hy_pos
    have hLy : L y = target := by rw [← hlog_y]; dsimp only [Φ, target]; rw [hy_eq]
    exact hL_strict.injOn hy_pos hlt_pos (hLy.trans hL_eq.symm)

end ExistsUniqueTildeLambda

/-! ### 3. Global Optimality and Strict Uniqueness for Tsallis Optimal Transport -/

section GlobalOptimality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma measurePreserving_sumEquivProd_prod :
    MeasurePreserving (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι))
      volume volume :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).comp
    (LinearIsometryEquiv.measurePreserving
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : ι ⊕ ι ↦ ℝ)))

private lemma tsallisJointCoupling_eq_withDensity {q lam_tilde : ℝ}
    (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)
    let qtilde := correctedTildeQ (Fintype.card ι) q
    let γ_scale := qNormalJointScaleFactor (Fintype.card ι) q
    tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂ =
      volume.withDensity (fun z ↦ ENNReal.ofReal
        (qNormalPDFReal (1 - qtilde) (e.symm (μ₁, μ₂))
          (γ_scale • jointCovOpt lam_tilde S₁ S₂) (e.symm z))) := by
  intro e qtilde γ_scale
  let me := e.toHomeomorph.toMeasurableEquiv
  have hmap_me : (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))).map me = volume :=
    measurePreserving_sumEquivProd_prod.map_eq
  rw [tsallisJointCoupling_def, qNormalMeasure_def,
    show (e : EuclideanSpace ℝ (ι ⊕ ι) → _) = me from rfl,
    MeasurableEquiv.map_withDensity, hmap_me]
  rfl

omit [DecidableEq ι] in
private lemma tsallisOTDensityObj_congr_ae {qtilde lam : ℝ} (hqtilde : qtilde ≠ 0)
    {ρ₁ ρ₂ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hae : ρ₁ =ᵐ[volume] ρ₂) :
    tsallisOTDensityObj qtilde lam ρ₁ = tsallisOTDensityObj qtilde lam ρ₂ := by
  have h1 : 1 + qtilde ≠ 1 := fun h ↦ hqtilde (by linarith)
  rw [tsallisOTDensityObj_def, tsallisOTDensityObj_def, tsallisDiffEntropy_of_ne_one h1,
    tsallisDiffEntropy_of_ne_one h1]
  have hi1 : (∫ z, ‖z.1 - z.2‖ ^ 2 * ρ₁ z) = ∫ z, ‖z.1 - z.2‖ ^ 2 * ρ₂ z :=
    integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
  have hi2 : (∫ z, (ρ₁ z) ^ (1 + qtilde)) = ∫ z, (ρ₂ z) ^ (1 + qtilde) :=
    integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [hi1, hi2]

omit [DecidableEq ι] in
private lemma integrable_sq_sub_of_isCoupling {P Q : Measure (EuclideanSpace ℝ ι)}
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hγ : TauCeti.IsCoupling γ P Q) :
    Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2) γ := by
  have hP_sq : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hP2
  have hQ_sq : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) Q :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hQ2
  refine (((hγ.integrable_comp_fst hP_sq).const_mul 2).add
    ((hγ.integrable_comp_snd hQ_sq).const_mul 2)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  have hle : ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le z.1 z.2
  have hsq : ‖z.1 - z.2‖ ^ 2 ≤ (‖z.1‖ + ‖z.2‖) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]; exact hle)
  nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]

private lemma coupling_withDensity_and_eval_tsallisJointCoupling {q lam lam_tilde : ℝ}
    (hq1 : 1 < q) (hq2 : q < 1 + 2 / ((Fintype.card ι : ℝ) + 2)) (hlam_tilde : 0 < lam_tilde)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)
    let qtilde := correctedTildeQ (Fintype.card ι) q
    let γ_scale := qNormalJointScaleFactor (Fintype.card ι) q
    let ρ_opt := fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      qNormalPDFReal (1 - qtilde) (e.symm (μ₁, μ₂))
        (γ_scale • jointCovOpt lam_tilde S₁ S₂) (e.symm z)
    Integrable ρ_opt volume ∧
      (∀ z, 0 < ρ_opt z) ∧
      Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2 * ρ_opt z) volume ∧
      Integrable (fun z ↦ (ρ_opt z) ^ (1 + qtilde)) volume ∧
      tsallisOTPlanObj qtilde lam (tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂) =
        (tsallisOTDensityObj qtilde lam ρ_opt : EReal) := by
  intro e qtilde γ_scale ρ_opt
  obtain ⟨hγ, hqt_neg, h1qt_lo, h1qt_hi, h1mqt, h1mqt_hi, h2n_lt, _, _, _⟩ :=
    tsallis_param_identities hq1 hq2
  have hcard : (Fintype.card (ι ⊕ ι) : ℝ) = 2 * (Fintype.card ι : ℝ) := by
    rw [Fintype.card_sum, Nat.cast_add, two_mul]
  have h2n_lt' : (Fintype.card (ι ⊕ ι) : ℝ) * ((1 - qtilde) - 1) < 2 := by
    rwa [Fintype.card_sum]
  set S_joint := γ_scale • jointCovOpt lam_tilde S₁ S₂
  have hS_joint : S_joint.PosDef := (posDef_jointCovOpt hlam_tilde hS₁ hS₂).smul hγ
  let me := e.toHomeomorph.toMeasurableEquiv
  have hmp_symm : MeasurePreserving me.symm volume volume :=
    measurePreserving_sumEquivProd_prod.symm me
  have hf_dens : InformationTheory.IsProbabilityDensity
      (qNormalPDFReal (1 - qtilde) (e.symm (μ₁, μ₂)) S_joint) :=
    isProbabilityDensity_qNormalPDFReal (Or.inr ⟨h1mqt, h2n_lt'⟩) _ hS_joint
  have hρ_int : Integrable ρ_opt volume :=
    (hmp_symm.integrable_comp_emb me.symm.measurableEmbedding).mpr hf_dens.integrable
  have hρ_pos : ∀ z, 0 < ρ_opt z := fun z ↦
    qNormalPDFReal_pos_of_one_lt h1mqt h2n_lt' _ hS_joint (e.symm z)
  have hwd := tsallisJointCoupling_eq_withDensity (q := q) (lam_tilde := lam_tilde) μ₁ μ₂ S₁ S₂
  have hcoup := isCoupling_tsallisJointCoupling hq1 hq2 hlam_tilde μ₁ μ₂ hS₁ hS₂
  have hcost_γ := integrable_sq_sub_of_isCoupling
    (memLp_two_id_qNormalMeasure hq1 hq2 μ₁ hS₁)
    (memLp_two_id_qNormalMeasure hq1 hq2 μ₂ hS₂) hcoup
  rw [hwd] at hcost_γ
  have hcost_vol : Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2 * ρ_opt z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      (TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_int.aemeasurable
        (Filter.Eventually.of_forall fun z ↦ (hρ_pos z).le)
        (g := fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2)).mp hcost_γ
  have hJ2 : MemLp id 2 (qNormalMeasure (1 - qtilde) (e.symm (μ₁, μ₂)) S_joint) :=
    memLp_two_id_qNormalMeasure h1mqt (by rwa [hcard]) _ hS_joint
  rw [qNormalMeasure_def] at hJ2
  have hα_lo : (Fintype.card (ι ⊕ ι) : ℝ) / ((Fintype.card (ι ⊕ ι) : ℝ) + 2) < 1 + qtilde := by
    rwa [hcard]
  obtain ⟨hfrpow, _⟩ :=
    integrable_rpow_of_isProbabilityDensity_memLp_two hα_lo h1qt_hi hf_dens hJ2
  have hrpow_vol : Integrable (fun z ↦ (ρ_opt z) ^ (1 + qtilde)) volume :=
    (hmp_symm.integrable_comp_emb me.symm.measurableEmbedding).mpr hfrpow
  have hac : tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂ ≪ volume := by
    rw [hwd]; exact withDensity_absolutelyContinuous _ _
  have hmeas_ρ : Measurable ρ_opt :=
    (measurable_qNormalPDFReal (1 - qtilde) _ S_joint).comp e.symm.continuous.measurable
  have hrn_ae : (fun z ↦ ((tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂).rnDeriv
      volume z).toReal) =ᵐ[volume] ρ_opt := by
    have hrn := Measure.rnDeriv_withDensity (ν := volume) hmeas_ρ.ennreal_ofReal
    rw [← hwd] at hrn
    exact hrn.mono fun z hz ↦ by dsimp only; rw [hz, ENNReal.toReal_ofReal (hρ_pos z).le]
  have hcost_rn : Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2 *
      ((tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂).rnDeriv volume z).toReal) volume :=
    hcost_vol.congr (hrn_ae.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  have hrpow_rn : Integrable (fun z ↦
      (((tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂).rnDeriv volume z).toReal) ^
        (1 + qtilde)) volume :=
    hrpow_vol.congr (hrn_ae.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  refine ⟨hρ_int, hρ_pos, hcost_vol, hrpow_vol, ?_⟩
  rw [tsallisOTPlanObj_of_integrable qtilde lam hac hcost_rn hrpow_rn,
    tsallisOTDensityObj_congr_ae hqt_neg.ne hrn_ae]

/-- Finiteness `tsallisOTPlanObj qtilde lam (tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂) < ⊤`
for every `0 < lam_tilde` when `1 < q < 1 + 2 / (|ι| + 2)`. -/
theorem tsallisOTPlanObj_tsallisJointCoupling_lt_top {q lam lam_tilde : ℝ}
    (hq1 : 1 < q) (hq2 : q < 1 + 2 / ((Fintype.card ι : ℝ) + 2)) (hlam_tilde : 0 < lam_tilde)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    tsallisOTPlanObj (correctedTildeQ (Fintype.card ι) q) lam
      (tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂) < ⊤ := by
  obtain ⟨_, _, _, _, heval⟩ := coupling_withDensity_and_eval_tsallisJointCoupling
    (lam := lam) hq1 hq2 hlam_tilde μ₁ μ₂ hS₁ hS₂
  rw [heval]; exact EReal.coe_lt_top _

private lemma planObj_le_and_eq_iff_tsallisJointCoupling {q lam lam_tilde : ℝ}
    (hq1 : 1 < q) (hq2 : q < 1 + 2 / ((Fintype.card ι : ℝ) + 2))
    (hlam : 0 < lam) (hlam_tilde : 0 < lam_tilde)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hlam_eq : qNormalJointScaleFactor (Fintype.card ι) q * lam_tilde *
      (qNormalNormConst (1 - correctedTildeQ (Fintype.card ι) q)
        (qNormalJointScaleFactor (Fintype.card ι) q • jointCovOpt lam_tilde S₁ S₂)) ^
        correctedTildeQ (Fintype.card ι) q =
      lam * (1 + correctedTildeQ (Fintype.card ι) q))
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hγ_coup : TauCeti.IsCoupling γ (qNormalMeasure q μ₁ S₁) (qNormalMeasure q μ₂ S₂)) :
    let qtilde := correctedTildeQ (Fintype.card ι) q
    let η_opt := tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂
    tsallisOTPlanObj qtilde lam η_opt ≤ tsallisOTPlanObj qtilde lam γ ∧
      (tsallisOTPlanObj qtilde lam γ = tsallisOTPlanObj qtilde lam η_opt ↔ γ = η_opt) := by
  intro qtilde η_opt
  obtain ⟨hγ_sc, hqt_neg, h1qt_lo, h1qt_hi, h1mqt, _, _, _, _, _⟩ :=
    tsallis_param_identities hq1 hq2
  have h1qt_pos : 0 < 1 + qtilde :=
    lt_of_le_of_lt (div_nonneg (by positivity) (by positivity)) h1qt_lo
  set γ_scale := qNormalJointScaleFactor (Fintype.card ι) q
  set e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)
  set S_joint := γ_scale • jointCovOpt lam_tilde S₁ S₂
  have hS_joint : S_joint.PosDef := (posDef_jointCovOpt hlam_tilde hS₁ hS₂).smul hγ_sc
  let ρ_opt : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun z ↦
    qNormalPDFReal (1 - qtilde) (e.symm (μ₁, μ₂)) S_joint (e.symm z)
  obtain ⟨hρ_opt_int, hρ_opt_pos, hcost_opt, hrpow_opt, heval_opt⟩ :=
    coupling_withDensity_and_eval_tsallisJointCoupling (lam := lam) hq1 hq2 hlam_tilde μ₁ μ₂
      hS₁ hS₂
  have hcoup_opt := isCoupling_tsallisJointCoupling hq1 hq2 hlam_tilde μ₁ μ₂ hS₁ hS₂
  have hwd_opt := tsallisJointCoupling_eq_withDensity (q := q) (lam_tilde := lam_tilde) μ₁ μ₂ S₁ S₂
  let m : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := volume
  let ρ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun z ↦ (γ.rnDeriv m z).toReal
  by_cases hreg : γ ≪ m ∧ Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2 * ρ z) m ∧
      Integrable (fun z ↦ (ρ z) ^ (1 + qtilde)) m
  · obtain ⟨hac, hcost_γ, hrpow_γ⟩ := hreg
    have heval_γ := tsallisOTPlanObj_of_integrable qtilde lam hac hcost_γ hrpow_γ
    set P := qNormalMeasure q μ₁ S₁; set Q := qNormalMeasure q μ₂ S₂
    have hqn_lt2 : (Fintype.card ι : ℝ) * (q - 1) < 2 := by
      have hmul : ((Fintype.card ι : ℝ) + 2) * (q - 1) < 2 :=
        (lt_div_iff₀' (by positivity)).mp (by linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
    have hP_prob : IsProbabilityMeasure P :=
      isProbabilityMeasure_qNormalMeasure (Or.inr ⟨hq1, hqn_lt2⟩) μ₁ hS₁
    have hQ_prob : IsProbabilityMeasure Q :=
      isProbabilityMeasure_qNormalMeasure (Or.inr ⟨hq1, hqn_lt2⟩) μ₂ hS₂
    have hγ_prob : IsProbabilityMeasure γ := hγ_coup.isProbabilityMeasure
    have hrn_lt : ∀ᵐ z ∂m, γ.rnDeriv m z < ⊤ := Measure.rnDeriv_lt_top γ m
    have hwd_γ : γ = m.withDensity (fun z ↦ ENNReal.ofReal (ρ z)) := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq γ m hac]
      exact withDensity_congr_ae (hrn_lt.mono fun z hz ↦ (ENNReal.ofReal_toReal hz.ne).symm)
    have hρ_nonneg : ∀ z, 0 ≤ ρ z := fun _ ↦ ENNReal.toReal_nonneg
    have hρ_meas : Measurable ρ := (Measure.measurable_rnDeriv γ m).ennreal_toReal
    have hρ_int : Integrable ρ m :=
      TauCeti.Probability.integrable_of_eq_withDensity hwd_γ hρ_meas.aemeasurable
        (Filter.Eventually.of_forall hρ_nonneg)
    set C := qNormalNormConst (1 - qtilde) S_joint
    have hC_pos : 0 < C := by
      have hcard_sum : Fintype.card (ι ⊕ ι) = Fintype.card ι + Fintype.card ι := Fintype.card_sum
      exact qNormalNormConst_pos (Or.inr ⟨h1mqt,
        hcard_sum ▸ (tsallis_param_identities hq1 hq2).2.2.2.2.2.2.1⟩) hS_joint
    have hC_coeff : C ^ (-qtilde) / (2 * γ_scale * lam_tilde) =
        1 / (2 * lam * (1 + qtilde)) := by
      have hprod : C ^ qtilde * C ^ (-qtilde) = 1 := by
        rw [← Real.rpow_add hC_pos, add_neg_cancel, Real.rpow_zero]
      have h1 : γ_scale * lam_tilde = lam * (1 + qtilde) * C ^ (-qtilde) := by
        calc γ_scale * lam_tilde = (γ_scale * lam_tilde * C ^ qtilde) * C ^ (-qtilde) := by
              rw [mul_assoc, hprod, mul_one]
          _ = lam * (1 + qtilde) * C ^ (-qtilde) := by rw [hlam_eq]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination 2 * h1.symm
    set d := μ₁ - μ₂
    let ψ₁ : EuclideanSpace ℝ ι → ℝ := fun x ↦
      C ^ (-qtilde) - qtilde * C ^ (-qtilde) * γ_scale⁻¹ *
        (jointInvQuadLeft lam_tilde S₁ S₂ (x - μ₁) + (2 * lam_tilde)⁻¹ * (‖d‖ ^ 2 - 2 * ⟪x, d⟫))
    let ψ₂ : EuclideanSpace ℝ ι → ℝ := fun y ↦
      -qtilde * C ^ (-qtilde) * γ_scale⁻¹ *
        (jointInvQuadRight lam_tilde S₁ S₂ (y - μ₂) + (2 * lam_tilde)⁻¹ * (2 * ⟪y, d⟫))
    have hρ_opt_rpow : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        (ρ_opt z) ^ qtilde =
          ψ₁ z.1 + ψ₂ z.2 - (qtilde / (2 * lam * (1 + qtilde))) * ‖z.1 - z.2‖ ^ 2 := by
      intro ⟨x, y⟩
      have h1mqt_ne : 1 - qtilde ≠ 1 := h1mqt.ne'
      have hsub_symm : e.symm (x, y) - e.symm (μ₁, μ₂) = e.symm (x - μ₁, y - μ₂) := by
        rw [← map_sub]; rfl
      have hinv_joint : S_joint⁻¹ = γ_scale⁻¹ • (jointCovOpt lam_tilde S₁ S₂)⁻¹ := by
        refine Matrix.inv_eq_left_inv ?_
        dsimp only [S_joint]
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hγ_sc.ne',
          (jointCovOpt lam_tilde S₁ S₂).nonsing_inv_mul
            ((Matrix.isUnit_iff_isUnit_det _).mp
              (posDef_jointCovOpt hlam_tilde hS₁ hS₂).isUnit), one_smul]
      have hQ_pos : 0 ≤ ⟪e.symm (x, y) - e.symm (μ₁, μ₂),
          S_joint⁻¹.toEuclideanLin (e.symm (x, y) - e.symm (μ₁, μ₂))⟫ := by
        set w := (e.symm (x, y) - e.symm (μ₁, μ₂)).ofLp
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        change 0 ≤ (S_joint⁻¹ *ᵥ w) ⬝ᵥ w
        rw [dotProduct_comm]
        exact hS_joint.inv.posSemidef.dotProduct_mulVec_nonneg w
      have hbase_pos : 0 < 1 + (1 - (1 - qtilde)) *
          (-⟪e.symm (x, y) - e.symm (μ₁, μ₂),
            S_joint⁻¹.toEuclideanLin (e.symm (x, y) - e.symm (μ₁, μ₂))⟫) := by nlinarith
      dsimp only [ρ_opt]
      rw [qNormalPDFReal_def, qNormalUnnormPDF_def, qExpReal_of_ne_one h1mqt_ne,
        Real.mul_rpow (inv_nonneg.mpr hC_pos.le) (Real.rpow_nonneg (le_max_right _ _) _),
        max_eq_left hbase_pos.le, ← Real.rpow_mul hbase_pos.le,
        show 1 - (1 - qtilde) = qtilde by ring, inv_mul_cancel₀ hqt_neg.ne, Real.rpow_one,
        Real.inv_rpow hC_pos.le, ← Real.rpow_neg hC_pos.le]
      rw [hsub_symm, hinv_joint, map_smul, LinearMap.smul_apply, real_inner_smul_right,
        inner_jointCovOpt_inv_sumEquivProd_symm hlam_tilde hS₁ hS₂ (x - μ₁) (y - μ₂)]
      have hnorm_shift : ‖(x - μ₁) - (y - μ₂)‖ ^ 2 =
          ‖x - y‖ ^ 2 + (‖d‖ ^ 2 - 2 * ⟪x, d⟫) + 2 * ⟪y, d⟫ := by
        have hxy : (x - μ₁) - (y - μ₂) = (x - y) - d := by dsimp only [d]; abel
        rw [hxy, norm_sub_sq_real, inner_sub_left]; ring
      rw [hnorm_shift]
      have hcoeff_eq : -qtilde * C ^ (-qtilde) * γ_scale⁻¹ * (2 * lam_tilde)⁻¹ =
          -(qtilde / (2 * lam * (1 + qtilde))) := by
        calc -qtilde * C ^ (-qtilde) * γ_scale⁻¹ * (2 * lam_tilde)⁻¹
            = -qtilde * (C ^ (-qtilde) / (2 * γ_scale * lam_tilde)) := by field_simp
          _ = -(qtilde / (2 * lam * (1 + qtilde))) := by rw [hC_coeff]; ring
      dsimp only [ψ₁, ψ₂]
      linear_combination (‖x - y‖ ^ 2) * hcoeff_eq
    have hP2 : MemLp id 2 P := memLp_two_id_qNormalMeasure hq1 hq2 μ₁ hS₁
    have hQ2 : MemLp id 2 Q := memLp_two_id_qNormalMeasure hq1 hq2 μ₂ hS₂
    have hψ₁_P : Integrable ψ₁ P := by
      have hq_int := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hP2
        ((jointCovOpt lam_tilde S₁ S₂)⁻¹.toBlocks₁₁ - (2 * lam_tilde)⁻¹ • 1) μ₁
      have hlin_int : Integrable (fun x ↦ ⟪x, d⟫) P := by
        simpa only [Function.comp_def, id_eq, innerSL_apply_apply, real_inner_comm] using
          (innerSL ℝ d).integrable_comp (hP2.integrable one_le_two)
      have haff : Integrable (fun x ↦ (2 * lam_tilde)⁻¹ * (‖d‖ ^ 2 - 2 * ⟪x, d⟫)) P :=
        ((integrable_const (‖d‖ ^ 2)).sub (hlin_int.const_mul 2)).const_mul (2 * lam_tilde)⁻¹
      dsimp only [ψ₁]; simp_rw [jointInvQuadLeft_apply]
      exact (integrable_const (C ^ (-qtilde))).sub
        ((hq_int.add haff).const_mul (qtilde * C ^ (-qtilde) * γ_scale⁻¹))
    have hψ₂_Q : Integrable ψ₂ Q := by
      have hq_int := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hQ2
        ((jointCovOpt lam_tilde S₁ S₂)⁻¹.toBlocks₂₂ - (2 * lam_tilde)⁻¹ • 1) μ₂
      have hlin_int : Integrable (fun y ↦ ⟪y, d⟫) Q := by
        simpa only [Function.comp_def, id_eq, innerSL_apply_apply, real_inner_comm] using
          (innerSL ℝ d).integrable_comp (hQ2.integrable one_le_two)
      have haff : Integrable (fun y ↦ (2 * lam_tilde)⁻¹ * (2 * ⟪y, d⟫)) Q :=
        (hlin_int.const_mul 2).const_mul (2 * lam_tilde)⁻¹
      dsimp only [ψ₂]; simp_rw [jointInvQuadRight_apply]
      exact (hq_int.add haff).const_mul (-qtilde * C ^ (-qtilde) * γ_scale⁻¹)
    let ψ_sum : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun z ↦ ψ₁ z.1 + ψ₂ z.2
    have hψ_meas : AEStronglyMeasurable ψ₁ P :=
      (show Continuous ψ₁ by dsimp only [ψ₁]; fun_prop).aestronglyMeasurable
    have hψ₂_meas : AEStronglyMeasurable ψ₂ Q :=
      (show Continuous ψ₂ by dsimp only [ψ₂]; fun_prop).aestronglyMeasurable
    have hψ_γ_int : Integrable (fun z ↦ ψ_sum z * ρ z) m := by
      have h1 : Integrable ψ_sum γ := hγ_coup.integrable_add_split hψ₁_P hψ₂_Q
      rw [hwd_γ] at h1
      simpa only [smul_eq_mul, mul_comm] using
        (TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_int.aemeasurable
          (Filter.Eventually.of_forall hρ_nonneg) (g := ψ_sum)).mp h1
    have hψ_opt_int : Integrable (fun z ↦ ψ_sum z * ρ_opt z) m := by
      have h1 : Integrable ψ_sum (tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂) :=
        hcoup_opt.integrable_add_split hψ₁_P hψ₂_Q
      rw [hwd_opt] at h1
      simpa only [smul_eq_mul, mul_comm] using
        (TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_opt_int.aemeasurable
          (Filter.Eventually.of_forall fun z ↦ (hρ_opt_pos z).le) (g := ψ_sum)).mp h1
    have hψ_eq : ∫ z, ψ_sum z * ρ z = ∫ z, ψ_sum z * ρ_opt z := by
      have hi_γ := TauCeti.Probability.integral_withDensity_ofReal hρ_int.aemeasurable
        (Filter.Eventually.of_forall hρ_nonneg) ψ_sum
      have hi_opt := TauCeti.Probability.integral_withDensity_ofReal hρ_opt_int.aemeasurable
        (Filter.Eventually.of_forall fun z ↦ (hρ_opt_pos z).le) ψ_sum
      simp only [smul_eq_mul, mul_comm _ (ψ_sum _)] at hi_γ hi_opt
      rw [← hi_γ, ← hi_opt, ← hwd_γ, ← hwd_opt]
      dsimp only [ψ_sum]
      rw [integral_add (hγ_coup.integrable_comp_fst hψ₁_P) (hγ_coup.integrable_comp_snd hψ₂_Q),
        integral_add (hcoup_opt.integrable_comp_fst hψ₁_P) (hcoup_opt.integrable_comp_snd hψ₂_Q),
        hγ_coup.integral_comp_fst hψ_meas, hcoup_opt.integral_comp_fst hψ_meas,
        hγ_coup.integral_comp_snd hψ₂_meas, hcoup_opt.integral_comp_snd hψ₂_meas]
    set p := 1 + qtilde
    have hp1_eq : p - 1 = qtilde := by dsimp only [p]; ring
    have hqt_ne : qtilde ≠ 0 := hqt_neg.ne
    let Δ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun z ↦
      2 * lam * (((ρ z) ^ p - (ρ_opt z) ^ p) / (p - 1) -
        (p / (p - 1)) * (ρ_opt z) ^ (p - 1) * (ρ z - ρ_opt z))
    have hΔ_nonneg : ∀ z, 0 ≤ Δ z := fun z ↦ by
      dsimp only [Δ]
      refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      exact InformationTheory.rpow_sub_rpow_ge_tangent h1qt_pos h1qt_hi.ne (hρ_nonneg z)
        (fun h ↦ absurd h h1qt_hi.not_gt) (fun _ ↦ hρ_opt_pos z)
    have hpt_Δ : ∀ z, Δ z =
        (‖z.1 - z.2‖ ^ 2 * ρ z - ‖z.1 - z.2‖ ^ 2 * ρ_opt z) +
          2 * lam * (((ρ z) ^ p - (ρ_opt z) ^ p) / qtilde) -
          (2 * lam * ((1 + qtilde) / qtilde)) * (ψ_sum z * ρ z - ψ_sum z * ρ_opt z) := by
      intro z
      have h1qt_ne : 1 + qtilde ≠ 0 := h1qt_pos.ne'
      dsimp only [Δ]
      rw [hp1_eq, hρ_opt_rpow z]
      dsimp only [p, ψ_sum]
      field_simp [hlam.ne', h1qt_ne, hqt_ne]; ring
    have hcost_diff_int : Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2 * ρ z -
        ‖z.1 - z.2‖ ^ 2 * ρ_opt z) m := hcost_γ.sub hcost_opt
    have hrpow_diff_int : Integrable (fun z ↦
        2 * lam * (((ρ z) ^ p - (ρ_opt z) ^ p) / qtilde)) m :=
      ((hrpow_γ.sub hrpow_opt).div_const qtilde).const_mul (2 * lam)
    have h12_int : Integrable (fun z ↦
        (‖z.1 - z.2‖ ^ 2 * ρ z - ‖z.1 - z.2‖ ^ 2 * ρ_opt z) +
          2 * lam * (((ρ z) ^ p - (ρ_opt z) ^ p) / qtilde)) m :=
      hcost_diff_int.add hrpow_diff_int
    have hψ_diff_int : Integrable (fun z ↦
        (2 * lam * ((1 + qtilde) / qtilde)) * (ψ_sum z * ρ z - ψ_sum z * ρ_opt z)) m :=
      (hψ_γ_int.sub hψ_opt_int).const_mul _
    have hΔ_int : Integrable Δ m := by
      rw [show Δ = _ from funext hpt_Δ]
      exact h12_int.sub hψ_diff_int
    have hΔ_integral : ∫ z, Δ z =
        tsallisOTDensityObj qtilde lam ρ - tsallisOTDensityObj qtilde lam ρ_opt := by
      have h1ne : 1 + qtilde ≠ 1 := h1qt_hi.ne
      simp_rw [hpt_Δ]
      rw [integral_sub h12_int hψ_diff_int,
        integral_add hcost_diff_int hrpow_diff_int, integral_sub hcost_γ hcost_opt,
        integral_const_mul, integral_div, integral_sub hrpow_γ hrpow_opt,
        integral_const_mul, integral_sub hψ_γ_int hψ_opt_int, hψ_eq, sub_self, mul_zero, sub_zero,
        tsallisOTDensityObj_def, tsallisOTDensityObj_def,
        tsallisDiffEntropy_of_ne_one h1ne, tsallisDiffEntropy_of_ne_one h1ne]
      dsimp only [p]
      have h1q_sub : 1 + qtilde - 1 = qtilde := by ring
      rw [h1q_sub]; field_simp [hqt_ne]; ring
    have hge0 : 0 ≤ ∫ z, Δ z := integral_nonneg hΔ_nonneg
    have hobj_le : tsallisOTDensityObj qtilde lam ρ_opt ≤ tsallisOTDensityObj qtilde lam ρ := by
      linarith [hΔ_integral]
    dsimp only [η_opt]
    rw [heval_opt, heval_γ]
    refine ⟨EReal.coe_le_coe_iff.mpr hobj_le, ⟨fun heq_ereal ↦ ?_, fun hγ_eq ↦ ?_⟩⟩
    · have heq_real : tsallisOTDensityObj qtilde lam ρ = tsallisOTDensityObj qtilde lam ρ_opt :=
        EReal.coe_eq_coe_iff.mp heq_ereal
      have hint0 : ∫ z, Δ z = 0 := by rw [hΔ_integral, heq_real, sub_self]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall hΔ_nonneg) hΔ_int).mp hint0
      have hρ_ae : ρ =ᵐ[m] ρ_opt := by
        filter_upwards [hae0] with z hz
        dsimp only [Δ] at hz
        rw [Pi.zero_apply, mul_eq_zero] at hz
        have hsub0 : ((ρ z) ^ p - (ρ_opt z) ^ p) / (p - 1) =
            (p / (p - 1)) * (ρ_opt z) ^ (p - 1) * (ρ z - ρ_opt z) := by
          rcases hz with h2l | h0
          · exact absurd h2l (by positivity)
          · linarith
        exact (rpow_sub_rpow_eq_tangent_iff_of_lt_one h1qt_pos h1qt_hi
          (hρ_nonneg z) (hρ_opt_pos z)).mp hsub0
      rw [hwd_γ, hwd_opt]
      exact withDensity_congr_ae (hρ_ae.mono fun z hz ↦ by dsimp only; rw [hz])
    · rw [← heval_γ, ← heval_opt, hγ_eq]
  · have htop_γ := tsallisOTPlanObj_of_not_integrable qtilde lam hreg
    dsimp only [η_opt]
    refine ⟨by rw [htop_γ]; exact le_top, ⟨fun heq ↦ ?_, fun hγ_eq ↦ by rw [hγ_eq]⟩⟩
    rw [htop_γ, heval_opt] at heq
    exact absurd heq.symm (EReal.coe_ne_top _)

/-- Global Tsallis OT optimality: for `lam_tilde > 0` satisfying the Tsallis normalization equation,
`tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂` minimizes `tsallisOTPlanObj qtilde lam` over all
couplings `γ ∈ Π(P, Q)`. -/
theorem tsallisOTPlanObj_tsallisJointCoupling_le {q lam lam_tilde : ℝ}
    (hq1 : 1 < q) (hq2 : q < 1 + 2 / ((Fintype.card ι : ℝ) + 2))
    (hlam : 0 < lam) (hlam_tilde : 0 < lam_tilde)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hlam_eq : qNormalJointScaleFactor (Fintype.card ι) q * lam_tilde *
      (qNormalNormConst (1 - correctedTildeQ (Fintype.card ι) q)
        (qNormalJointScaleFactor (Fintype.card ι) q • jointCovOpt lam_tilde S₁ S₂)) ^
        correctedTildeQ (Fintype.card ι) q =
      lam * (1 + correctedTildeQ (Fintype.card ι) q))
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hγ : TauCeti.IsCoupling γ (qNormalMeasure q μ₁ S₁) (qNormalMeasure q μ₂ S₂)) :
    let qtilde := correctedTildeQ (Fintype.card ι) q
    tsallisOTPlanObj qtilde lam (tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂) ≤
      tsallisOTPlanObj qtilde lam γ :=
  (planObj_le_and_eq_iff_tsallisJointCoupling hq1 hq2 hlam hlam_tilde μ₁ μ₂ hS₁ hS₂ hlam_eq hγ).1

/-- Strict uniqueness of the optimal Tsallis coupling: among all `γ ∈ Π(P, Q)`, equality of
`tsallisOTPlanObj` with `tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂` holds iff `γ` equals
`tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂`. -/
theorem tsallisOTPlanObj_eq_tsallisJointCoupling_iff {q lam lam_tilde : ℝ}
    (hq1 : 1 < q) (hq2 : q < 1 + 2 / ((Fintype.card ι : ℝ) + 2))
    (hlam : 0 < lam) (hlam_tilde : 0 < lam_tilde)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hlam_eq : qNormalJointScaleFactor (Fintype.card ι) q * lam_tilde *
      (qNormalNormConst (1 - correctedTildeQ (Fintype.card ι) q)
        (qNormalJointScaleFactor (Fintype.card ι) q • jointCovOpt lam_tilde S₁ S₂)) ^
        correctedTildeQ (Fintype.card ι) q =
      lam * (1 + correctedTildeQ (Fintype.card ι) q))
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hγ : TauCeti.IsCoupling γ (qNormalMeasure q μ₁ S₁) (qNormalMeasure q μ₂ S₂)) :
    let qtilde := correctedTildeQ (Fintype.card ι) q
    (tsallisOTPlanObj qtilde lam γ =
      tsallisOTPlanObj qtilde lam (tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂)) ↔
      γ = tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂ :=
  (planObj_le_and_eq_iff_tsallisJointCoupling hq1 hq2 hlam hlam_tilde μ₁ μ₂ hS₁ hS₂ hlam_eq hγ).2

/-- Exact evaluation of `tsallisOTCost` between `qNormalMeasure q μ₁ S₁` and
`qNormalMeasure q μ₂ S₂` at `tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂`. -/
theorem tsallisOTCost_qNormalMeasure_eq {q lam lam_tilde : ℝ}
    (hq1 : 1 < q) (hq2 : q < 1 + 2 / ((Fintype.card ι : ℝ) + 2))
    (hlam : 0 < lam) (hlam_tilde : 0 < lam_tilde)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hlam_eq : qNormalJointScaleFactor (Fintype.card ι) q * lam_tilde *
      (qNormalNormConst (1 - correctedTildeQ (Fintype.card ι) q)
        (qNormalJointScaleFactor (Fintype.card ι) q • jointCovOpt lam_tilde S₁ S₂)) ^
        correctedTildeQ (Fintype.card ι) q =
      lam * (1 + correctedTildeQ (Fintype.card ι) q)) :
    let qtilde := correctedTildeQ (Fintype.card ι) q
    tsallisOTCost qtilde lam (qNormalMeasure q μ₁ S₁) (qNormalMeasure q μ₂ S₂) =
      tsallisOTPlanObj qtilde lam (tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂) := by
  intro qtilde
  rw [tsallisOTCost_def]
  refine le_antisymm (iInf₂_le (tsallisJointCoupling q lam_tilde μ₁ μ₂ S₁ S₂)
    (isCoupling_tsallisJointCoupling hq1 hq2 hlam_tilde μ₁ μ₂ hS₁ hS₂)) (le_iInf₂ fun γ hγ ↦ ?_)
  exact tsallisOTPlanObj_tsallisJointCoupling_le hq1 hq2 hlam hlam_tilde μ₁ μ₂ hS₁ hS₂ hlam_eq hγ

end GlobalOptimality

/-! ### 4. Genuine-Carrier Counterexample to the Unrepaired Parameter Formula -/

section Counterexample

/-- Genuine-carrier counterexample on `ι = Fin 1` at `q = 3 / 2 ∈ (1, 1 + 2 / (1 + 2))`, `μ = 0`,
and `S₁ = S₂ = 1`: `paperTildeQ 1 (3 / 2) = -2 / 3`, and no positive-definite `2 × 2` matrix `M`
makes the first marginal of `qNormalMeasure (1 - paperTildeQ 1 (3 / 2)) 0 M` equal to
`qNormalMeasure (3 / 2) 0 1`. -/
theorem paperTildeQ_marginal_mismatch_counterexample :
    paperTildeQ 1 (3 / 2 : ℝ) = -2 / 3 ∧
      ∀ M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ, M.PosDef →
        (qNormalMeasure (1 - paperTildeQ 1 (3 / 2 : ℝ))
          (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) M).map
          (fun z ↦ (EuclideanSpace.sumEquivProd z).1) ≠
        qNormalMeasure (3 / 2 : ℝ) (0 : EuclideanSpace ℝ (Fin 1))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hpq : paperTildeQ 1 (3 / 2 : ℝ) = -2 / 3 := by rw [paperTildeQ_def]; norm_num
  refine ⟨hpq, fun M hM heq ↦ ?_⟩
  rw [hpq, show (1 : ℝ) - (-2 / 3 : ℝ) = 5 / 3 by norm_num] at heq
  have hmap := qNormalMeasure_map_fst (ι₁ := Fin 1) (ι₂ := Fin 1) (q := 5 / 3)
    (by norm_num) (by norm_num) 0 hM
  simp only [Fintype.card_fin, Nat.reduceAdd] at hmap
  have h0 : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).1 = 0 := by simp
  rw [h0] at hmap
  rw [hmap, show qNormalMarginalParam 2 1 (5 / 3 : ℝ) = 2 by
      rw [qNormalMarginalParam_def]; norm_num,
    show qNormalMarginalScaleFactor 2 1 (5 / 3 : ℝ) = 3 / 2 by
      rw [qNormalMarginalScaleFactor_def]; norm_num] at heq
  set A : Matrix (Fin 1) (Fin 1) ℝ := (3 / 2 : ℝ) • M.toBlocks₁₁
  have hA : A.PosDef := (hM.submatrix Sum.inl_injective : M.toBlocks₁₁.PosDef).smul (by norm_num)
  rw [qNormalMeasure_def, qNormalMeasure_def] at heq
  have hpt := MeasureTheory.continuous_eq_of_withDensity_ofReal_eq (ν := volume)
    (continuous_qNormalPDFReal 2 0 hA) (continuous_qNormalPDFReal (3 / 2) 0 Matrix.PosDef.one)
    (qNormalPDFReal_nonneg 2 0 A) (qNormalPDFReal_nonneg (3 / 2) 0 1) heq
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_sq : ⟪e₀, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin e₀⟫ = 1 := by
    simp [e₀, Matrix.toEuclideanLin]
  set a : ℝ := ⟪e₀, A⁻¹.toEuclideanLin e₀⟫
  have ha_nn : 0 ≤ a := by
    dsimp only [a]; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change 0 ≤ (A⁻¹ *ᵥ e₀.ofLp) ⬝ᵥ e₀.ofLp; rw [dotProduct_comm]
    simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg e₀.ofLp
  set c₁ := qNormalNormConst 2 A
  set c₂ := qNormalNormConst (3 / 2 : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hc₂ : 0 < c₂ := qNormalNormConst_pos (Or.inr ⟨by norm_num, by norm_num⟩) Matrix.PosDef.one
  have heval : ∀ t : ℝ, c₁⁻¹ * (1 + t ^ 2 * a) ^ (-1 : ℝ) =
      c₂⁻¹ * (1 + t ^ 2 / 2) ^ (-2 : ℝ) := fun t ↦ by
    have h := congr_fun hpt (t • e₀)
    have hqA : ⟪t • e₀ - 0, A⁻¹.toEuclideanLin (t • e₀ - 0)⟫ = t ^ 2 * a := by
      rw [sub_zero, map_smul, real_inner_smul_left, real_inner_smul_right]; dsimp only [a]; ring
    have hq1 : ⟪t • e₀ - 0, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (t • e₀ - 0)⟫ =
        t ^ 2 := by
      rw [sub_zero, map_smul, real_inner_smul_left, real_inner_smul_right, he₀_sq]; ring
    rw [qNormalPDFReal_def, qNormalPDFReal_def, qNormalUnnormPDF_def, qNormalUnnormPDF_def,
      qExpReal_of_ne_one (by norm_num), qExpReal_of_ne_one (by norm_num), hqA, hq1] at h
    have hb1 : 0 ≤ 1 + (1 - (2 : ℝ)) * (-(t ^ 2 * a)) := by nlinarith [sq_nonneg t]
    have hb2 : 0 ≤ 1 + (1 - (3 / 2 : ℝ)) * (-(t ^ 2)) := by nlinarith [sq_nonneg t]
    rw [max_eq_left hb1, max_eq_left hb2] at h
    convert h using 2 <;> ring_nf
  have hc_eq : c₁⁻¹ = c₂⁻¹ := by
    have h0' := heval 0; norm_num at h0'; exact congr_arg Inv.inv h0'
  have h1 := heval 1; have h2 := heval 2
  rw [hc_eq, mul_right_inj' (inv_ne_zero hc₂.ne')] at h1 h2
  have ha1 : 1 + a = 9 / 4 := by
    rw [show (1 : ℝ) + 1 ^ 2 * a = 1 + a by ring, Real.rpow_neg_one,
      show ((1 : ℝ) + 1 ^ 2 / 2) ^ (-2 : ℝ) = (9 / 4 : ℝ)⁻¹ by
        rw [show (1 : ℝ) + 1 ^ 2 / 2 = 3 / 2 by norm_num,
          show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        norm_num, _root_.inv_inj] at h1
    exact h1
  have ha2 : 1 + 4 * a = 9 := by
    rw [show (1 : ℝ) + 2 ^ 2 * a = 1 + 4 * a by ring, Real.rpow_neg_one,
      show ((1 : ℝ) + 2 ^ 2 / 2) ^ (-2 : ℝ) = (9 : ℝ)⁻¹ by
        rw [show (1 : ℝ) + 2 ^ 2 / 2 = 3 by norm_num,
          show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        norm_num, _root_.inv_inj] at h2
    exact h2
  linarith

end Counterexample

end Papers.arxiv_2012_10623
