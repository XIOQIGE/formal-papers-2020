module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00807.SparseRegressionDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2012_00807.DualityAndLowerBound
import Papers.arxiv_2012_00807.GaussianConcentration
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Sparse Linear Model: Uniform Dual-Norm Lower Bound for Noise Interpolation (Lemma 5.3)

Formalizes Lemma 5.3 of Chinot, Löffler, and van de Geer (`arXiv:2012.00807`) under standard Lean
axioms: uniform lower bound on $\inf_{v \in S^{n-1}} \|\sum_{i=1}^n v_i X_i\|_\infty$ for i.i.d.
$\mathcal{N}(0, \Sigma)$ covariates (`sparse_dual_inf_lower_bound` and
`sparse_dual_sInf_lower_bound`), together with the resulting noise-interpolator existence and
$\ell_1$-norm bound (`noiseInterpolator_l1_bound_of_dualInf`).

## Main declarations

- `Papers.arxiv_2012_00807.sparse_dual_inf_lower_bound`
- `Papers.arxiv_2012_00807.sparse_dual_sInf_lower_bound`
- `Papers.arxiv_2012_00807.noiseInterpolator_l1_bound_of_dualInf`

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`):
- Section 5.4 (`lines 915–934`): Step 4, Lemma 5.3.
- Appendix A (`lines 1106–1147`): Proof of Lemma 5.3.

## Formalization Notes

None in this module (the net step in Appendix A uses $\varepsilon = (1 - 1/\sqrt{2}) / (2\sqrt{n})$
so the stated Lemma 5.3 bound holds cleanly for all $n \ge 1$ and $\alpha \in (0, 1)$).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise
open scoped RealInnerProductSpace

namespace Papers.arxiv_2012_00807

/-! ### Lemma 5.3 — Uniform Lower Bound on `inf_{v ∈ S^{n-1}} ‖∑ v_i X_i‖_∞` -/
section Lemma53

private lemma stdGaussian_eq_map_toLp (m : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin m)) =
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
  rw [ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin m) ℝ)]
  congr 1; funext x; ext j
  simp [Finset.sum_apply, Pi.single_apply, EuclideanSpace.basisFun_apply]

private lemma pi_gaussian_curry_rows (p n : ℕ) :
    (Measure.pi fun _ : Fin p × Fin n ↦ gaussianReal 0 1).map
        (fun x : Fin p × Fin n → ℝ ↦ fun j : Fin p ↦ fun i : Fin n ↦ x (j, i)) =
      Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
  let e : (Fin p → Fin n → ℝ) ≃ᵐ (Fin p × Fin n → ℝ) :=
    { toFun := fun f q ↦ f q.1 q.2
      invFun := fun x j i ↦ x (j, i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by funext ⟨j, i⟩; rfl
      measurable_toFun := measurable_pi_iff.mpr fun ⟨j, i⟩ ↦
        (measurable_pi_apply i).comp (measurable_pi_apply j)
      measurable_invFun := measurable_pi_iff.mpr fun j ↦
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j, i) }
  have hfwd : (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map e =
      Measure.pi fun _ : Fin p × Fin n ↦ gaussianReal 0 1 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j : Fin p ↦ Set.univ.pi (fun i : Fin n ↦ s (j, i))) := by
      ext f; simp [e, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun q : Fin p × Fin n ↦ gaussianReal 0 1 (s q))).symm
  have hinv : (fun x : Fin p × Fin n → ℝ ↦ fun j : Fin p ↦ fun i : Fin n ↦ x (j, i)) =
      ⇑e.symm := rfl
  rw [hinv, ← hfwd, Measure.map_map e.symm.measurable e.measurable]
  have hid : (⇑e.symm ∘ ⇑e) = id := funext e.left_inv
  rw [hid, Measure.map_id]

private lemma pi_gaussian_curry_cols (p n : ℕ) :
    (Measure.pi fun _ : Fin p × Fin n ↦ gaussianReal 0 1).map
        (fun x : Fin p × Fin n → ℝ ↦ fun i : Fin n ↦ fun j : Fin p ↦ x (j, i)) =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1 := by
  let e : (Fin n → Fin p → ℝ) ≃ᵐ (Fin p × Fin n → ℝ) :=
    { toFun := fun f q ↦ f q.2 q.1
      invFun := fun x i j ↦ x (j, i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by funext ⟨j, i⟩; rfl
      measurable_toFun := measurable_pi_iff.mpr fun ⟨j, i⟩ ↦
        (measurable_pi_apply j).comp (measurable_pi_apply i)
      measurable_invFun := measurable_pi_iff.mpr fun i ↦
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j, i) }
  have hfwd : (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map e =
      Measure.pi fun _ : Fin p × Fin n ↦ gaussianReal 0 1 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin n ↦ Set.univ.pi (fun j : Fin p ↦ s (j, i))) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Prod.forall, e]
      exact forall_comm
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Finset.prod_comm]
    exact (Fintype.prod_prod_type (fun q : Fin p × Fin n ↦ gaussianReal 0 1 (s q))).symm
  have hinv : (fun x : Fin p × Fin n → ℝ ↦ fun i : Fin n ↦ fun j : Fin p ↦ x (j, i)) =
      ⇑e.symm := rfl
  rw [hinv, ← hfwd, Measure.map_map e.symm.measurable e.measurable]
  have hid : (⇑e.symm ∘ ⇑e) = id := funext e.left_inv
  rw [hid, Measure.map_id]

private lemma map_rows_stdGaussianMatrix (p n : ℕ) :
    (TauCeti.Probability.stdGaussianMatrix p n).map
        (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ fun j : Fin p ↦ WithLp.toLp 2 (Z j)) =
      Measure.pi fun _ : Fin p ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix p n
  let g1 : (Fin p → Fin n → ℝ) → (Fin p → EuclideanSpace ℝ (Fin n)) :=
    fun r j ↦ WithLp.toLp 2 (r j)
  let g2 : (Fin p × Fin n → ℝ) → (Fin p → Fin n → ℝ) := fun x j i ↦ x (j, i)
  let g3 : Matrix (Fin p) (Fin n) ℝ → (Fin p × Fin n → ℝ) := fun Z q ↦ Z q.1 q.2
  have h1 : (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ fun j : Fin p ↦ WithLp.toLp 2 (Z j)) =
      (g1 ∘ g2) ∘ g3 := rfl
  have hm1 : Measurable g1 :=
    measurable_pi_iff.mpr fun j ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply j)
  have hm2 : Measurable g2 :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j, i)
  rw [h1, ← Measure.map_map (hm1.comp hm2) hmp.measurable, hmp.map_eq,
    ← Measure.map_map hm1 hm2, pi_gaussian_curry_rows p n,
    Measure.pi_map_pi fun _ ↦ (WithLp.measurable_toLp 2 _).aemeasurable]
  simp_rw [← stdGaussian_eq_map_toLp n]

private lemma map_cols_sqrt_stdGaussianMatrix {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    (TauCeti.Probability.stdGaussianMatrix p n).map
        (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ fun i : Fin n ↦
          (CFC.sqrt S).toEuclideanLin (WithLp.toLp 2 fun j : Fin p ↦ Z j i)) =
      Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S := by
  have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix p n
  let f1 : (Fin n → Fin p → ℝ) → (Fin n → EuclideanSpace ℝ (Fin p)) :=
    fun r i ↦ (CFC.sqrt S).toEuclideanLin (WithLp.toLp 2 (r i))
  let f2 : (Fin p × Fin n → ℝ) → (Fin n → Fin p → ℝ) := fun x i j ↦ x (j, i)
  let f3 : Matrix (Fin p) (Fin n) ℝ → (Fin p × Fin n → ℝ) := fun Z q ↦ Z q.1 q.2
  have hm_col : Measurable (fun v : Fin p → ℝ ↦ (CFC.sqrt S).toEuclideanLin (WithLp.toLp 2 v)) :=
    (CFC.sqrt S).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (WithLp.measurable_toLp 2 _)
  have hm1 : Measurable f1 :=
    measurable_pi_iff.mpr fun i ↦ hm_col.comp (measurable_pi_apply i)
  have hm2 : Measurable f2 :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j, i)
  have hcomp : (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ fun i : Fin n ↦
      (CFC.sqrt S).toEuclideanLin (WithLp.toLp 2 fun j : Fin p ↦ Z j i)) =
      (f1 ∘ f2) ∘ f3 := rfl
  rw [hcomp, ← Measure.map_map (hm1.comp hm2) hmp.measurable, hmp.map_eq,
    ← Measure.map_map hm1 hm2, pi_gaussian_curry_cols p n,
    Measure.pi_map_pi fun _ ↦ hm_col.aemeasurable]
  congr 1; funext _
  have hstep : (fun v : Fin p → ℝ ↦ (CFC.sqrt S).toEuclideanLin (WithLp.toLp 2 v)) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) ∘ (WithLp.toLp 2) := rfl
  rw [hstep, ← Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _),
    ← stdGaussian_eq_map_toLp p,
    ← TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S]

private lemma measureReal_mulVec_linfNorm_le_stdGaussianMatrix {p n : ℕ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix p n).real
        {Z : Matrix (Fin p) (Fin n) ℝ |
          linfNorm (WithLp.toLp 2 fun j : Fin p ↦ ∑ i : Fin n, w i * Z j i) ≤ t} =
      ((gaussianReal 0 1).real {x : ℝ | |x| ≤ t}) ^ p := by
  let μZ := TauCeti.Probability.stdGaussianMatrix p n
  let proj : Matrix (Fin p) (Fin n) ℝ → (Fin p → ℝ) :=
    fun Z j ↦ ∑ i : Fin n, w i * Z j i
  have hproj_meas : Measurable proj := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply j))
  have hlaw_w : (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun r : EuclideanSpace ℝ (Fin n) ↦ ⟪r, w⟫_ℝ) = gaussianReal 0 1 := by
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ w
    have hL : (L : EuclideanSpace ℝ (Fin n) → ℝ) = fun r ↦ ⟪r, w⟫_ℝ := by
      ext r; simp [L, innerSL_apply_apply, real_inner_comm]
    rw [← hL, IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, hw]
    simp
  have hlaw_proj : μZ.map proj = Measure.pi fun _ : Fin p ↦ gaussianReal 0 1 := by
    have hcomp : proj =
        (fun R : Fin p → EuclideanSpace ℝ (Fin n) ↦ fun j ↦ ⟪R j, w⟫_ℝ) ∘
          (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ fun j : Fin p ↦ WithLp.toLp 2 (Z j)) := by
      funext Z j; simp only [Function.comp_apply, proj, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
    have hm_in : Measurable (fun r : EuclideanSpace ℝ (Fin n) ↦ ⟪r, w⟫_ℝ) := by fun_prop
    have hm1 : Measurable (fun R : Fin p → EuclideanSpace ℝ (Fin n) ↦ fun j ↦ ⟪R j, w⟫_ℝ) :=
      measurable_pi_iff.mpr fun j ↦ hm_in.comp (measurable_pi_apply j)
    have hm2 : Measurable
        (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ fun j : Fin p ↦ WithLp.toLp 2 (Z j)) :=
      measurable_pi_iff.mpr fun j ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply j)
    rw [hcomp, ← Measure.map_map hm1 hm2, map_rows_stdGaussianMatrix p n,
      Measure.pi_map_pi fun _ ↦ hm_in.aemeasurable]
    simp_rw [hlaw_w]
  have hset_eq :
      {Z : Matrix (Fin p) (Fin n) ℝ |
        linfNorm (WithLp.toLp 2 fun j : Fin p ↦ ∑ i : Fin n, w i * Z j i) ≤ t} =
      proj ⁻¹' Set.univ.pi (fun _ : Fin p ↦ {x : ℝ | |x| ≤ t}) := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, linfNorm_le_iff ht, proj]
  have hmeas_rect : MeasurableSet (Set.univ.pi fun _ : Fin p ↦ {x : ℝ | |x| ≤ t}) :=
    MeasurableSet.univ_pi fun _ ↦ (isClosed_le continuous_abs continuous_const).measurableSet
  rw [hset_eq, ← map_measureReal_apply hproj_meas hmeas_rect, hlaw_proj, measureReal_def,
    Measure.pi_pi, ENNReal.toReal_prod]
  simp [measureReal_def]

private lemma gaussian_tail_exp_bound {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {α : ℝ}
    (hα0 : 0 < α) (hp_exp : Real.exp (1 / α) ≤ (p : ℝ) / (n : ℝ)) :
    let t : ℝ := Real.sqrt (α * Real.log ((p : ℝ) / (n : ℝ)))
    ((gaussianReal 0 1).real {x : ℝ | |x| ≤ t}) ^ p ≤
      Real.exp (-(n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi)) := by
  intro t
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpn_pos : 0 < (p : ℝ) / (n : ℝ) := div_pos hp_pos hn_pos
  have hαlog_ge1 : 1 ≤ α * Real.log ((p : ℝ) / (n : ℝ)) := by
    have hlog_ge : 1 / α ≤ Real.log ((p : ℝ) / (n : ℝ)) := by
      rw [← Real.log_exp (1 / α)]
      exact Real.log_le_log (Real.exp_pos _) hp_exp
    have := mul_le_mul_of_nonneg_left hlog_ge hα0.le
    rwa [mul_one_div_cancel hα0.ne'] at this
  have ht_ge1 : 1 ≤ t := Real.one_le_sqrt.mpr hαlog_ge1
  have ht_nonneg : 0 ≤ t := zero_le_one.trans ht_ge1
  set u : ℝ := Real.sqrt (2 / Real.pi) * Real.exp (-t ^ 2 / 2) / (t + 1)
  have htail := measureReal_abs_le_gaussianReal_le ht_nonneg
  have hexp1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpow : ((gaussianReal 0 1).real {x : ℝ | |x| ≤ t}) ^ p ≤ Real.exp (-(p : ℝ) * u) := by
    calc ((gaussianReal 0 1).real {x : ℝ | |x| ≤ t}) ^ p
        ≤ (Real.exp (-u)) ^ p :=
          pow_le_pow_left₀ measureReal_nonneg (htail.trans hexp1) p
      _ = Real.exp ((p : ℝ) * (-u)) := (Real.exp_nat_mul (-u) p).symm
      _ = Real.exp (-(p : ℝ) * u) := by congr 1; ring
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  set y : ℝ := ((p : ℝ) / (n : ℝ)) ^ (α / 2)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hpn_pos _
  have hy_sq : y ^ 2 = ((p : ℝ) / (n : ℝ)) ^ α := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hpn_pos.le]; congr 1; ring
  have ht_sq : t ^ 2 = α * Real.log ((p : ℝ) / (n : ℝ)) := Real.sq_sqrt (by linarith)
  have ht_le_y : t ≤ y := by
    have hlog_y2 : Real.log (y ^ 2) = t ^ 2 := by
      rw [hy_sq, Real.log_rpow hpn_pos, ht_sq]
    have h1 : t ^ 2 ≤ y ^ 2 := by
      rw [← hlog_y2]
      exact (Real.log_le_sub_one_of_pos (sq_pos_of_pos hy_pos)).trans (by linarith)
    exact le_of_sq_le_sq h1 hy_pos.le
  have ht1_le : t + 1 ≤ 2 * y := by linarith
  have hexp_t : Real.exp (-t ^ 2 / 2) = y⁻¹ := by
    rw [ht_sq, show -(α * Real.log ((p : ℝ) / (n : ℝ))) / 2 =
      -(Real.log ((p : ℝ) / (n : ℝ)) * (α / 2)) by ring,
      Real.exp_neg, ← Real.rpow_def_of_pos hpn_pos]
  have hsqrt_eq : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) := by
    have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.sqrt_div zero_le_two]
    have hmul : Real.sqrt 2 * Real.sqrt (2 * Real.pi) = 2 * Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul zero_le_two, show 2 * (2 * Real.pi) = 2 ^ 2 * Real.pi by ring,
        Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
    field_simp [hsp.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; linarith [hmul]
  have hpu_ge : (n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi) ≤ (p : ℝ) * u := by
    have hrpow_id : (p : ℝ) * y⁻¹ / y = (n : ℝ) ^ α * (p : ℝ) ^ (1 - α) := by
      have hp_sub : (p : ℝ) / (p : ℝ) ^ α = (p : ℝ) ^ (1 - α) := by
        rw [Real.rpow_sub hp_pos 1 α, Real.rpow_one]
      rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← sq, hy_sq, Real.div_rpow hp_pos.le hn_pos.le,
        inv_div, mul_div_assoc', mul_comm (p : ℝ), mul_div_assoc, hp_sub]
    have hu_ge : (p : ℝ) * y⁻¹ / (Real.sqrt (2 * Real.pi) * y) ≤ (p : ℝ) * u := by
      dsimp [u]
      rw [hexp_t, hsqrt_eq]
      have h1 : (p : ℝ) * (2 / Real.sqrt (2 * Real.pi) * y⁻¹ / (2 * y)) ≤
          (p : ℝ) * (2 / Real.sqrt (2 * Real.pi) * y⁻¹ / (t + 1)) := by
        gcongr
      refine le_trans ?_ h1
      have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      exact le_of_eq (by field_simp [hsp, hy_pos.ne'])
    have heq : (p : ℝ) * y⁻¹ / (Real.sqrt (2 * Real.pi) * y) =
        (n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi) := by
      rw [← hrpow_id]
      have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsp, hy_pos.ne']
    linarith
  have hneg : -(n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi) =
      -((n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi)) := by ring
  linarith

private lemma lemma53_exponent_bound {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hp_log : (n : ℝ) * (Real.log (72 * (n : ℝ) / α) * Real.sqrt (2 * Real.pi)) ^
      (1 / (1 - α)) ≤ (p : ℝ)) :
    let ε : ℝ := (1 - 1 / Real.sqrt 2) / (2 * Real.sqrt n)
    (n : ℝ) * Real.log (3 / ε) - (n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi) ≤
      -(Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi))) * (n : ℝ) := by
  intro ε
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1m_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hsqrt2_gt1
    linarith
  have hε_pos : 0 < ε := div_pos h1m_pos (by positivity)
  have hinv_id : (1 - 1 / Real.sqrt 2)⁻¹ = 2 + Real.sqrt 2 := by
    have hmul : (1 - 1 / Real.sqrt 2) * (2 + Real.sqrt 2) = 1 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      nlinarith [hsq]
    exact inv_eq_of_mul_eq_one_right hmul
  have h3ε_le : 3 / ε ≤ 21 * (n : ℝ) := by
    have hsqrt_n_le : Real.sqrt n ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    have h3ε_eq : 3 / ε = 6 * (2 + Real.sqrt 2) * Real.sqrt n := by
      dsimp [ε]
      rw [div_div_eq_mul_div, div_eq_mul_inv, hinv_id]; ring
    rw [h3ε_eq]
    have h6 : 6 * (2 + Real.sqrt 2) ≤ 21 := by linarith
    exact mul_le_mul h6 hsqrt_n_le (Real.sqrt_nonneg _) (by norm_num)
  have hexp_frac_lt : Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi)) ≤ 1 := by
    have he1 : Real.exp (1 - α) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2pi : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hsp_gt2 : 2 < Real.sqrt (2 * Real.pi) := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlt := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 4) h2pi
      rwa [h4] at hlt
    rw [div_le_one (by positivity)]; linarith
  have hexp_exp_le : Real.exp (Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi))) ≤ 3 :=
    (Real.exp_le_exp.mpr hexp_frac_lt).trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hprod_le : (3 / ε) * Real.exp (Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi))) ≤
      72 * (n : ℝ) / α := by
    have h1 : 63 * (n : ℝ) ≤ 72 * (n : ℝ) / α := by
      rw [le_div_iff₀ hα0]; nlinarith
    calc (3 / ε) * Real.exp (Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi)))
        ≤ (21 * (n : ℝ)) * 3 := mul_le_mul h3ε_le hexp_exp_le (Real.exp_pos _).le (by positivity)
      _ = 63 * (n : ℝ) := by ring
      _ ≤ 72 * (n : ℝ) / α := h1
  have hlog_sum_le : Real.log (3 / ε) + Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi)) ≤
      Real.log (72 * (n : ℝ) / α) := by
    rw [← Real.log_exp (Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi))),
      ← Real.log_mul (div_pos (by norm_num) hε_pos).ne' (Real.exp_pos _).ne']
    exact Real.log_le_log (by positivity) hprod_le
  have hlog72_pos : 0 < Real.log (72 * (n : ℝ) / α) := by
    refine Real.log_pos ?_
    rw [one_lt_div hα0]; linarith
  have hlog72_le : Real.log (72 * (n : ℝ) / α) * Real.sqrt (2 * Real.pi) ≤
      ((p : ℝ) / (n : ℝ)) ^ (1 - α) := by
    have hdiv : (Real.log (72 * (n : ℝ) / α) * Real.sqrt (2 * Real.pi)) ^ (1 / (1 - α)) ≤
        (p : ℝ) / (n : ℝ) := (le_div_iff₀' hn_pos).mpr hp_log
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hdiv h1α_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hrpow_mul : (n : ℝ) * ((p : ℝ) / (n : ℝ)) ^ (1 - α) =
      (n : ℝ) ^ α * (p : ℝ) ^ (1 - α) := by
    have hn_sub : (n : ℝ) / (n : ℝ) ^ (1 - α) = (n : ℝ) ^ α := by
      have h1 : (n : ℝ) ^ (1 - (1 - α)) = (n : ℝ) ^ α := by congr 1; ring
      rw [← h1, Real.rpow_sub hn_pos 1 (1 - α), Real.rpow_one]
    rw [Real.div_rpow hp_pos.le hn_pos.le, mul_div_assoc', mul_comm (n : ℝ),
      mul_div_assoc, hn_sub, mul_comm]
  have hstep : Real.log (3 / ε) + Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi)) ≤
      ((p : ℝ) / (n : ℝ)) ^ (1 - α) / Real.sqrt (2 * Real.pi) :=
    hlog_sum_le.trans ((le_div_iff₀ hsp_pos).mpr hlog72_le)
  have hmul : (n : ℝ) * (Real.log (3 / ε) + Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi))) ≤
      (n : ℝ) * (((p : ℝ) / (n : ℝ)) ^ (1 - α) / Real.sqrt (2 * Real.pi)) :=
    mul_le_mul_of_nonneg_left hstep hn_pos.le
  have hrhs_eq : (n : ℝ) * (((p : ℝ) / (n : ℝ)) ^ (1 - α) / Real.sqrt (2 * Real.pi)) =
      (n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi) := by
    rw [← mul_div_assoc, hrpow_mul]
  rw [mul_add, hrhs_eq] at hmul
  linarith

/-- **Lemma 5.3** (`L1Interpolation.tex`, `Lemma \ref{lemma_interpolation_noise}`):
uniform lower bound on `‖∑ i, v i • X i‖_∞` over the Euclidean unit sphere `v ∈ S^{n-1}` for
i.i.d. `X_i ~ N(0, S)` covariates. -/
theorem sparse_dual_inf_lower_bound {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp_cond : (n : ℝ) *
      max ((Real.log (72 * (n : ℝ) / α) * Real.sqrt (2 * Real.pi)) ^ (1 / (1 - α)))
          (Real.exp (1 / α)) ≤ (p : ℝ)) :
    1 - (p : ℝ) * Real.exp (-(n : ℝ) / 2) -
        Real.exp (-(Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi))) * (n : ℝ)) ≤
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).real
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
            Real.sqrt ((α / 2) * Real.log ((p : ℝ) / (n : ℝ))) / invSqrtL1OpNorm S ≤
              linfNorm (∑ i : Fin n, v i • X i)} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hinv_pos : 0 < invSqrtL1OpNorm S := invSqrtL1OpNorm_pos hp hS
  have hp_log : (n : ℝ) *
      (Real.log (72 * (n : ℝ) / α) * Real.sqrt (2 * Real.pi)) ^ (1 / (1 - α)) ≤ (p : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hn_pos.le).trans hp_cond
  have hp_exp : Real.exp (1 / α) ≤ (p : ℝ) / (n : ℝ) :=
    (le_div_iff₀' hn_pos).mpr
      ((mul_le_mul_of_nonneg_left (le_max_right _ _) hn_pos.le).trans hp_cond)
  have hαlog_ge1 : 1 ≤ α * Real.log ((p : ℝ) / (n : ℝ)) := by
    have hlog_ge : 1 / α ≤ Real.log ((p : ℝ) / (n : ℝ)) := by
      rw [← Real.log_exp (1 / α)]
      exact Real.log_le_log (Real.exp_pos _) hp_exp
    have := mul_le_mul_of_nonneg_left hlog_ge hα0.le
    rwa [mul_one_div_cancel hα0.ne'] at this
  set t : ℝ := Real.sqrt (α * Real.log ((p : ℝ) / (n : ℝ)))
  have ht_ge1 : 1 ≤ t := Real.one_le_sqrt.mpr hαlog_ge1
  have ht_nonneg : 0 ≤ t := zero_le_one.trans ht_ge1
  set ε : ℝ := (1 - 1 / Real.sqrt 2) / (2 * Real.sqrt n)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have h1m_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hsqrt2_gt1
    linarith
  have hε0 : 0 < ε := div_pos h1m_pos (by positivity)
  have hε1 : ε ≤ 1 := by
    have hsqrt_n_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    dsimp [ε]; rw [div_le_one (by positivity)]
    have : 0 ≤ 1 / Real.sqrt 2 := by positivity
    linarith
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_sphere_eps_net_three_div n hε0 hε1
  let μZ := TauCeti.Probability.stdGaussianMatrix p n
  let φ : Matrix (Fin p) (Fin n) ℝ → (Fin n → EuclideanSpace ℝ (Fin p)) :=
    fun Z i ↦ (CFC.sqrt S).toEuclideanLin (WithLp.toLp 2 fun j : Fin p ↦ Z j i)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun i ↦
      (CFC.sqrt S).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
        ((WithLp.measurable_toLp 2 _).comp
          (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply i).comp (measurable_pi_apply j)))
  let E : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {X | ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      Real.sqrt ((α / 2) * Real.log ((p : ℝ) / (n : ℝ))) / invSqrtL1OpNorm S ≤
        linfNorm (∑ i : Fin n, v i • X i)}
  have hE_closed : IsClosed E := by
    have heq : E = ⋂ v ∈ {v : EuclideanSpace ℝ (Fin n) | ‖v‖ = 1},
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          Real.sqrt ((α / 2) * Real.log ((p : ℝ) / (n : ℝ))) / invSqrtL1OpNorm S ≤
            linfNorm (∑ i : Fin n, v i • X i)} := by
      ext X; simp [E]
    rw [heq]
    refine isClosed_biInter fun v _ ↦ isClosed_le continuous_const ?_
    have hsum_cont : Continuous (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
        ∑ i : Fin n, v i • X i) := by fun_prop
    exact (continuous_linfNorm p).comp hsum_cont
  rw [← map_cols_sqrt_stdGaussianMatrix S, map_measureReal_apply hφ_meas hE_closed.measurableSet]
  let B1 : Set (Matrix (Fin p) (Fin n) ℝ) :=
    {Z | ∃ j : Fin p, 2 * Real.sqrt n < ‖WithLp.toLp 2 (Z j)‖}
  let B2 : Set (Matrix (Fin p) (Fin n) ℝ) :=
    ⋃ w ∈ N, {Z : Matrix (Fin p) (Fin n) ℝ |
      linfNorm (WithLp.toLp 2 fun j : Fin p ↦ ∑ i : Fin n, w i * Z j i) ≤ t}
  have hB1_le : μZ.real B1 ≤ (p : ℝ) * Real.exp (-(n : ℝ) / 2) :=
    measureReal_max_row_norm_gt_two_sqrt_stdGaussianMatrix_le p n
  have hB2_le : μZ.real B2 ≤
      Real.exp (-(Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi))) * (n : ℝ)) := by
    have hunion : μZ.real B2 ≤ ∑ w ∈ N, μZ.real
        {Z : Matrix (Fin p) (Fin n) ℝ |
          linfNorm (WithLp.toLp 2 fun j : Fin p ↦ ∑ i : Fin n, w i * Z j i) ≤ t} :=
      measureReal_biUnion_finset_le N _
    have hterm (w : EuclideanSpace ℝ (Fin n)) (hw : w ∈ N) :
        μZ.real {Z : Matrix (Fin p) (Fin n) ℝ |
          linfNorm (WithLp.toLp 2 fun j : Fin p ↦ ∑ i : Fin n, w i * Z j i) ≤ t} ≤
          Real.exp (-(n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi)) := by
      have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hN_sub hw
      rw [measureReal_mulVec_linfNorm_le_stdGaussianMatrix hw_norm ht_nonneg]
      exact gaussian_tail_exp_bound hn hp hα0 hp_exp
    have hsum : ∑ w ∈ N, μZ.real
        {Z : Matrix (Fin p) (Fin n) ℝ |
          linfNorm (WithLp.toLp 2 fun j : Fin p ↦ ∑ i : Fin n, w i * Z j i) ≤ t} ≤
        (N.card : ℝ) * Real.exp (-(n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi)) := by
      calc ∑ w ∈ N, μZ.real
            {Z : Matrix (Fin p) (Fin n) ℝ |
              linfNorm (WithLp.toLp 2 fun j : Fin p ↦ ∑ i : Fin n, w i * Z j i) ≤ t}
          ≤ ∑ _w ∈ N, Real.exp (-(n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi)) :=
            Finset.sum_le_sum fun w hw ↦ hterm w hw
        _ = (N.card : ℝ) * Real.exp (-(n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi)) :=
            by simp
    have hcard_exp : (3 / ε) ^ n *
        Real.exp (-(n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi)) =
        Real.exp ((n : ℝ) * Real.log (3 / ε) -
          (n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi)) := by
      have hpow : (3 / ε) ^ n = Real.exp ((n : ℝ) * Real.log (3 / ε)) := by
        rw [Real.exp_nat_mul, Real.exp_log (div_pos (by norm_num : (0 : ℝ) < 3) hε0)]
      rw [hpow, ← Real.exp_add]; congr 1; ring
    have hexp_le := Real.exp_le_exp.mpr (lemma53_exponent_bound hn hp hα0 hα1 hp_log)
    calc μZ.real B2
        ≤ (N.card : ℝ) * Real.exp (-(n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi)) :=
          hunion.trans hsum
      _ ≤ (3 / ε) ^ n * Real.exp (-(n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_right hN_card (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * Real.log (3 / ε) -
            (n : ℝ) ^ α * (p : ℝ) ^ (1 - α) / Real.sqrt (2 * Real.pi)) := hcard_exp
      _ ≤ Real.exp (-(Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi))) * (n : ℝ)) := hexp_le
  have hsub : (φ ⁻¹' E)ᶜ ⊆ B1 ∪ B2 := by
    intro Z hZ
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨hnot1, hnot2⟩ := hnot
    apply hZ
    change ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      Real.sqrt ((α / 2) * Real.log ((p : ℝ) / (n : ℝ))) / invSqrtL1OpNorm S ≤
        linfNorm (∑ i : Fin n, v i • φ Z i)
    intro v hv
    have hv_sph : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hv
    obtain ⟨w, hwN, hvw⟩ := hN_cov v hv_sph
    have hrow : ∀ j : Fin p, ‖WithLp.toLp 2 (Z j)‖ ≤ 2 * Real.sqrt n := by
      intro j; by_contra hgt; push Not at hgt; exact hnot1 ⟨j, hgt⟩
    let Zv : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j : Fin p ↦ ∑ i : Fin n, v i * Z j i
    let Zw : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j : Fin p ↦ ∑ i : Fin n, w i * Z j i
    have hZw_gt : t < linfNorm Zw := by
      by_contra hle; push Not at hle
      exact hnot2 (Set.mem_biUnion hwN hle)
    have hdiff_le : linfNorm Zw - linfNorm Zv ≤ 2 * ε * Real.sqrt n := by
      have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_mem_eq_sup' hne (fun j : Fin p ↦ |Zw j|)
      have hlinf_Zw : linfNorm Zw = |Zw j₀| := (linfNorm_eq_sup' hp Zw).trans hj₀
      have hcoord_diff : |Zw j₀ - Zv j₀| ≤ 2 * ε * Real.sqrt n := by
        have hinner : Zw j₀ - Zv j₀ = ⟪w - v, WithLp.toLp 2 (Z j₀)⟫_ℝ := by
          simp only [Zw, Zv, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hinner]
        calc |⟪w - v, WithLp.toLp 2 (Z j₀)⟫_ℝ|
            ≤ ‖w - v‖ * ‖WithLp.toLp 2 (Z j₀)‖ := abs_real_inner_le_norm _ _
          _ ≤ ε * (2 * Real.sqrt n) := by
              rw [norm_sub_rev]
              exact mul_le_mul hvw (hrow j₀) (norm_nonneg _) hε0.le
          _ = 2 * ε * Real.sqrt n := by ring
      have htri : |Zw j₀| ≤ |Zv j₀| + |Zw j₀ - Zv j₀| := by
        have := abs_add_le (Zv j₀) (Zw j₀ - Zv j₀); simpa using this
      linarith [abs_apply_le_linfNorm Zv j₀]
    have h2ε : 2 * ε * Real.sqrt n = 1 - 1 / Real.sqrt 2 := by
      dsimp [ε]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
    have hZv_ge : Real.sqrt ((α / 2) * Real.log ((p : ℝ) / (n : ℝ))) ≤ linfNorm Zv := by
      have ht_div : t / Real.sqrt 2 = Real.sqrt ((α / 2) * Real.log ((p : ℝ) / (n : ℝ))) := by
        dsimp [t]; rw [← Real.sqrt_div (by positivity)]; congr 1; ring
      have h1 : t - (1 - 1 / Real.sqrt 2) ≥ t / Real.sqrt 2 := by
        have : (1 - 1 / Real.sqrt 2) * 1 ≤ (1 - 1 / Real.sqrt 2) * t :=
          mul_le_mul_of_nonneg_left ht_ge1 h1m_pos.le
        linarith [show t - (1 - 1 / Real.sqrt 2) * t = t / Real.sqrt 2 by ring]
      linarith
    have hsum_eq : ∑ i : Fin n, v i • φ Z i = (CFC.sqrt S).toEuclideanLin Zv := by
      have hlin : ∑ i : Fin n, v i • φ Z i =
          (CFC.sqrt S).toEuclideanLin (∑ i : Fin n, v i • WithLp.toLp 2 fun j : Fin p ↦ Z j i) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
      rw [hlin]; congr 1; ext j
      simp [Zv, WithLp.ofLp_sum, Finset.sum_apply]
    have hinv_eq : Zv = (CFC.sqrt S)⁻¹.toEuclideanLin (∑ i : Fin n, v i • φ Z i) := by
      rw [hsum_eq, cfcSqrt_inv_toEuclideanLin_apply hS]
    have hlinf_inv : linfNorm Zv ≤ invSqrtL1OpNorm S * linfNorm (∑ i : Fin n, v i • φ Z i) := by
      rw [hinv_eq]; exact linfNorm_invSqrt_le hp hS _
    exact (div_le_iff₀' hinv_pos).mpr (hZv_ge.trans hlinf_inv)
  have hcompl_le : μZ.real (φ ⁻¹' E)ᶜ ≤
      (p : ℝ) * Real.exp (-(n : ℝ) / 2) +
        Real.exp (-(Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi))) * (n : ℝ)) :=
    (measureReal_mono hsub).trans ((measureReal_union_le B1 B2).trans (add_le_add hB1_le hB2_le))
  have hmeas_pre : MeasurableSet (φ ⁻¹' E) := hE_closed.measurableSet.preimage hφ_meas
  have hsum_one : μZ.real (φ ⁻¹' E)ᶜ = 1 - μZ.real (φ ⁻¹' E) := by
    rw [probReal_compl_eq_one_sub hmeas_pre]
  linarith

/-- Infimum form of Lemma 5.3 (`L1Interpolation.tex`, `Lemma \ref{lemma_interpolation_noise}`). -/
theorem sparse_dual_sInf_lower_bound {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp_cond : (n : ℝ) *
      max ((Real.log (72 * (n : ℝ) / α) * Real.sqrt (2 * Real.pi)) ^ (1 / (1 - α)))
          (Real.exp (1 / α)) ≤ (p : ℝ)) :
    1 - (p : ℝ) * Real.exp (-(n : ℝ) / 2) -
        Real.exp (-(Real.exp (1 - α) / (2 * Real.sqrt (2 * Real.pi))) * (n : ℝ)) ≤
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).real
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          Real.sqrt ((α / 2) * Real.log ((p : ℝ) / (n : ℝ))) / invSqrtL1OpNorm S ≤
            sInf {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
              ‖v‖ = 1 ∧ t = linfNorm (∑ i : Fin n, v i • X i)}} := by
  refine (sparse_dual_inf_lower_bound hn hp hS hα0 hα1 hp_cond).trans (measureReal_mono ?_)
  intro X hX
  have hne : ({t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
      ‖v‖ = 1 ∧ t = linfNorm (∑ i : Fin n, v i • X i)}).Nonempty :=
    ⟨_, EuclideanSpace.single ⟨0, hn⟩ 1, by simp, rfl⟩
  exact le_csInf hne fun _ ⟨v, hv, ht⟩ ↦ ht ▸ hX v hv

private lemma linearIndependent_of_linfNorm_inf_pos {n p : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin p)} {m : ℝ} (hm : 0 < m)
    (hinf : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → m ≤ linfNorm (∑ i : Fin n, v i • X i)) :
    LinearIndependent ℝ X := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
  by_contra hci
  have hv0 : v ≠ 0 := fun h ↦ hci (congrFun (congrArg WithLp.ofLp h) i)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have hu_sum : ∑ k : Fin n, u k • X k = 0 := by
    calc ∑ k : Fin n, u k • X k
        = ∑ k : Fin n, (‖v‖⁻¹ * c k) • X k := rfl
      _ = ‖v‖⁻¹ • ∑ k : Fin n, c k • X k := by simp_rw [mul_smul, ← Finset.smul_sum]
      _ = 0 := by rw [hc, smul_zero]
  have hge := hinf u hu_norm
  rw [hu_sum, linfNorm_zero] at hge
  linarith

private lemma exists_noiseInterpolator_l1_of_linearIndependent {n p : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin p)} (hX : LinearIndependent ℝ X) (ξ : Fin n → ℝ) :
    ∃ νHat : EuclideanSpace ℝ (Fin p), IsNoiseInterpolator (l1Seminorm p) X ξ νHat := by
  let A : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun h ↦ WithLp.toLp 2 fun i ↦ ⟪X i, h⟫_ℝ
      map_add' := fun h₁ h₂ ↦ by ext i; simp [inner_add_right]
      map_smul' := fun c h ↦ by ext i; simp [real_inner_smul_right] }
  have hA_surj : Function.Surjective A := by
    have hrange : LinearMap.range A = ⊤ := by
      by_contra hne
      have : (LinearMap.range A).HasOrthogonalProjection := inferInstance
      obtain ⟨y, hy_notMem⟩ := SetLike.exists_notMem_of_ne_top (LinearMap.range A) hne
      obtain ⟨w, hw_mem, hyw_orth⟩ :=
        Submodule.HasOrthogonalProjection.exists_orthogonal (K := LinearMap.range A) y
      let v := y - w
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr fun heq ↦ hy_notMem (heq ▸ hw_mem)
      have hv_zero : ∀ h : EuclideanSpace ℝ (Fin p), ⟪∑ i, v i • X i, h⟫_ℝ = 0 := fun h ↦ by
        have hinner : ⟪A h, v⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ v).mp hyw_orth (A h) ⟨h, rfl⟩
        have hsum : ⟪A h, v⟫_ℝ = ∑ i, v i * ⟪X i, h⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, A]
        rw [sum_inner]; simp_rw [real_inner_smul_left]; linarith
      have hlin : ∑ i, v i • X i = 0 := inner_self_eq_zero.mp (hv_zero _)
      apply hv_ne; ext i
      exact Fintype.linearIndependent_iff.mp hX v hlin i
    intro y; rw [← LinearMap.mem_range, hrange]; trivial
  obtain ⟨h₀, hh₀⟩ := hA_surj (WithLp.toLp 2 ξ)
  have hh₀_interp : ∀ i : Fin n, ⟪X i, h₀⟫_ℝ = ξ i := fun i ↦
    congrFun (congrArg WithLp.ofLp hh₀) i
  let K : Set (EuclideanSpace ℝ (Fin p)) :=
    {h | (∀ i : Fin n, ⟪X i, h⟫_ℝ = ξ i) ∧ l1Seminorm p h ≤ l1Seminorm p h₀}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {h : EuclideanSpace ℝ (Fin p) | ∀ i : Fin n, ⟪X i, h⟫_ℝ = ξ i} := by
      rw [show {h : EuclideanSpace ℝ (Fin p) | ∀ i : Fin n, ⟪X i, h⟫_ℝ = ξ i} =
          ⋂ i : Fin n, {h | ⟪X i, h⟫_ℝ = ξ i} by ext h; simp]
      exact isClosed_iInter fun i ↦
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact h1.inter (isClosed_le (continuous_l1Seminorm p) continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨l1Seminorm p h₀, fun h hh ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using (l1Seminorm_coercive h).trans hh.2⟩
  obtain ⟨νHat, hν_mem, hν_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd).exists_isMinOn
      ⟨h₀, hh₀_interp, le_rfl⟩ (continuous_l1Seminorm p).continuousOn
  refine ⟨νHat, (isNoiseInterpolator_iff ..).mpr ((isMinNormInterpolator_iff ..).mpr
    ⟨hν_mem.1, fun h hh ↦ ?_⟩)⟩
  by_cases hle : l1Seminorm p h ≤ l1Seminorm p h₀
  · exact hν_min ⟨hh, hle⟩
  · push Not at hle; exact (hν_min ⟨hh₀_interp, le_rfl⟩).trans hle.le

/-- Existence and $\ell_1$-norm upper bound for the minimum-norm noise interpolator `νHat` on the
Lemma 5.3 uniform dual-norm event. -/
theorem noiseInterpolator_l1_bound_of_dualInf {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {β : ℝ} (hβ0 : 0 < β)
    (hlog_pos : 0 < Real.log ((p : ℝ) / (n : ℝ)))
    {X : Fin n → EuclideanSpace ℝ (Fin p)}
    (hX : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      Real.sqrt ((β / 2) * Real.log ((p : ℝ) / (n : ℝ))) / invSqrtL1OpNorm S ≤
        linfNorm (∑ i : Fin n, v i • X i))
    (ξ : Fin n → ℝ) :
    ∃ νHat : EuclideanSpace ℝ (Fin p),
      IsNoiseInterpolator (l1Seminorm p) X ξ νHat ∧
        l1Seminorm p νHat ≤
          invSqrtL1OpNorm S * ‖WithLp.toLp 2 ξ‖ /
            Real.sqrt ((β / 2) * Real.log ((p : ℝ) / (n : ℝ))) := by
  have hinv_pos : 0 < invSqrtL1OpNorm S := invSqrtL1OpNorm_pos hp hS
  have hm_pos : 0 < Real.sqrt ((β / 2) * Real.log ((p : ℝ) / (n : ℝ))) / invSqrtL1OpNorm S := by
    positivity
  have hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ l1Seminorm p x :=
    ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact l1Seminorm_coercive x⟩
  have hlin := linearIndependent_of_linfNorm_inf_pos hm_pos hX
  obtain ⟨νHat, hνHat⟩ := exists_noiseInterpolator_l1_of_linearIndependent hlin ξ
  have hν_bdd := (noiseInterpolator_norm_bounds (continuous_l1Seminorm p) hcoerc hlin hνHat).2
  have hinf_ge : Real.sqrt ((β / 2) * Real.log ((p : ℝ) / (n : ℝ))) / invSqrtL1OpNorm S ≤
      sInf {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
        t = dualNorm (l1Seminorm p) (∑ i, v i • X i)} := by
    refine le_csInf ⟨_, ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp, rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩; rw [dualNorm_l1Seminorm]; exact hX v hv
  refine ⟨νHat, hνHat, ?_⟩
  have h1 := hν_bdd (lt_of_lt_of_le hm_pos hinf_ge)
  have h2 := div_le_div_of_nonneg_left (norm_nonneg (WithLp.toLp 2 ξ)) hm_pos hinf_ge
  calc l1Seminorm p νHat
      ≤ ‖WithLp.toLp 2 ξ‖ /
          (Real.sqrt ((β / 2) * Real.log ((p : ℝ) / (n : ℝ))) / invSqrtL1OpNorm S) := h1.trans h2
    _ = invSqrtL1OpNorm S * ‖WithLp.toLp 2 ξ‖ /
          Real.sqrt ((β / 2) * Real.log ((p : ℝ) / (n : ℝ))) := by
        rw [div_div_eq_mul_div]; ring

end Lemma53

end Papers.arxiv_2012_00807
