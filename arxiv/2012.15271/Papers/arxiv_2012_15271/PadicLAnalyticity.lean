module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Knospe, "A note on regularized
   Bernoulli distributions and p-adic Dirichlet expansions", arXiv:2012.15271
   (arXiv:2012.15271v1), https://arxiv.org/abs/2012.15271v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.BernoulliDistribution
public import PaperLib.NumberTheory.Padics.BinomialPowerSeries
public import PaperLib.NumberTheory.Padics.KubotaLeopoldt
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Papers.arxiv_2012_15271.AlternatingMeasure
public import Papers.arxiv_2012_15271.Characters
public import Papers.arxiv_2012_15271.PadicLFunction
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Pseudomeasure

/-!
# Analyticity of $L_p(s, \chi)$, Odd-Character Vanishing, and Simple Pole at $s = 1$

This module proves the analyticity, odd-character vanishing, and simple-pole properties of the
Kubota--Leopoldt $p$-adic $L$-function $L_p(s, \chi)$ for every prime-power level $m \ge 0$
($p > 2$), formalizing the analyticity and pole claims of Section 3 (Corollary 3.1) of Heiko
Knospe, *"A note on regularized Bernoulli distributions and $p$-adic Dirichlet expansions"*
(`arXiv:2012.15271v1`).

## Main declarations

* `Papers.arxiv_2012_15271.padicLNumeratorUnitPadic`,
  `Papers.arxiv_2012_15271.padicLDenominatorUnitPadic`,
  `Papers.arxiv_2012_15271.analyticOnNhd_padicLNumeratorUnitPadic`,
  `Papers.arxiv_2012_15271.analyticOnNhd_padicLDenominatorUnitPadic`: restricted residue power
  series decomposition of the Mellin numerator and denominator on the closed unit disc
  $\mathbb{Z}_p \subset \mathbb{Q}_p$.
* `Papers.arxiv_2012_15271.analyticOnNhd_padicLFunctionPadic_one_compl`,
  `Papers.arxiv_2012_15271.analyticOnNhd_padicLFunctionPadic_of_ne_one`: analyticity of
  $s \mapsto L_p(s, \chi)$ on $\mathbb{Z}_p \setminus \{1\}$ for all $\chi$ and on all of
  $\mathbb{Z}_p$ whenever $\chi \neq \mathbf{1}$.
* `Papers.arxiv_2012_15271.padicLFunction_eq_zero_of_odd`: identical vanishing $L_p(s, \chi) = 0$
  for odd characters $\chi(-1) = -1$.
* `Papers.arxiv_2012_15271.tendsto_sub_one_mul_padicLFunctionPadic_one`,
  `Papers.arxiv_2012_15271.meromorphicAt_padicLFunctionPadic_one`,
  `Papers.arxiv_2012_15271.meromorphicOrderAt_padicLFunctionPadic_one`: simple pole at $s = 1$
  for $\chi = \mathbf{1}$ with residue $1 - p^{-1}$ and meromorphic order $-1$.

## Source correspondence

- `Bernoulli-p-adic-Dirichlet.tex` (`arXiv:2012.15271v1`,
  Section 3, Corollary 3.1, line 140):
  - Analyticity of $L_p(s, \chi)$ on $\mathbb{Z}_p$ away from $(\chi, s) = (\mathbf{1}, 1)$:
    `analyticOnNhd_padicLFunctionPadic_one_compl`, `analyticOnNhd_padicLFunctionPadic_of_ne_one`.
  - Odd-character vanishing and simple pole at $s = 1$ for $\chi = \mathbf{1}$:
    `padicLFunction_eq_zero_of_odd`, `tendsto_sub_one_mul_padicLFunctionPadic_one`,
    `meromorphicAt_padicLFunctionPadic_one`, `meromorphicOrderAt_padicLFunctionPadic_one`.

## Formalization Notes

- Corollary 3.1 (`Bernoulli-p-adic-Dirichlet.tex`, line 140) writes that the simple pole at
  $s = 1$ occurs for $\chi = \omega$, whereas under the paper's Section 1 convention $\omega(-1)
  = -1$ implies $L_p(s, \omega) \equiv 0$ is analytic and the pole occurs instead at the trivial
  character $\chi = \mathbf{1}$ (`README.md#formalization-notes`, item 1; counterexample in
  `DirichletExpansion.lean`).
-/

public section

open Filter Topology ContinuousMap
open scoped AbstractMeasure

namespace Papers.arxiv_2012_15271

/-! ### 1. Restricted residue power series for the Mellin numerator -/

section ResiduePowerSeries

private lemma norm_principalUnit_coe_sub_one_le {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) :
    ‖((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ := by
  have h := norm_principalUnit_sub_one_le (p := p) u
  simpa [PadicInt.norm_def] using h

private noncomputable def logPowUnitCont (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    C(ℤ_[p]ˣ, ℚ_[p]) where
  toFun u :=
    ((Padic.padicLogOneAdd (((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - 1)) ^ k) /
      (k.factorial : ℚ_[p])
  continuous_toFun := by
    have hprin : Continuous fun u : ℤ_[p]ˣ ↦ ((principalUnit p u : ℤ_[p]ˣ) : ℤ_[p]) := by
      have : (fun u : ℤ_[p]ˣ ↦ ((principalUnit p u : ℤ_[p]ˣ) : ℤ_[p])) =
          fun u ↦ ((teichmullerZModUnits p hp2
            (ZMod.unitsMap (by rw [pow_one]) (PadicInt.unitsToZModPow 1 u))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
            (u : ℤ_[p]) := by
        ext u
        rw [principalUnit_eq_inv_mul, Units.val_mul,
          ← teichmullerZModUnits_unitsToZModPow_one hp2 u, map_inv]
      rw [this]
      refine Continuous.mul ?_ Units.continuous_val
      have hsec : Continuous (teichmullerZModUnits p hp2) := continuous_of_discreteTopology
      have hmod : Continuous (PadicInt.unitsToZModPow 1 : ℤ_[p]ˣ → (ZMod (p ^ 1))ˣ) :=
        (PadicInt.unitsToZModPow 1).continuous
      have hmap : Continuous (ZMod.unitsMap (by rw [pow_one]) : (ZMod (p ^ 1))ˣ → (ZMod p)ˣ) :=
        continuous_of_discreteTopology
      exact Units.continuous_val.comp (hsec.comp (continuous_inv.comp (hmap.comp hmod)))
    have hprin_q : Continuous fun u : ℤ_[p]ˣ ↦ ((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) :=
      continuous_subtype_val.comp hprin
    have hlog : Continuous fun u : ℤ_[p]ˣ ↦
        Padic.padicLogOneAdd (((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - 1) := by
      rw [continuous_iff_continuousAt]
      intro u₀
      rw [Metric.continuousAt_iff']
      intro ε hε
      let δ := min ε ((p : ℝ)⁻¹)
      have hδ : 0 < δ := lt_min hε (inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos))
      filter_upwards [hprin_q.continuousAt (Metric.ball_mem_nhds _ hδ)] with u hu
      have hdist : ‖((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) -
          ((principalUnit p u₀ : ℤ_[p]ˣ) : ℚ_[p])‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu
      rw [dist_eq_norm]
      let v : ℤ_[p]ˣ := (principalUnit p u₀)⁻¹ * principalUnit p u
      have hv_sub : ((v : ℤ_[p]ˣ) : ℚ_[p]) - 1 =
          (((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - ((principalUnit p u₀ : ℤ_[p]ˣ) : ℚ_[p])) *
            (((principalUnit p u₀ : ℤ_[p]ˣ) : ℚ_[p])⁻¹) := by
        have hmul : ((principalUnit p u₀ : ℤ_[p]ˣ) : ℚ_[p]) * ((v : ℤ_[p]ˣ) : ℚ_[p]) =
            ((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) := by
          dsimp only [v]
          rw [← PadicInt.coe_mul, ← Units.val_mul, mul_inv_cancel_left]
        have hne0 : ((principalUnit p u₀ : ℤ_[p]ˣ) : ℚ_[p]) ≠ 0 :=
          PadicInt.coe_ne_zero.mpr (Units.ne_zero _)
        field_simp [hne0]
        linear_combination hmul
      have hu₀_norm : ‖((principalUnit p u₀ : ℤ_[p]ˣ) : ℚ_[p])‖ = 1 := by
        rw [← PadicInt.norm_def]
        exact PadicInt.norm_units _
      have hv_norm : ‖((v : ℤ_[p]ˣ) : ℚ_[p]) - 1‖ < δ := by
        rw [hv_sub, norm_mul, norm_inv, hu₀_norm, inv_one, mul_one]
        exact hdist
      have hv_conv : Padic.IsLogExpConvergent (((v : ℤ_[p]ˣ) : ℚ_[p]) - 1) :=
        Padic.isLogExpConvergent_of_norm_le_inv hp2 (hv_norm.le.trans (min_le_right _ _))
      have hu₀_conv : Padic.IsLogExpConvergent (((principalUnit p u₀ : ℤ_[p]ˣ) : ℚ_[p]) - 1) :=
        Padic.isLogExpConvergent_of_norm_le_inv hp2 (norm_principalUnit_coe_sub_one_le u₀)
      have hadd :
          (((principalUnit p u₀ : ℤ_[p]ˣ) : ℚ_[p]) - 1) +
            (((v : ℤ_[p]ˣ) : ℚ_[p]) - 1) +
            (((principalUnit p u₀ : ℤ_[p]ˣ) : ℚ_[p]) - 1) *
              (((v : ℤ_[p]ˣ) : ℚ_[p]) - 1) =
          ((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - 1 := by
        have hmul : ((principalUnit p u₀ : ℤ_[p]ˣ) : ℚ_[p]) * ((v : ℤ_[p]ˣ) : ℚ_[p]) =
            ((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) := by
          dsimp only [v]
          rw [← PadicInt.coe_mul, ← Units.val_mul, mul_inv_cancel_left]
        linear_combination hmul
      rw [← hadd, Padic.padicLogOneAdd_add_mul hu₀_conv hv_conv, add_sub_cancel_left,
        Padic.norm_padicLogOneAdd_eq hv_conv]
      exact hv_norm.trans_le (min_le_left _ _)
    exact (hlog.pow k).div_const _

private noncomputable def residueIndicator (p : ℕ) [Fact p.Prime] (m : ℕ)
    (u₀ : (ZMod (p ^ m))ˣ) : C(ℤ_[p]ˣ, ℚ_[p]) :=
  fiberIndicator ⟨PadicInt.unitsToZModPow m, (PadicInt.unitsToZModPow m).continuous⟩ u₀

private noncomputable def logPowResidueIntegrand (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (m : ℕ) (u₀ : (ZMod (p ^ m))ˣ) (k : ℕ) : C(ℤ_[p]ˣ, ℚ_[p]) :=
  residueIndicator p m u₀ * logPowUnitCont p hp2 k

private lemma norm_logPowResidueIntegrand_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (m : ℕ) (u₀ : (ZMod (p ^ m))ˣ) (k : ℕ) :
    ‖logPowResidueIntegrand p hp2 m u₀ k‖ ≤
      ((p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1)))) ^ k := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro u
  dsimp only [logPowResidueIntegrand, ContinuousMap.mul_apply, residueIndicator, logPowUnitCont]
  rw [fiberIndicator_apply, ContinuousMap.coe_mk, ContinuousMap.coe_mk]
  split_ifs
  · rw [one_mul]
    exact Padic.norm_pow_div_factorial_le_geometric
      (Padic.isLogExpConvergent_padicLogOneAdd
        (Padic.isLogExpConvergent_of_norm_le_inv hp2 (norm_principalUnit_coe_sub_one_le u))) k
  · rw [zero_mul, norm_zero]
    positivity

private noncomputable def numeratorResidueSeries (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (g : ℤ_[p]ˣ) (m : ℕ) (u₀ : (ZMod (p ^ m))ˣ) : PowerSeries ℚ_[p] :=
  PowerSeries.mk fun k : ℕ ↦
    AbstractMeasure.extendCoefficients
      PadicInt.Coe.ringHom PadicInt.norm_coe_ringHom_le_one
      (AbstractMeasure.kubotaLeopoldtNumerator g)
      (logPowResidueIntegrand p hp2 m u₀ k)

private lemma isRestricted_numeratorResidueSeries {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (g : ℤ_[p]ˣ) (m : ℕ) (u₀ : (ZMod (p ^ m))ˣ) :
    (numeratorResidueSeries p hp2 g m u₀).IsRestricted 1 := by
  rw [PowerSeries.isRestricted_iff']
  have hr_lt : (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1))) < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (Fact.out : p.Prime).one_lt) ?_
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      linarith
    exact neg_lt_zero.mpr (div_pos zero_lt_one hp1)
  refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt)
  rw [numeratorResidueSeries, PowerSeries.coeff_mk, one_pow, mul_one]
  let L := AbstractMeasure.toCLMEquiv
    (AbstractMeasure.extendCoefficients
      PadicInt.Coe.ringHom PadicInt.norm_coe_ringHom_le_one
      (AbstractMeasure.kubotaLeopoldtNumerator g))
  have hop : ‖L‖ ≤ 1 := AbstractMeasure.norm_toCLMEquiv_extendCoefficients_le _ _ _
  have heq : AbstractMeasure.extendCoefficients
      PadicInt.Coe.ringHom PadicInt.norm_coe_ringHom_le_one
      (AbstractMeasure.kubotaLeopoldtNumerator g)
      (logPowResidueIntegrand p hp2 m u₀ k) =
      L (logPowResidueIntegrand p hp2 m u₀ k) :=
    (AbstractMeasure.coe_toCLMEquiv _ _).symm
  rw [heq]
  calc
    ‖L (logPowResidueIntegrand p hp2 m u₀ k)‖ ≤
        ‖L‖ * ‖logPowResidueIntegrand p hp2 m u₀ k‖ := L.le_opNorm _
    _ ≤ 1 * ((p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1)))) ^ k :=
        mul_le_mul hop (norm_logPowResidueIntegrand_le hp2 m u₀ k) (norm_nonneg _) zero_le_one
    _ = ((p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1)))) ^ k := one_mul _

private noncomputable def principalPowUnitCont (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (t : ℤ_[p]) : C(ℤ_[p]ˣ, ℚ_[p]) where
  toFun u := principalPow p (K := ℚ_[p]) u t
  continuous_toFun := continuous_principalPow hp2 t

private lemma evalAt_numeratorResidueSeries {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (g : ℤ_[p]ˣ) (m : ℕ) (u₀ : (ZMod (p ^ m))ˣ) (t : ℤ_[p]) :
    (numeratorResidueSeries p hp2 g m u₀).evalAt (t : ℚ_[p]) =
      AbstractMeasure.extendCoefficients
        PadicInt.Coe.ringHom PadicInt.norm_coe_ringHom_le_one
        (AbstractMeasure.kubotaLeopoldtNumerator g)
        (residueIndicator p m u₀ * principalPowUnitCont p hp2 t) := by
  let r : ℝ := (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1)))
  have hr_lt : r < 1 := by
    dsimp only [r]
    refine Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (Fact.out : p.Prime).one_lt) ?_
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      linarith
    exact neg_lt_zero.mpr (div_pos zero_lt_one hp1)
  let term : ℕ → C(ℤ_[p]ˣ, ℚ_[p]) :=
    fun k ↦ (t : ℚ_[p]) ^ k • logPowResidueIntegrand p hp2 m u₀ k
  let target : C(ℤ_[p]ˣ, ℚ_[p]) := residueIndicator p m u₀ * principalPowUnitCont p hp2 t
  have hu_hasSum (u : ℤ_[p]ˣ) : HasSum (fun k ↦ term k u) (target u) := by
    dsimp only [term, target, logPowResidueIntegrand, ContinuousMap.smul_apply,
      ContinuousMap.mul_apply, smul_eq_mul]
    have hfactor (k : ℕ) :
        (t : ℚ_[p]) ^ k * (residueIndicator p m u₀ u * logPowUnitCont p hp2 k u) =
          residueIndicator p m u₀ u * ((t : ℚ_[p]) ^ k * logPowUnitCont p hp2 k u) := by ring
    simp_rw [hfactor]
    refine HasSum.mul_left (residueIndicator p m u₀ u) ?_
    dsimp only [logPowUnitCont, principalPowUnitCont, ContinuousMap.coe_mk]
    have ha : Padic.IsLogExpConvergent (((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - 1) :=
      Padic.isLogExpConvergent_of_norm_le_inv hp2 (norm_principalUnit_coe_sub_one_le u)
    have hhas := (Padic.isRestricted_one_oneAddPowSeries ha).hasSum_evalAt
      (b := (t : ℚ_[p])) (PadicInt.norm_le_one t)
    have heval_eq :
        (Padic.oneAddPowSeries (((principalUnit p u : ℤ_[p]ˣ) : ℚ_[p]) - 1)).evalAt
          (t : ℚ_[p]) = principalPow p (K := ℚ_[p]) u t := by
      rw [principalPow_eq_principalPowPadic, principalPowPadic_def, Algebra.algebraMap_self,
        RingHom.id_apply]
    rw [heval_eq] at hhas
    refine hhas.congr_fun fun k ↦ ?_
    rw [Padic.coeff_oneAddPowSeries, smul_eq_mul, mul_comm]
  have htend_part : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, term k) atTop (𝓝 target) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend_geom : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_geom ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro u
    have hu_sum := hu_hasSum u
    have htail : ((∑ k ∈ Finset.range n, term k) - target) u =
        -(∑' k : ℕ, term (k + n) u) := by
      have htsum := ((hasSum_nat_add_iff' n).mpr hu_sum).tsum_eq
      rw [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply]
      linear_combination htsum
    rw [htail, norm_neg]
    have hbound : ‖∑' k : ℕ, term (k + n) u‖ ≤ r ^ n := by
      refine (IsUltrametricDist.norm_tsum_le fun k : ℕ ↦ term (k + n) u).trans
        (ciSup_le fun k ↦ ?_)
      have hk_le : ‖term (k + n) u‖ ≤ r ^ (k + n) := by
        calc
          ‖term (k + n) u‖ ≤ ‖term (k + n)‖ := ContinuousMap.norm_coe_le_norm _ u
          _ ≤ r ^ (k + n) := by
            dsimp only [term]
            rw [norm_smul, norm_pow]
            calc
              ‖(t : ℚ_[p])‖ ^ (k + n) * ‖logPowResidueIntegrand p hp2 m u₀ (k + n)‖ ≤
                  1 ^ (k + n) * r ^ (k + n) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (PadicInt.norm_le_one t) _)
                  (norm_logPowResidueIntegrand_le hp2 m u₀ _) (norm_nonneg _) (by positivity)
              _ = r ^ (k + n) := by simp
      exact hk_le.trans (pow_le_pow_of_le_one (by positivity) hr_lt.le (Nat.le_add_left n k))
    have hNn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
    exact hbound.trans_lt hNn
  let L := AbstractMeasure.toCLMEquiv
    (AbstractMeasure.extendCoefficients
      PadicInt.Coe.ringHom PadicInt.norm_coe_ringHom_le_one
      (AbstractMeasure.kubotaLeopoldtNumerator g))
  have hlim_L : Tendsto (fun n : ℕ ↦ L (∑ k ∈ Finset.range n, term k)) atTop (𝓝 (L target)) :=
    (L.continuous.tendsto target).comp htend_part
  have heval_sum := (isRestricted_numeratorResidueSeries hp2 g m u₀).hasSum_evalAt
    (b := (t : ℚ_[p])) (PadicInt.norm_le_one t)
  rw [← AbstractMeasure.coe_toCLMEquiv]
  refine tendsto_nhds_unique heval_sum.tendsto_sum_nat ?_
  refine hlim_L.congr fun n ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [term, numeratorResidueSeries]
  rw [PowerSeries.coeff_mk, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
    AbstractMeasure.coe_toCLMEquiv]

/-- Numerator function $s \mapsto -\psi_{\chi, s}(\lambda_g)$ on $\mathbb{Q}_p$, defined via the
restricted residue power series `numeratorResidueSeries` so that it is visibly analytic on the
closed unit disc $\mathbb{Z}_p = \mathrm{Metric.closedBall}\ 0\ 1$. -/
noncomputable def padicLNumeratorUnitPadic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (g : ℤ_[p]ˣ)
    {m : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℚ_[p]) : K :=
  -∑ u₀ : (ZMod (p ^ m))ˣ,
    χ u₀ * algebraMap ℚ_[p] K ((numeratorResidueSeries p hp2 g m u₀).evalAt (1 - s))

/-- Denominator function $s \mapsto 1 - \psi_{\chi, s}(g)$ on $\mathbb{Q}_p$. -/
noncomputable def padicLDenominatorUnitPadic (p : ℕ) [Fact p.Prime] (g : ℤ_[p]ˣ)
    {m : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℚ_[p]) : K :=
  1 - liftDirichletChar χ g * principalPowPadic p (K := K) g (1 - s)

/-- Analyticity of the Mellin numerator $s \mapsto -\psi_{\chi, s}(\lambda_g)$ on the closed
unit disc $\mathbb{Z}_p \subset \mathbb{Q}_p$. -/
theorem analyticOnNhd_padicLNumeratorUnitPadic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (g : ℤ_[p]ˣ) {m : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) :
    AnalyticOnNhd ℚ_[p] (padicLNumeratorUnitPadic p hp2 g χ)
      (Metric.closedBall (0 : ℚ_[p]) 1) := by
  intro s₀ hs₀
  have h1s₀ : (1 - s₀ : ℚ_[p]) ∈ Metric.closedBall (0 : ℚ_[p]) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hs₀ ⊢
    calc
      ‖(1 - s₀ : ℚ_[p])‖ = ‖(1 : ℚ_[p]) + (-s₀)‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖(1 : ℚ_[p])‖ ‖-s₀‖ := IsUltrametricDist.norm_add_le_max 1 (-s₀)
      _ ≤ 1 := max_le (by simp) (by simpa [norm_neg] using hs₀)
  have hsub : AnalyticAt ℚ_[p] (fun s : ℚ_[p] ↦ 1 - s) s₀ :=
    analyticAt_const.sub analyticAt_id
  let algCLM : ℚ_[p] →L[ℚ_[p]] K :=
    (Algebra.linearMap ℚ_[p] K).mkContinuous 1 fun x ↦ by
      simp [norm_algebraMap']
  refine AnalyticAt.neg ?_
  have hsum_fn :
      (∑ u₀ : (ZMod (p ^ m))ˣ, fun s : ℚ_[p] ↦
        χ u₀ * algebraMap ℚ_[p] K ((numeratorResidueSeries p hp2 g m u₀).evalAt (1 - s))) =
      fun s ↦ ∑ u₀ : (ZMod (p ^ m))ˣ,
        χ u₀ * algebraMap ℚ_[p] K ((numeratorResidueSeries p hp2 g m u₀).evalAt (1 - s)) := by
    ext s
    rw [Finset.sum_apply]
  rw [← hsum_fn]
  refine Finset.analyticAt_sum Finset.univ fun u₀ _ ↦ ?_
  refine analyticAt_const.mul ?_
  have hser := analyticOnNhd_evalAt_of_isRestricted
    (isRestricted_numeratorResidueSeries hp2 g m u₀) (1 - s₀) h1s₀
  exact (algCLM.analyticAt _).comp (hser.comp hsub)

/-- Analyticity of the Mellin denominator $s \mapsto 1 - \psi_{\chi, s}(g)$ on the closed unit
disc $\mathbb{Z}_p \subset \mathbb{Q}_p$. -/
theorem analyticOnNhd_padicLDenominatorUnitPadic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (g : ℤ_[p]ˣ) {m : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) :
    AnalyticOnNhd ℚ_[p] (padicLDenominatorUnitPadic p g χ)
      (Metric.closedBall (0 : ℚ_[p]) 1) := by
  intro s₀ hs₀
  have h1s₀ : (1 - s₀ : ℚ_[p]) ∈ Metric.closedBall (0 : ℚ_[p]) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hs₀ ⊢
    calc
      ‖(1 - s₀ : ℚ_[p])‖ = ‖(1 : ℚ_[p]) + (-s₀)‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖(1 : ℚ_[p])‖ ‖-s₀‖ := IsUltrametricDist.norm_add_le_max 1 (-s₀)
      _ ≤ 1 := max_le (by simp) (by simpa [norm_neg] using hs₀)
  have hsub : AnalyticAt ℚ_[p] (fun s : ℚ_[p] ↦ 1 - s) s₀ :=
    analyticAt_const.sub analyticAt_id
  refine analyticAt_const.sub (analyticAt_const.mul ?_)
  exact (analyticOnNhd_principalPowPadic hp2 g (1 - s₀) h1s₀).comp hsub

/-- Identification of `padicLNumeratorUnitPadic` with $-\psi_{\chi, s}(\lambda_g)$ on
$\mathbb{Z}_p$. -/
theorem padicLNumeratorUnitPadic_coe {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (g : ℤ_[p]ˣ)
    {m : ℕ} {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) :
    padicLNumeratorUnitPadic p hp2 g χ (s : ℚ_[p]) =
      -((weightCharacter p hp2 χ s).extendedCharacterRingHom
        (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
        (AbstractMeasure.kubotaLeopoldtNumerator g)) := by
  dsimp only [padicLNumeratorUnitPadic]
  congr 1
  have h1s : (1 - (s : ℚ_[p]) : ℚ_[p]) = ((1 - s : ℤ_[p]) : ℚ_[p]) := by push_cast; rfl
  rw [h1s]
  let νQ : D(ℤ_[p]ˣ, ℚ_[p]) :=
    AbstractMeasure.extendCoefficients
      PadicInt.Coe.ringHom PadicInt.norm_coe_ringHom_le_one
      (AbstractMeasure.kubotaLeopoldtNumerator g)
  let νK : D(ℤ_[p]ˣ, K) :=
    AbstractMeasure.extendCoefficients
      (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
      (AbstractMeasure.kubotaLeopoldtNumerator g)
  let fQ (u₀ : (ZMod (p ^ m))ˣ) : C(ℤ_[p]ˣ, ℚ_[p]) :=
    residueIndicator p m u₀ * principalPowUnitCont p hp2 (1 - s)
  have hcomm (u₀ : (ZMod (p ^ m))ˣ) :
      algebraMap ℚ_[p] K (νQ (fQ u₀)) =
        νK ((⟨algebraMap ℚ_[p] K, continuous_algebraMap ℚ_[p] K⟩ : C(ℚ_[p], K)).comp (fQ u₀)) := by
    let jZ : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
    let hjZ_cont : Continuous jZ := continuous_subtype_val
    have hfQ_int : ∃ hZ : C(ℤ_[p]ˣ, ℤ_[p]),
        fQ u₀ = (⟨jZ, hjZ_cont⟩ : C(ℤ_[p], ℚ_[p])).comp hZ := by
      have hnorm : ∀ u : ℤ_[p]ˣ, ‖(fQ u₀) u‖ ≤ 1 := by
        intro u
        dsimp only [fQ, residueIndicator, principalPowUnitCont]
        rw [ContinuousMap.mul_apply, fiberIndicator_apply, ContinuousMap.coe_mk,
          ContinuousMap.coe_mk]
        split_ifs
        · rw [one_mul, norm_principalPow_eq_one hp2 (K := ℚ_[p]) u (1 - s)]
        · rw [zero_mul, norm_zero]
          exact zero_le_one
      refine ⟨⟨fun u ↦ ⟨(fQ u₀) u, hnorm u⟩, (fQ u₀).continuous.subtype_mk hnorm⟩, ?_⟩
      ext u
      rfl
    obtain ⟨hZ, hhZ⟩ := hfQ_int
    have hcomp_K :
        ((⟨algebraMap ℚ_[p] K, continuous_algebraMap ℚ_[p] K⟩ : C(ℚ_[p], K)).comp (fQ u₀)) =
        (⟨TauCeti.padicIntAlgebraMap p K, TauCeti.continuous_padicIntAlgebraMap⟩ :
          C(ℤ_[p], K)).comp hZ := by
      ext u
      rw [hhZ, ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply]
      change algebraMap ℚ_[p] K (PadicInt.Coe.ringHom (hZ u)) =
        TauCeti.padicIntAlgebraMap p K (hZ u)
      rw [TauCeti.padicIntAlgebraMap_apply, PadicInt.Coe.ringHom_apply]
    rw [hhZ, AbstractMeasure.extendCoefficients_apply_comp,
      ← hhZ, hcomp_K, AbstractMeasure.extendCoefficients_apply_comp]
    change algebraMap ℚ_[p] K (PadicInt.Coe.ringHom _) = TauCeti.padicIntAlgebraMap p K _
    rw [TauCeti.padicIntAlgebraMap_apply, PadicInt.Coe.ringHom_apply]
  simp_rw [evalAt_numeratorResidueSeries hp2 g m _ (1 - s)]
  dsimp only [fQ, νQ] at hcomm
  simp_rw [hcomm]
  rw [ContinuousMonoidHom.extendedCharacterRingHom_apply]
  change ∑ u₀ : (ZMod (p ^ m))ˣ, χ u₀ * νK _ = νK (weightCharacter p hp2 χ s : C(ℤ_[p]ˣ, K))
  simp_rw [← smul_eq_mul, ← map_smul]
  rw [← map_sum]
  congr 1
  ext u
  rw [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_ofClass, weightCharacter_apply,
    liftDirichletChar_apply]
  have hterm (u₀ : (ZMod (p ^ m))ˣ) :
      ((χ u₀ • ((⟨algebraMap ℚ_[p] K, continuous_algebraMap ℚ_[p] K⟩ : C(ℚ_[p], K)).comp
        (fQ u₀))) u) =
      if PadicInt.unitsToZModPow m u = u₀ then
        χ u₀ * principalPow p (K := K) u (1 - s)
      else 0 := by
    rw [ContinuousMap.smul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul]
    dsimp only [fQ, residueIndicator, principalPowUnitCont]
    rw [ContinuousMap.mul_apply, fiberIndicator_apply, ContinuousMap.coe_mk, ContinuousMap.coe_mk]
    by_cases hmod : PadicInt.unitsToZModPow m u = u₀
    · simp only [hmod, ↓reduceIte, one_mul, principalPow_eq_principalPowPadic,
        principalPowPadic_def, Algebra.algebraMap_self, RingHom.id_apply]
    · simp [hmod]
  dsimp only [fQ] at hterm
  have hsum :
      (∑ c : (ZMod (p ^ m))ˣ,
        (χ c • ((⟨algebraMap ℚ_[p] K, continuous_algebraMap ℚ_[p] K⟩ : C(ℚ_[p], K)).comp
          (residueIndicator p m c • principalPowUnitCont p hp2 (1 - s)))) u) =
      ∑ c : (ZMod (p ^ m))ˣ,
        if PadicInt.unitsToZModPow m u = c then
          χ c * principalPow p (K := K) u (1 - s)
        else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simpa only [smul_eq_mul] using hterm c
  rw [hsum, Finset.sum_eq_single (PadicInt.unitsToZModPow m u)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Identification of `padicLDenominatorUnitPadic` with $1 - \psi_{\chi, s}(g)$ on
$\mathbb{Z}_p$. -/
theorem padicLDenominatorUnitPadic_coe {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (g : ℤ_[p]ˣ)
    {m : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) :
    padicLDenominatorUnitPadic p g χ (s : ℚ_[p]) =
      1 - weightCharacter p hp2 χ s g := by
  have h1s : (1 - (s : ℚ_[p]) : ℚ_[p]) = ((1 - s : ℤ_[p]) : ℚ_[p]) := by push_cast; rfl
  rw [padicLDenominatorUnitPadic, weightCharacter_apply, principalPow_eq_principalPowPadic, h1s]

end ResiduePowerSeries

/-! ### 2. Analyticity on $\mathbb{Z}_p \setminus \{1\}$ and for $\chi \neq \mathbf{1}$ -/

section Analyticity

private lemma closedBall_zero_one_mem_nhds {p : ℕ} [Fact p.Prime] {s₀ : ℚ_[p]}
    (hs₀ : s₀ ∈ Metric.closedBall (0 : ℚ_[p]) 1) :
    Metric.closedBall (0 : ℚ_[p]) 1 ∈ 𝓝 s₀ := by
  refine Filter.mem_of_superset (Metric.ball_mem_nhds s₀ zero_lt_one) fun s hs ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hs
  rw [Metric.mem_closedBall, dist_zero_right] at hs₀ ⊢
  calc
    ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
    _ ≤ max ‖s - s₀‖ ‖s₀‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le hs.le hs₀

private lemma padicLDenominatorUnitPadic_oneAddP_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) {s : ℤ_[p]} (hs1 : s ≠ 1) :
    padicLDenominatorUnitPadic p (AbstractMeasure.oneAddPUnit p) χ (s : ℚ_[p]) ≠ 0 := by
  intro h0
  rw [padicLDenominatorUnitPadic_coe hp2] at h0
  have h1 : weightCharacter p hp2 χ s (AbstractMeasure.oneAddPUnit p) = 1 :=
    (sub_eq_zero.mp h0).symm
  have hc_mem : AbstractMeasure.oneAddPUnit p ∈ TauCeti.unitsPrincipal p 1 := by
    rw [TauCeti.mem_unitsPrincipal_iff_norm]
    have hval : ((AbstractMeasure.oneAddPUnit p : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (p : ℤ_[p]) := by
      rw [AbstractMeasure.val_oneAddPUnit]
      ring
    rw [hval]
    simp
  have hc_prin : principalUnit p (AbstractMeasure.oneAddPUnit p) = AbstractMeasure.oneAddPUnit p :=
    principalUnit_of_mem_unitsPrincipal_one hc_mem
  have hc_ord : (PadicInt.unitsToZModPow m (AbstractMeasure.oneAddPUnit p)) ^ (p ^ m) = 1 := by
    have hpow_mem : (AbstractMeasure.oneAddPUnit p) ^ (p ^ m) ∈ TauCeti.unitsPrincipal p m :=
      TauCeti.unitsPrincipal_antitone p (by omega : m ≤ 1 + m)
        (TauCeti.pow_pow_mem_unitsPrincipal (p := p) zero_lt_one hc_mem m)
    rw [← map_pow, TauCeti.unitsToZModPow_eq_one_iff]
    exact hpow_mem
  rw [weightCharacter_apply] at h1
  have hpow1 := congrArg (fun x : K ↦ x ^ (p ^ m)) h1
  rw [mul_pow, one_pow] at hpow1
  have hchi_pow : (liftDirichletChar χ (AbstractMeasure.oneAddPUnit p)) ^ (p ^ m) = 1 := by
    rw [liftDirichletChar_apply, ← map_pow, ← Units.val_pow_eq_pow_val, hc_ord,
      Units.val_one, map_one]
  rw [hchi_pow, one_mul] at hpow1
  have hpow2 : (principalPow p (K := K) (AbstractMeasure.oneAddPUnit p) (1 - s)) ^ (p ^ m) =
      principalPow p (K := K) (AbstractMeasure.oneAddPUnit p) ((p ^ m : ℕ) * (1 - s)) := by
    induction p ^ m with
    | zero => simp [principalPow_zero]
    | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, principalPow_add hp2]
  rw [hpow2] at hpow1
  have hnorm0 : ‖principalPow p (K := K) (AbstractMeasure.oneAddPUnit p)
      ((p ^ m : ℕ) * (1 - s)) - 1‖ = 0 := by
    rw [hpow1, sub_self, norm_zero]
  have hp_val : ((AbstractMeasure.oneAddPUnit p : ℤ_[p]ˣ) : ℚ_[p]) - 1 = (p : ℚ_[p]) := by
    rw [AbstractMeasure.val_oneAddPUnit]
    push_cast
    ring
  rw [norm_principalPow_sub_one_eq hp2, hc_prin, hp_val, PadicInt.coe_mul,
    PadicInt.coe_natCast, norm_mul] at hnorm0
  have hp_ne : ‖(p : ℚ_[p])‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hpm_ne : ‖((p ^ m : ℕ) : ℚ_[p])‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero m (Fact.out : p.Prime).ne_zero))
  have h1s_norm : ‖((1 - s : ℤ_[p]) : ℚ_[p])‖ = 0 := by
    rcases mul_eq_zero.mp hnorm0 with h1' | h23
    · exact absurd h1' hp_ne
    · rcases mul_eq_zero.mp h23 with h2' | h3'
      · exact absurd h2' hpm_ne
      · exact h3'
  have h1s0 : (1 - s : ℤ_[p]) = 0 := PadicInt.coe_eq_zero.mp (norm_eq_zero.mp h1s_norm)
  exact hs1 (sub_eq_zero.mp h1s0).symm

/-- Analyticity of $s \mapsto L_p(s, \chi)$ on $\mathbb{Z}_p \setminus \{1\}$ for every
Dirichlet character $\chi$ modulo $p^m$. -/
theorem analyticOnNhd_padicLFunctionPadic_one_compl {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℕ} {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) :
    AnalyticOnNhd ℚ_[p] (padicLFunctionPadic p hp2 χ)
      (Metric.closedBall (0 : ℚ_[p]) 1 \ {1}) := by
  rintro s₀ ⟨hs₀, hs₀_ne1⟩
  let g := AbstractMeasure.oneAddPUnit p
  have hs₀_int : (⟨s₀, by simpa using hs₀⟩ : ℤ_[p]) ≠ 1 := by
    intro h1
    apply hs₀_ne1
    simpa using congrArg (fun x : ℤ_[p] ↦ (x : ℚ_[p])) h1
  have hdenom_ne := padicLDenominatorUnitPadic_oneAddP_ne_zero hp2 χ hs₀_int
  have hdiv_an : AnalyticAt ℚ_[p]
      (fun s ↦ padicLNumeratorUnitPadic p hp2 g χ s / padicLDenominatorUnitPadic p g χ s)
      s₀ :=
    (analyticOnNhd_padicLNumeratorUnitPadic hp2 g χ s₀ hs₀).div
      (analyticOnNhd_padicLDenominatorUnitPadic hp2 g χ s₀ hs₀) hdenom_ne
  refine hdiv_an.congr ?_
  filter_upwards [closedBall_zero_one_mem_nhds hs₀,
    (analyticOnNhd_padicLDenominatorUnitPadic hp2 g χ s₀ hs₀).continuousAt.eventually_ne
      hdenom_ne] with s hs_ball hs_denom
  have hs_norm : ‖s‖ ≤ 1 := by simpa using hs_ball
  let sInt : ℤ_[p] := ⟨s, hs_norm⟩
  have hs_coe : (sInt : ℚ_[p]) = s := rfl
  have hsInt_ne1 : ¬ (χ = 1 ∧ sInt = 1) := by
    rintro ⟨rfl, hs1⟩
    apply hs_denom
    rw [← hs_coe, hs1, padicLDenominatorUnitPadic_coe hp2, weightCharacter_apply, sub_self,
      principalPow_zero, mul_one, liftDirichletChar_one, sub_self]
  have h1s_ne : 1 - weightCharacter p hp2 χ sInt g ≠ 0 := by
    rwa [← padicLDenominatorUnitPadic_coe hp2, hs_coe]
  rw [← hs_coe, padicLFunctionPadic_coe, padicLNumeratorUnitPadic_coe,
    padicLDenominatorUnitPadic_coe hp2,
    ← one_sub_weightCharacter_unit_mul_padicLFunction hp2 χ sInt hsInt_ne1 g]
  exact mul_div_cancel_left₀ _ h1s_ne

private lemma exists_witness_unit_of_ne_one {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K : Type*} [NormedField K]
    {χ : DirichletCharacter K (p ^ m)} (hχ : χ ≠ 1) :
    ∃ g : ℤ_[p]ˣ, liftDirichletChar χ g ≠ 1 := by
  by_contra hall
  push Not at hall
  apply hχ
  rw [← liftDirichletChar_eq_one_iff]
  ext u
  exact hall u

/-- For every nontrivial Dirichlet character $\chi \neq \mathbf{1}$ modulo $p^m$ ($m \ge 0$),
$s \mapsto L_p(s, \chi)$ is analytic on all of $\mathbb{Z}_p$. -/
theorem analyticOnNhd_padicLFunctionPadic_of_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℕ} {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    {χ : DirichletCharacter K (p ^ m)} (hχ : χ ≠ 1) :
    AnalyticOnNhd ℚ_[p] (padicLFunctionPadic p hp2 χ) (Metric.closedBall (0 : ℚ_[p]) 1) := by
  intro s₀ hs₀
  by_cases hs₀_one : s₀ = 1
  · subst hs₀_one
    obtain ⟨g, hg⟩ := exists_witness_unit_of_ne_one hχ
    have hdenom_ne : padicLDenominatorUnitPadic p g χ 1 ≠ 0 := by
      have h1 : (1 : ℚ_[p]) = ((1 : ℤ_[p]) : ℚ_[p]) := rfl
      rw [h1, padicLDenominatorUnitPadic_coe hp2, weightCharacter_apply, sub_self,
        principalPow_zero, mul_one]
      exact sub_ne_zero.mpr hg.symm
    have hdiv_an : AnalyticAt ℚ_[p]
        (fun s ↦ padicLNumeratorUnitPadic p hp2 g χ s / padicLDenominatorUnitPadic p g χ s)
        1 :=
      (analyticOnNhd_padicLNumeratorUnitPadic hp2 g χ 1 hs₀).div
        (analyticOnNhd_padicLDenominatorUnitPadic hp2 g χ 1 hs₀) hdenom_ne
    refine hdiv_an.congr ?_
    filter_upwards [closedBall_zero_one_mem_nhds hs₀,
      (analyticOnNhd_padicLDenominatorUnitPadic hp2 g χ 1 hs₀).continuousAt.eventually_ne
        hdenom_ne] with s hs_ball hs_denom
    have hs_norm : ‖s‖ ≤ 1 := by simpa using hs_ball
    let sInt : ℤ_[p] := ⟨s, hs_norm⟩
    have hs_coe : (sInt : ℚ_[p]) = s := rfl
    have h1s_ne : 1 - weightCharacter p hp2 χ sInt g ≠ 0 := by
      rwa [← padicLDenominatorUnitPadic_coe hp2, hs_coe]
    rw [← hs_coe, padicLFunctionPadic_coe, padicLNumeratorUnitPadic_coe,
      padicLDenominatorUnitPadic_coe hp2,
      ← one_sub_weightCharacter_unit_mul_padicLFunction hp2 χ sInt (fun h ↦ hχ h.1) g]
    exact mul_div_cancel_left₀ _ h1s_ne
  · exact analyticOnNhd_padicLFunctionPadic_one_compl hp2 χ s₀ ⟨hs₀, hs₀_one⟩

/-- Vanishing for odd Dirichlet characters: if $\chi(-1) = -1$ ($p > 2$, $m \ge 0$), then
$L_p(s, \chi) = 0$ identically for all $s \in \mathbb{Z}_p$. -/
theorem padicLFunction_eq_zero_of_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (hodd : χ (-1) = -1) (s : ℤ_[p]) :
    padicLFunction p hp2 χ s = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hχ_ne : χ ≠ 1 := by
    intro h1
    rw [h1, MulChar.one_apply isUnit_one.neg] at hodd
    have h2 : (2 : K) = 0 := by linear_combination hodd
    exact two_ne_zero h2
  have hcont : Continuous (padicLFunction p hp2 χ) := by
    have hcont_on := (analyticOnNhd_padicLFunctionPadic_of_ne_one hp2 hχ_ne).continuousOn
    have hcomp : Continuous (fun t : ℤ_[p] ↦ padicLFunctionPadic p hp2 χ (t : ℚ_[p])) :=
      hcont_on.comp_continuous continuous_subtype_val fun t ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact PadicInt.norm_le_one t
    simpa only [padicLFunctionPadic_coe] using hcomp
  let u2 : ℤ_[p]ˣ := PadicInt.intUnit (two_not_dvd hp2)
  let w : ℤ_[p] := (1 - s) * ((u2⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  let kSeq : ℕ → ℕ := fun n ↦ 2 * (w.appr n + p ^ n)
  have htend_val :
      Tendsto (fun n : ℕ ↦ padicLFunction p hp2 χ (1 - (kSeq n : ℤ_[p]))) atTop
        (𝓝 (padicLFunction p hp2 χ s)) := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 - (kSeq n : ℤ_[p]))) atTop (𝓝 s) := by
      have happr : Tendsto (fun n : ℕ ↦ (w.appr n : ℤ_[p])) atTop (𝓝 w) :=
        PadicInt.tendsto_appr w
      have hpn : Tendsto (fun n : ℕ ↦ ((p : ℤ_[p]) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.norm_p_lt_one)
      have h2w : (2 : ℤ_[p]) * w = 1 - s := by
        dsimp only [w]
        have h2_eq : (2 : ℤ_[p]) = (u2 : ℤ_[p]) := by
          dsimp only [u2]
          rw [PadicInt.val_intUnit]
          rfl
        rw [h2_eq, ← mul_assoc, mul_comm (u2 : ℤ_[p]) (1 - s), mul_assoc, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, mul_one]
      have hlim_k : Tendsto (fun n : ℕ ↦ (kSeq n : ℤ_[p])) atTop (𝓝 (1 - s)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (2 : ℤ_[p]) * ((w.appr n : ℤ_[p]) + (p : ℤ_[p]) ^ n))
            atTop (𝓝 ((2 : ℤ_[p]) * (w + 0))) :=
          tendsto_const_nhds.mul (happr.add hpn)
        rw [add_zero, h2w] at h1
        refine h1.congr fun n ↦ ?_
        dsimp only [kSeq]
        push_cast
        rfl
      have hsub := tendsto_const_nhds (x := (1 : ℤ_[p])).sub hlim_k
      rwa [sub_sub_cancel] at hsub
    exact (hcont.tendsto s).comp hlim
  have htend_zero :
      Tendsto (fun n : ℕ ↦ padicLFunction p hp2 χ (1 - (kSeq n : ℤ_[p]))) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : K))).congr fun n ↦ ?_
    symm
    have hk : 1 ≤ kSeq n := by
      dsimp only [kSeq]
      have hp_pos : 1 ≤ p ^ n := Nat.one_le_pow n p (Fact.out : p.Prime).pos
      omega
    have heven : Even (kSeq n) := ⟨w.appr n + p ^ n, by dsimp only [kSeq]; ring⟩
    let η : DirichletCharacter K (p ^ max m 1) := teichmullerTwist p hp2 χ (kSeq n)
    have hη_odd : η (-1) = -(-1 : K) ^ (kSeq n) := by
      dsimp only [η]
      rw [teichmullerTwist_def]
      change (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (Nat.le_max_left m 1)) χ *
          (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (Nat.le_max_right m 1))
            (teichmullerCharLevelOne p hp2 K))⁻¹ ^ (kSeq n))
          (((-1 : (ZMod (p ^ max m 1))ˣ) : ZMod (p ^ max m 1))) = -(-1 : K) ^ (kSeq n)
      rw [MulChar.mul_apply, MulChar.pow_apply' _ (by omega), MulChar.inv_apply,
        Ring.inverse_unit, inv_neg, inv_one,
        DirichletCharacter.changeLevel_eq_cast_of_dvd (χ := χ)
          (Nat.pow_dvd_pow p (Nat.le_max_left m 1)) (-1 : (ZMod (p ^ max m 1))ˣ),
        DirichletCharacter.changeLevel_eq_cast_of_dvd (χ := teichmullerCharLevelOne p hp2 K)
          (Nat.pow_dvd_pow p (Nat.le_max_right m 1)) (-1 : (ZMod (p ^ max m 1))ˣ),
        Units.val_neg, Units.val_one,
        ZMod.cast_neg (Nat.pow_dvd_pow p (Nat.le_max_left m 1)),
        ZMod.cast_one (Nat.pow_dvd_pow p (Nat.le_max_left m 1)),
        ZMod.cast_neg (Nat.pow_dvd_pow p (Nat.le_max_right m 1)),
        ZMod.cast_one (Nat.pow_dvd_pow p (Nat.le_max_right m 1)),
        teichmullerCharLevelOne_neg_one, hodd, heven.neg_one_pow]
      ring
    have hpm_ne1 : p ^ max m 1 ≠ 1 :=
      (Nat.one_lt_pow (by omega : max m 1 ≠ 0) (Fact.out : p.Prime).one_lt).ne'
    have hgb0 : η.generalizedBernoulli (kSeq n) = 0 :=
      DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg
        (Or.inr hpm_ne1) hη_odd
    rw [padicLFunction_one_sub_nat_level hp2 χ hk]
    change -(η.generalizedBernoulli (kSeq n)) / (kSeq n : K) = 0
    rw [hgb0, neg_zero, zero_div]
  exact tendsto_nhds_unique htend_val htend_zero

end Analyticity

/-! ### 3. Simple pole at $s = 1$ for the trivial character $\chi = \mathbf{1}$ -/

section SimplePoleAtOne

private lemma padicLogOneAdd_oneAddP_pow_sub_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    Padic.padicLogOneAdd (((1 + (p : ℚ_[p])) ^ n) - 1) =
      (n : ℚ_[p]) * Padic.padicLogOneAdd (p : ℚ_[p]) := by
  have hp_conv : Padic.IsLogExpConvergent (p : ℚ_[p]) :=
    Padic.isLogExpConvergent_of_norm_le_inv hp2 (by simp)
  induction n with
  | zero => simp [Padic.padicLogOneAdd_zero]
  | succ n ih =>
    have hn_conv : Padic.IsLogExpConvergent (((1 + (p : ℚ_[p])) ^ n) - 1) := by
      refine Padic.isLogExpConvergent_of_norm_le_inv hp2 ?_
      have h1p_mem : AbstractMeasure.oneAddPUnit p ∈ TauCeti.unitsPrincipal p 1 := by
        rw [TauCeti.mem_unitsPrincipal_iff_norm]
        have hval : ((AbstractMeasure.oneAddPUnit p : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (p : ℤ_[p]) := by
          rw [AbstractMeasure.val_oneAddPUnit]
          ring
        rw [hval]
        simp
      have hpow_mem : (AbstractMeasure.oneAddPUnit p) ^ n ∈ TauCeti.unitsPrincipal p 1 :=
        (TauCeti.unitsPrincipal p 1).pow_mem h1p_mem n
      rw [TauCeti.mem_unitsPrincipal_iff_norm] at hpow_mem
      have hval : (((((AbstractMeasure.oneAddPUnit p) ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1 : ℤ_[p]) :
          ℚ_[p]) = ((1 + (p : ℚ_[p])) ^ n) - 1 := by
        rw [PadicInt.coe_sub, PadicInt.coe_one, Units.val_pow_eq_pow_val, PadicInt.coe_pow,
          AbstractMeasure.val_oneAddPUnit]
        push_cast
        rfl
      rw [← hval, ← PadicInt.norm_def]
      simpa using hpow_mem
    have hsplit : ((1 + (p : ℚ_[p])) ^ (n + 1)) - 1 =
        (((1 + (p : ℚ_[p])) ^ n) - 1) + (p : ℚ_[p]) +
          (((1 + (p : ℚ_[p])) ^ n) - 1) * (p : ℚ_[p]) := by
      rw [pow_succ]
      ring
    rw [hsplit, Padic.padicLogOneAdd_add_mul hn_conv hp_conv, ih, Nat.cast_succ]
    ring

private lemma padicLNumeratorUnitPadic_one_at_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] :
    padicLNumeratorUnitPadic p hp2 (AbstractMeasure.oneAddPUnit p)
        (1 : DirichletCharacter K (p ^ m)) 1 =
      (1 - (p : K)⁻¹) * algebraMap ℚ_[p] K (Padic.padicLogOneAdd (p : ℚ_[p])) := by
  have h1 : (1 : ℚ_[p]) = ((1 : ℤ_[p]) : ℚ_[p]) := rfl
  rw [h1, padicLNumeratorUnitPadic_coe]
  have hw1 : weightCharacter p hp2 (1 : DirichletCharacter K (p ^ m)) 1 = 1 := by
    rw [weightCharacter_eq_one_iff]
    exact ⟨rfl, rfl⟩
  rw [hw1, ContinuousMonoidHom.extendedCharacterRingHom_apply]
  have hone_comp : ((1 : ℤ_[p]ˣ →ₜ* K) : C(ℤ_[p]ˣ, K)) =
      (⟨TauCeti.padicIntAlgebraMap p K, TauCeti.continuous_padicIntAlgebraMap⟩ :
        C(ℤ_[p], K)).comp (1 : C(ℤ_[p]ˣ, ℤ_[p])) := by
    ext u
    simp
  rw [hone_comp, AbstractMeasure.extendCoefficients_apply_comp,
    TauCeti.padicIntAlgebraMap_apply,
    AbstractMeasure.kubotaLeopoldtNumerator_one_eq hp2 (AbstractMeasure.oneAddPUnit p)]
  have hval : (((AbstractMeasure.oneAddPUnit p : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) - 1 =
      ((1 + (p : ℚ_[p])) ^ (p - 1)) - 1 := by
    rw [AbstractMeasure.val_oneAddPUnit]
    push_cast
    rfl
  rw [hval, padicLogOneAdd_oneAddP_pow_sub_one hp2 (p - 1)]
  have hp1_ne : (p : ℚ_[p]) - 1 ≠ 0 := by
    intro h0
    have hp1 : (p : ℚ_[p]) = 1 := sub_eq_zero.mp h0
    have hp_nat : p = 1 := Nat.cast_injective hp1
    exact (Fact.out : p.Prime).one_lt.ne' hp_nat
  have hp1_cast : ((p - 1 : ℕ) : ℚ_[p]) = (p : ℚ_[p]) - 1 := by
    rw [Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  have hsimp_q :
      -(1 - (p : ℚ_[p])⁻¹) * ((p : ℚ_[p]) - 1)⁻¹ *
          (((p - 1 : ℕ) : ℚ_[p]) * Padic.padicLogOneAdd (p : ℚ_[p])) =
        -((1 - (p : ℚ_[p])⁻¹) * Padic.padicLogOneAdd (p : ℚ_[p])) := by
    rw [hp1_cast]
    field_simp [hp1_ne]
  rw [hsimp_q, map_neg, neg_neg, map_mul, map_sub, map_one, map_inv₀, map_natCast]

private lemma hasDerivAt_padicLDenominatorUnitPadic_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] :
    HasDerivAt
      (padicLDenominatorUnitPadic p (AbstractMeasure.oneAddPUnit p)
        (1 : DirichletCharacter K (p ^ m)))
      (algebraMap ℚ_[p] K (Padic.padicLogOneAdd (p : ℚ_[p]))) 1 := by
  have h1p_mem : AbstractMeasure.oneAddPUnit p ∈ TauCeti.unitsPrincipal p 1 := by
    rw [TauCeti.mem_unitsPrincipal_iff_norm]
    have hval : ((AbstractMeasure.oneAddPUnit p : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (p : ℤ_[p]) := by
      rw [AbstractMeasure.val_oneAddPUnit]
      ring
    rw [hval]
    simp
  have hprin : principalUnit p (AbstractMeasure.oneAddPUnit p) = AbstractMeasure.oneAddPUnit p :=
    principalUnit_of_mem_unitsPrincipal_one h1p_mem
  have hval_q : (((AbstractMeasure.oneAddPUnit p : ℤ_[p]ˣ) : ℚ_[p]) - 1) = (p : ℚ_[p]) := by
    rw [AbstractMeasure.val_oneAddPUnit]
    push_cast
    ring
  have heq :
      padicLDenominatorUnitPadic p (AbstractMeasure.oneAddPUnit p)
        (1 : DirichletCharacter K (p ^ m)) =
      fun s : ℚ_[p] ↦
        1 - algebraMap ℚ_[p] K ((Padic.oneAddPowSeries (p : ℚ_[p])).evalAt (1 - s)) := by
    ext s
    rw [padicLDenominatorUnitPadic, liftDirichletChar_one, one_mul, principalPowPadic_def, hprin,
      hval_q]
  rw [heq]
  have hp_conv : Padic.IsLogExpConvergent (p : ℚ_[p]) :=
    Padic.isLogExpConvergent_of_norm_le_inv hp2 (by simp)
  let F : PowerSeries ℚ_[p] := Padic.oneAddPowSeries (p : ℚ_[p])
  have hF_res : F.IsRestricted 1 := Padic.isRestricted_one_oneAddPowSeries hp_conv
  let P : FormalMultilinearSeries ℚ_[p] ℚ_[p] ℚ_[p] :=
    FormalMultilinearSeries.ofScalars ℚ_[p] fun k ↦ PowerSeries.coeff k F
  have hball : HasFPowerSeriesOnBall (fun x : ℚ_[p] ↦ F.evalAt x) P 0 1 := by
    refine ⟨?_, zero_lt_one, ?_⟩
    · refine P.le_radius_of_tendsto (r := 1) (l := 0) ?_
      have htaylor : (PowerSeries.taylor (0 : ℚ_[p]) F).IsRestricted 1 := hF_res.taylor (by simp)
      have htend := htaylor.tendsto_smul_pow (b := (1 : ℚ_[p])) (by simp)
      rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero] at htend
      refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) htend
      have hpi : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[p] k ℚ_[p]‖ ≤ 1 := by
        refine (ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[p] k ℚ_[p]).opNorm_le_bound
          (zero_le_one : (0 : ℝ) ≤ 1) fun v ↦ ?_
        rw [ContinuousMultilinearMap.mkPiAlgebraFin_apply, one_mul]
        have hprod : ‖∏ i : Fin k, v i‖ = ∏ i : Fin k, ‖v i‖ := by
          induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.prod_insert ha, norm_mul, ih]
        rw [← hprod]
        exact le_of_eq (congrArg norm List.prod_ofFn)
      have hnormP : ‖P k‖ ≤ ‖PowerSeries.coeff k F‖ := by
        dsimp only [P, FormalMultilinearSeries.ofScalars]
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) hpi
      simpa [PowerSeries.coeff_taylor] using hnormP
    · intro y hy
      have hy' : ‖y‖ ≤ 1 := by
        have h1 : ENNReal.ofReal ‖y‖ ≤ 1 :=
          (ofReal_norm y).trans_le (by simpa using (Metric.mem_eball.mp hy).le)
        exact ENNReal.ofReal_le_one.mp h1
      simpa [P, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
        mul_comm] using hF_res.hasSum_evalAt hy'
  have hderiv0 : HasDerivAt (fun x : ℚ_[p] ↦ F.evalAt x) (Padic.padicLogOneAdd (p : ℚ_[p])) 0 := by
    have hd := hball.hasFPowerSeriesAt.hasDerivAt
    have hp1 : P 1 (fun _ : Fin 1 ↦ (1 : ℚ_[p])) = Padic.padicLogOneAdd (p : ℚ_[p]) := by
      dsimp only [P, F]
      rw [FormalMultilinearSeries.ofScalars_apply_eq, Padic.coeff_one_oneAddPowSeries]
      simp
    rwa [hp1] at hd
  have hsub : HasDerivAt (fun s : ℚ_[p] ↦ (1 : ℚ_[p]) - s) (0 - 1) 1 :=
    (hasDerivAt_const (1 : ℚ_[p]) (1 : ℚ_[p])).sub (hasDerivAt_id (1 : ℚ_[p]))
  rw [zero_sub] at hsub
  have hderiv0' : HasDerivAt (fun x : ℚ_[p] ↦ F.evalAt x)
      (Padic.padicLogOneAdd (p : ℚ_[p])) ((1 : ℚ_[p]) - 1) := by
    rwa [sub_self]
  have hcomp0 : HasDerivAt (fun s : ℚ_[p] ↦ F.evalAt (1 - s))
      (Padic.padicLogOneAdd (p : ℚ_[p]) * (-1)) 1 :=
    HasDerivAt.comp (1 : ℚ_[p]) hderiv0' hsub
  let L : ℚ_[p] →L[ℚ_[p]] K :=
    (Algebra.linearMap ℚ_[p] K).mkContinuous 1 fun x ↦ by
      simp [norm_algebraMap']
  have hL_fderiv : HasFDerivAt (fun s : ℚ_[p] ↦ L (F.evalAt (1 - s)))
      (L.comp (ContinuousLinearMap.toSpanSingleton ℚ_[p]
        (Padic.padicLogOneAdd (p : ℚ_[p]) * (-1)))) 1 :=
    L.hasFDerivAt.comp (1 : ℚ_[p]) hcomp0.hasFDerivAt
  have hL : HasDerivAt (fun s : ℚ_[p] ↦ L (F.evalAt (1 - s)))
      (L (Padic.padicLogOneAdd (p : ℚ_[p]) * (-1))) 1 := by
    have hd := hL_fderiv.hasDerivAt
    simpa using hd
  have hfin := (hasDerivAt_const (1 : ℚ_[p]) (1 : K)).sub hL
  have hval_deriv :
      (0 : K) - L (Padic.padicLogOneAdd (p : ℚ_[p]) * (-1)) =
        algebraMap ℚ_[p] K (Padic.padicLogOneAdd (p : ℚ_[p])) := by
    change 0 - algebraMap ℚ_[p] K (Padic.padicLogOneAdd (p : ℚ_[p]) * (-1)) = _
    rw [mul_neg_one, map_neg, zero_sub, neg_neg]
  rwa [hval_deriv] at hfin

private lemma exists_analytic_pole_factor_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] :
    ∃ H : ℚ_[p] → K, AnalyticAt ℚ_[p] H 1 ∧ H 1 = 1 - (p : K)⁻¹ ∧ H 1 ≠ 0 ∧
      ∀ᶠ s in 𝓝[≠] (1 : ℚ_[p]),
        padicLFunctionPadic p hp2 (1 : DirichletCharacter K (p ^ m)) s =
          (s - 1 : ℚ_[p]) ^ (-1 : ℤ) • H s := by
  let g := AbstractMeasure.oneAddPUnit p
  let χ : DirichletCharacter K (p ^ m) := 1
  let N := padicLNumeratorUnitPadic p hp2 g χ
  let D := padicLDenominatorUnitPadic p g χ
  let G := dslope D 1
  have hN_an : AnalyticAt ℚ_[p] N 1 :=
    analyticOnNhd_padicLNumeratorUnitPadic hp2 g χ 1 (by simp)
  have hD_an : AnalyticAt ℚ_[p] D 1 :=
    analyticOnNhd_padicLDenominatorUnitPadic hp2 g χ 1 (by simp)
  have hG_an : AnalyticAt ℚ_[p] G 1 := hD_an.dslope 1
  have hD_one : D 1 = 0 := by
    have h1 : (1 : ℚ_[p]) = ((1 : ℤ_[p]) : ℚ_[p]) := rfl
    dsimp only [D, χ]
    rw [h1, padicLDenominatorUnitPadic_coe hp2, weightCharacter_apply, sub_self,
      principalPow_zero, mul_one, liftDirichletChar_one, sub_self]
  have hG_one : G 1 = algebraMap ℚ_[p] K (Padic.padicLogOneAdd (p : ℚ_[p])) := by
    dsimp only [G, D, χ]
    rw [dslope_same, (hasDerivAt_padicLDenominatorUnitPadic_one hp2).deriv]
  have hlog_ne : algebraMap ℚ_[p] K (Padic.padicLogOneAdd (p : ℚ_[p])) ≠ 0 := by
    rw [map_ne_zero, ← norm_ne_zero_iff]
    have hp_conv : Padic.IsLogExpConvergent (p : ℚ_[p]) :=
      Padic.isLogExpConvergent_of_norm_le_inv hp2 (by simp)
    rw [Padic.norm_padicLogOneAdd_eq hp_conv, norm_ne_zero_iff]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hG_ne : G 1 ≠ 0 := by rwa [hG_one]
  let H : ℚ_[p] → K := fun s ↦ N s / G s
  have hH_an : AnalyticAt ℚ_[p] H 1 := hN_an.div hG_an hG_ne
  have hH_one : H 1 = 1 - (p : K)⁻¹ := by
    dsimp only [H, N, g, χ]
    rw [padicLNumeratorUnitPadic_one_at_one hp2, hG_one, mul_div_cancel_right₀ _ hlog_ne]
  have hH_ne : H 1 ≠ 0 := by
    rw [hH_one, sub_ne_zero]
    intro h1
    have hp_inv : (p : K) = 1 := inv_eq_one.mp h1.symm
    have hp_q : (p : ℚ_[p]) = 1 := (algebraMap ℚ_[p] K).injective (by simpa using hp_inv)
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.cast_injective hp_q)
  refine ⟨H, hH_an, hH_one, hH_ne, ?_⟩
  have hball_nhds : Metric.closedBall (0 : ℚ_[p]) 1 ∈ 𝓝[≠] (1 : ℚ_[p]) :=
    nhdsWithin_le_nhds (closedBall_zero_one_mem_nhds (by simp))
  filter_upwards [hball_nhds, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds
      (hG_an.continuousAt.eventually_ne hG_ne)] with s hs_ball hs_ne1 hsG_ne
  have hs_norm : ‖s‖ ≤ 1 := by simpa using hs_ball
  let sInt : ℤ_[p] := ⟨s, hs_norm⟩
  have hs_coe : (sInt : ℚ_[p]) = s := rfl
  have hsInt_ne1 : sInt ≠ 1 := by
    intro h1
    apply hs_ne1
    rw [← hs_coe, h1]
    rfl
  have hD_factor : D s = (s - 1 : ℚ_[p]) • G s := by
    have hsub := sub_smul_dslope D 1 s
    rw [hD_one, sub_zero] at hsub
    exact hsub.symm
  have hs_sub_ne : algebraMap ℚ_[p] K (s - 1) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective).mpr (sub_ne_zero.mpr hs_ne1)
  have hD_ne : D s ≠ 0 := by
    rw [hD_factor, Algebra.smul_def]
    exact mul_ne_zero hs_sub_ne hsG_ne
  have hL_eq : padicLFunctionPadic p hp2 χ s = N s / D s := by
    dsimp only [N, D] at hD_ne ⊢
    have h1s_ne : 1 - weightCharacter p hp2 χ sInt g ≠ 0 := by
      rwa [← padicLDenominatorUnitPadic_coe hp2, hs_coe]
    rw [← hs_coe, padicLFunctionPadic_coe, padicLNumeratorUnitPadic_coe,
      padicLDenominatorUnitPadic_coe hp2,
      ← one_sub_weightCharacter_unit_mul_padicLFunction hp2 χ sInt (fun h ↦ hsInt_ne1 h.2) g]
    exact (mul_div_cancel_left₀ _ h1s_ne).symm
  rw [hL_eq, hD_factor, zpow_neg_one]
  dsimp only [H]
  rw [Algebra.smul_def, Algebra.smul_def, map_inv₀]
  field_simp [hs_sub_ne, hsG_ne]

/-- Residue formula at the simple pole $s = 1$ for $\chi = \mathbf{1}$:
$$\lim_{s \to 1,\, s \neq 1} (s - 1) L_p(s, \mathbf{1}) = 1 - p^{-1}.$$ -/
theorem tendsto_sub_one_mul_padicLFunctionPadic_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] :
    Tendsto
      (fun s : ℚ_[p] ↦
        (s - 1 : ℚ_[p]) • padicLFunctionPadic p hp2 (1 : DirichletCharacter K (p ^ m)) s)
      (𝓝[≠] 1) (𝓝 (1 - (p : K)⁻¹)) := by
  obtain ⟨H, hH_an, hH_one, _, hH_eq⟩ := exists_analytic_pole_factor_one (K := K) (m := m) hp2
  have hlim : Tendsto H (𝓝[≠] 1) (𝓝 (1 - (p : K)⁻¹)) := by
    rw [← hH_one]
    exact hH_an.continuousAt.continuousWithinAt.tendsto
  refine hlim.congr' ?_
  filter_upwards [hH_eq, self_mem_nhdsWithin] with s hs hs_ne1
  rw [hs, zpow_neg_one, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hs_ne1), one_smul]

/-- Meromorphicity of $s \mapsto L_p(s, \mathbf{1})$ at $s = 1$. -/
theorem meromorphicAt_padicLFunctionPadic_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] :
    MeromorphicAt (padicLFunctionPadic p hp2 (1 : DirichletCharacter K (p ^ m))) 1 := by
  obtain ⟨H, hH_an, _, _, hH_eq⟩ := exists_analytic_pole_factor_one (K := K) (m := m) hp2
  have hmer : MeromorphicAt (fun s : ℚ_[p] ↦ (s - 1 : ℚ_[p]) ^ (-1 : ℤ) • H s) 1 :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-1)).smul hH_an.meromorphicAt
  exact hmer.congr (hH_eq.mono fun _ h ↦ h.symm)

/-- Simple pole order at $s = 1$ for $\chi = \mathbf{1}$:
$$\mathrm{ord}_{s = 1} L_p(s, \mathbf{1}) = -1.$$ -/
theorem meromorphicOrderAt_padicLFunctionPadic_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] :
    meromorphicOrderAt (padicLFunctionPadic p hp2 (1 : DirichletCharacter K (p ^ m))) 1 =
      (-1 : WithTop ℤ) :=
  (meromorphicOrderAt_eq_int_iff (meromorphicAt_padicLFunctionPadic_one hp2)).mpr
    (let ⟨H, hH_an, _, hH_ne, hH_eq⟩ := exists_analytic_pole_factor_one (K := K) (m := m) hp2
     ⟨H, hH_an, hH_ne, hH_eq⟩)

end SimplePoleAtOne

end Papers.arxiv_2012_15271
