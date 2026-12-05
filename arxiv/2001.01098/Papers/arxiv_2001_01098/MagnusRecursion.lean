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

public import Papers.arxiv_2001_01098.MagnusAlgebraicSeries
public import Papers.arxiv_2001_01098.MatrixProcesses

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FiniteDimCovariation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Recursive Stochastic Magnus Processes, Parabolic Reordering, and Order 0–2 Formulas

Formalization of Section 2.2 (`\label{sec:formal_expansion}`, lines 1419–1566) of Kamm,
Pagliarani, and Pascucci, *On the Stochastic Magnus Expansion and Its Application to SPDEs*
(`arXiv:2001.01098v5`), built on `MagnusAlgebraicSeries` and `MatrixProcesses`:

1. **Parabolic reordering and initial-condition vanishing**:
   `summable_and_tsum_parabolic_of_summable_norm`, `tsum_hom_eq_tsum_parabolic_of_summable_norm`,
   `bivPowerSeries_eval_zero`, `bivPowerSeries_coeff_eq_zero_of_eq_zero`.
2. **Recursive stochastic Magnus processes**:
   `magnusBivDeg`, `magnusBivTerm`, `magnusSigmaProc`, `magnusMuProc`, `magnusTerm`,
   `magnusParabolicTerm`, their `_def`/`@[simp]`/`_eq`/`_eq_on_Iic` lemmas.
3. **Well-definedness under bounded progressive hypotheses**:
   `isStronglyPredictable_magnusBivTerm`, `adapted_magnusBivTerm`,
   `isStronglyPredictable_magnusSigmaProc`, `locallyBrownianIntegrable_magnusSigmaProc`,
   `ae_integrableOn_magnusMuProc`, `ae_continuous_magnusBivTerm`, `ae_magnusBivTerm_zero_time`,
   `ae_magnusTerm_zero_time`, `magnusBivTerm_congr_horizon`.
4. **Explicit order 0–2 Magnus formulas**:
   `magnusBivTerm_one_zero_eq`, `magnusBivTerm_one_zero_ae`, `magnusBivTerm_zero_one_ae`,
   `magnusBivTerm_two_zero_ae`, `magnusBivTerm_one_one_ae`, `magnusBivTerm_zero_two_ae`.

## Main declarations

All declarations above live in `Papers.arxiv_2001_01098`.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`):
  - `Remark` (lines 1422–1433), `\label{eq:stoch_magnus_exp}`, `\label{rem:initial_condition}`:
    `summable_and_tsum_parabolic_of_summable_norm`, `bivPowerSeries_coeff_eq_zero_of_eq_zero`.
  - `\label{eq:Y0}`–`\label{eq:Y02}` (lines 1448–1495): `magnusBivTerm_zero_zero` through
    `magnusBivTerm_zero_two_ae`.
  - `\label{eq:represent_Y_general}`–`\label{eq:mu_general}`, `Remark` (lines 1501–1566):
    `magnusBivTerm`, `magnusSigmaProc`, `magnusMuProc`, `ae_continuous_magnusBivTerm`.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

/-! ### 1. Parabolic Reordering and Initial-Condition Vanishing -/

section ParabolicAndInitialCondition

private def parabolicIndexEquiv : ℕ × ℕ ≃ Σ n : ℕ, Fin (n / 2 + 1) where
  toFun p := ⟨p.1 + 2 * p.2, ⟨p.2, by omega⟩⟩
  invFun s := (s.1 - 2 * s.2.1, s.2.1)
  left_inv p := by ext <;> simp
  right_inv := fun ⟨n, r, hr⟩ ↦
    Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)

/-- Grouping an absolutely summable `ℕ × ℕ` series by parabolic weight `n = a + 2 * b`. -/
theorem summable_and_tsum_parabolic_of_summable_norm {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : ℕ → ℕ → E} (hf : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖)) :
    Summable (fun n : ℕ ↦ ∑ r ∈ Finset.range (n / 2 + 1), f (n - 2 * r) r) ∧
      (∑' p : ℕ × ℕ, f p.1 p.2) =
        ∑' n : ℕ, ∑ r ∈ Finset.range (n / 2 + 1), f (n - 2 * r) r := by
  have hcomp : Summable (fun s : Σ n : ℕ, Fin (n / 2 + 1) ↦ f (s.1 - 2 * s.2.1) s.2.1) :=
    parabolicIndexEquiv.symm.summable_iff.mpr hf.of_norm
  have houter : Summable (fun n : ℕ ↦ ∑ r : Fin (n / 2 + 1), f (n - 2 * r.1) r.1) := by
    simpa [tsum_fintype] using hcomp.sigma
  have hsum_eq (n : ℕ) : (∑ r : Fin (n / 2 + 1), f (n - 2 * r.1) r.1) =
      ∑ r ∈ Finset.range (n / 2 + 1), f (n - 2 * r) r :=
    Fin.sum_univ_eq_sum_range (fun r ↦ f (n - 2 * r) r) _
  refine ⟨by simpa only [hsum_eq] using houter, ?_⟩
  rw [← parabolicIndexEquiv.symm.tsum_eq (fun p : ℕ × ℕ ↦ f p.1 p.2)]
  change (∑' s : Σ n : ℕ, Fin (n / 2 + 1), f (s.1 - 2 * s.2.1) s.2.1) = _
  rw [hcomp.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  exact tsum_congr fun n ↦ by simpa [tsum_fintype] using hsum_eq n

/-- Equivalence between homogeneous grouping `n = a + b` and parabolic grouping `n = a + 2 * b`
for an absolutely summable double series (`Remark`, `magnus_final.tex`, lines 1422–1433). -/
theorem tsum_hom_eq_tsum_parabolic_of_summable_norm {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : ℕ → ℕ → E} (hf : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖)) :
    (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), f r (n - r)) =
      ∑' n : ℕ, ∑ r ∈ Finset.range (n / 2 + 1), f (n - 2 * r) r :=
  (summable_and_tsum_hom_of_summable_norm hf).2.symm.trans
    (summable_and_tsum_parabolic_of_summable_norm hf).2

/-- Evaluating a homogeneous bivariate power series at `(0, 0)` extracts `Y 0 0`. -/
theorem bivPowerSeries_eval_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : ℕ → ℕ → E) :
    (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), ((0 : ℝ) ^ r * (0 : ℝ) ^ (n - r)) • Y r (n - r)) =
      Y 0 0 := by
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0; simp [zero_pow hn]
    · simp [zero_pow hr0]

private def homBivTerm {E : Type*} [AddCommMonoid E] [Module ℝ E] (Y : ℕ → ℕ → E)
    (n : ℕ) (u v : ℝ) : E :=
  ∑ r ∈ Finset.range (n + 1), (u ^ r * v ^ (n - r)) • Y r (n - r)

private lemma homBivTerm_mul {E : Type*} [AddCommMonoid E] [Module ℝ E] (Y : ℕ → ℕ → E)
    (n : ℕ) (t u v : ℝ) : homBivTerm Y n (t * u) (t * v) = t ^ n • homBivTerm Y n u v := by
  unfold homBivTerm; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hnr : r + (n - r) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  rw [smul_smul, mul_pow, mul_pow]
  congr 1; rw [show t ^ r * u ^ r * (t ^ (n - r) * v ^ (n - r)) =
    (t ^ r * t ^ (n - r)) * (u ^ r * v ^ (n - r)) by ring, ← pow_add, hnr]

private lemma homBivTerm_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : ℕ → ℕ → E) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    ‖homBivTerm Y n u v‖ * R ^ n ≤ ∑ r ∈ Finset.range (n + 1), ‖Y r (n - r)‖ * R ^ n := by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR n)).trans ?_
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have h1 : |u| ^ r * |v| ^ (n - r) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hv) (by positivity)).trans
      ((mul_one _).trans_le (pow_le_one₀ (abs_nonneg _) hu))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    (pow_nonneg hR n)).trans_eq (by ring)

/-- Uniqueness of coefficients for an absolutely convergent bivariate power series vanishing on an
open rectangle `|ε| < R, |δ| < R` (`\label{rem:initial_condition}`, `magnus_final.tex`,
lines 1435–1444). -/
theorem bivPowerSeries_coeff_eq_zero_of_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Y : ℕ → ℕ → E} {R : ℝ} (hR : 0 < R)
    (hY_sum : Summable (fun p : ℕ × ℕ ↦ ‖Y p.1 p.2‖ * R ^ (p.1 + p.2)))
    (hzero : ∀ ε δ : ℝ, |ε| < R → |δ| < R →
      (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), (ε ^ r * δ ^ (n - r)) • Y r (n - r)) = 0)
    (i j : ℕ) : Y i j = 0 := by
  let α : ℕ → ℝ := fun n ↦ ∑ r ∈ Finset.range (n + 1), ‖Y r (n - r)‖ * R ^ n
  have hhom := summable_and_tsum_hom_of_summable_norm (f := fun a b ↦ ‖Y a b‖ * R ^ (a + b))
    (hY_sum.congr fun p ↦ (Real.norm_of_nonneg (by positivity)).symm)
  have hα_eq (n : ℕ) : α n = ∑ r ∈ Finset.range (n + 1), ‖Y r (n - r)‖ * R ^ (r + (n - r)) :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
  have hα_sum : Summable α := by simpa only [← hα_eq] using hhom.1
  have hα_nn (n : ℕ) : 0 ≤ α n := Finset.sum_nonneg fun _ _ ↦ by positivity
  set K : ℝ := ∑' n, α n
  have hP_zero : ∀ N : ℕ, ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → homBivTerm Y N u v = 0 := by
    intro N; induction N using Nat.strong_induction_on with | ind N ih =>
      intro u v hu hv; by_contra hne
      have hpos : 0 < ‖homBivTerm Y N u v‖ := norm_pos_iff.mpr hne
      have hK0 : 0 ≤ K := tsum_nonneg hα_nn
      set t : ℝ := min (R / 2) ((‖homBivTerm Y N u v‖ * R ^ (N + 1)) / (2 * (K + 1)))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      have ht_lt : t < R := (min_le_left _ _).trans_lt (by linarith)
      have htu : |t * u| < R := by
        rw [abs_mul, abs_of_pos ht_pos]; exact (mul_le_of_le_one_right ht_pos.le hu).trans_lt ht_lt
      have htv : |t * v| < R := by
        rw [abs_mul, abs_of_pos ht_pos]; exact (mul_le_of_le_one_right ht_pos.le hv).trans_lt ht_lt
      let F : ℕ → E := fun n ↦ homBivTerm Y n (t * u) (t * v)
      have hF_norm (n : ℕ) : ‖F n‖ ≤ α n * (t / R) ^ n := by
        dsimp only [F]; rw [homBivTerm_mul, norm_smul, Real.norm_of_nonneg (pow_nonneg ht_pos.le _)]
        have h1 := homBivTerm_norm_le Y hR.le n hu hv; have hRn : R ^ n ≠ 0 := (pow_pos hR n).ne'
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq'
          (by rw [div_pow]; field_simp)
      have hq0 : 0 ≤ t / R := by positivity
      have hq1 : t / R ≤ 1 := (div_le_one hR).mpr ht_lt.le
      have hF_sum_norm : Summable (fun n ↦ ‖F n‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ (hF_norm n).trans (mul_le_of_le_one_right (hα_nn n) (pow_le_one₀ hq0 hq1)))
          hα_sum
      have hsplit := hF_sum_norm.of_norm.sum_add_tsum_nat_add (N + 1)
      rw [show (∑' n, F n) = 0 from hzero (t * u) (t * v) htu htv] at hsplit
      have hpre : ∑ n ∈ Finset.range (N + 1), F n = t ^ N • homBivTerm Y N u v := by
        rw [Finset.sum_eq_single N]
        · exact homBivTerm_mul Y N t u v
        · intro m hm _; dsimp only [F]
          rw [homBivTerm_mul,
            ih m (by have := Finset.mem_range.mp hm; omega) u v hu hv, smul_zero]
        · simp
      rw [hpre] at hsplit
      have hsub := eq_neg_of_add_eq_zero_left hsplit
      have htail_norm : Summable (fun k ↦ ‖F (k + (N + 1))‖) :=
        hF_sum_norm.comp_injective (add_left_injective (N + 1))
      have hα_shift : Summable (fun k ↦ α (k + (N + 1))) :=
        hα_sum.comp_injective (add_left_injective (N + 1))
      have hterm (k : ℕ) : ‖F (k + (N + 1))‖ ≤ α (k + (N + 1)) * (t ^ N * (t / R ^ (N + 1))) := by
        have hpow : (t / R) ^ (k + (N + 1)) ≤ (t / R) ^ (N + 1) := by
          rw [pow_add]; exact mul_le_of_le_one_left (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1)
        refine (hF_norm _).trans ((mul_le_mul_of_nonneg_left hpow (hα_nn _)).trans_eq ?_)
        rw [div_pow, pow_succ']; ring
      have hbd : t ^ N * ‖homBivTerm Y N u v‖ ≤ (t ^ N * (t / R ^ (N + 1))) * K := by
        calc t ^ N * ‖homBivTerm Y N u v‖
            = ‖t ^ N • homBivTerm Y N u v‖ := by
              rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht_pos.le _)]
          _ = ‖∑' k, F (k + (N + 1))‖ := by rw [hsub, norm_neg]
          _ ≤ ∑' k, ‖F (k + (N + 1))‖ := norm_tsum_le_tsum_norm htail_norm
          _ ≤ ∑' k, α (k + (N + 1)) * (t ^ N * (t / R ^ (N + 1))) :=
              Summable.tsum_le_tsum hterm htail_norm (hα_shift.mul_right _)
          _ = (∑' k, α (k + (N + 1))) * (t ^ N * (t / R ^ (N + 1))) := tsum_mul_right
          _ ≤ K * (t ^ N * (t / R ^ (N + 1))) := by
              gcongr; have hsp := (hα_sum.sum_add_tsum_nat_add (N + 1)).symm
              have hpre_nn : 0 ≤ ∑ m ∈ Finset.range (N + 1), α m :=
                Finset.sum_nonneg fun m _ ↦ hα_nn m
              linarith
          _ = (t ^ N * (t / R ^ (N + 1))) * K := by ring
      have hcancel : ‖homBivTerm Y N u v‖ ≤ (t / R ^ (N + 1)) * K := by
        have := pow_pos ht_pos N; nlinarith
      have hstrict : (t / R ^ (N + 1)) * K < ‖homBivTerm Y N u v‖ := by
        have ht_le : t ≤ (‖homBivTerm Y N u v‖ * R ^ (N + 1)) / (2 * (K + 1)) := min_le_right _ _
        have hRN : R ^ (N + 1) ≠ 0 := (pow_pos hR _).ne'
        have hK1 : K / (K + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        calc (t / R ^ (N + 1)) * K
            ≤ (((‖homBivTerm Y N u v‖ * R ^ (N + 1)) / (2 * (K + 1))) / R ^ (N + 1)) * K := by
              gcongr
          _ = (‖homBivTerm Y N u v‖ / 2) * (K / (K + 1)) := by field_simp [hRN]
          _ ≤ (‖homBivTerm Y N u v‖ / 2) * 1 := by gcongr
          _ < ‖homBivTerm Y N u v‖ := by linarith
      linarith
  by_contra hne
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ (Y i j) (norm_ne_zero_iff.mpr hne)
  set N : ℕ := i + j
  let p : Polynomial ℝ := ∑ r ∈ Finset.range (N + 1), Polynomial.monomial r (g (Y r (N - r)))
  have heval_sum (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (u : ℝ) :
      (∑ r ∈ s, f r).eval u = ∑ r ∈ s, (f r).eval u := by
    classical induction s using Finset.induction_on <;> simp [*]
  have hcoeff_sum (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (k : ℕ) :
      (∑ r ∈ s, f r).coeff k = ∑ r ∈ s, (f r).coeff k := by
    classical induction s using Finset.induction_on <;> simp [*]
  have hroot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, p.IsRoot u := by
    intro u hu; rw [Polynomial.IsRoot, heval_sum]
    have hP_u := hP_zero N u 1 (abs_le.mpr ⟨hu.1, hu.2⟩) (by norm_num)
    have hP_eq : homBivTerm Y N u 1 = ∑ r ∈ Finset.range (N + 1), u ^ r • Y r (N - r) := by
      unfold homBivTerm; exact Finset.sum_congr rfl fun r _ ↦ by simp
    calc (∑ r ∈ Finset.range (N + 1), (Polynomial.monomial r (g (Y r (N - r)))).eval u)
        = g (∑ r ∈ Finset.range (N + 1), u ^ r • Y r (N - r)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
            simp [Polynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]
      _ = 0 := by rw [← hP_eq, hP_u, map_zero]
  have hp0 := Polynomial.eq_zero_of_infinite_isRoot p ((Set.Icc_infinite (by norm_num)).mono hroot)
  have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff i) hp0
  rw [Polynomial.coeff_zero, hcoeff_sum, Finset.sum_eq_single i] at hcoeff
  · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same] at hcoeff
    rw [show N - i = j from Nat.add_sub_cancel_left i j, hg] at hcoeff
    exact (norm_pos_iff.mpr hne).ne' hcoeff
  · intro r _ hr; simp [Polynomial.coeff_monomial, hr]
  · intro hi; exact (hi (Finset.mem_range.mpr (by omega))).elim

end ParabolicAndInitialCondition

/-! ### 2. Recursive Stochastic Magnus Processes -/

section RecursiveDefinitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
  (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
  (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)

private def magnusBivPrefix : ℕ → ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ
  | 0, _, _, _, _ => 0
  | n + 1, a, b, t, ω =>
      if a + b = n + 1 then
        matTimeIntegral (fun s ↦
          if s ≤ T then
            magnusMuAlg (fun j' k' ↦ magnusBivPrefix n j' k' s ω)
              (fun j' ↦ A j' s ω) (B s ω) a b
          else 0) t +
        matLocalItoIntegral hW (fun j s ω' ↦
          if s ≤ T then
            magnusSigmaAlg (fun j' k' ↦
              predictableLeftSample (magnusBivPrefix n j' k') s ω')
              (fun j' ↦ progToPredMatrix ℱ (A j') s ω') a b j
          else 0) t ω
      else magnusBivPrefix n a b t ω

private lemma magnusBivPrefix_eq_of_le {m a b : ℕ} (hle : a + b ≤ m) :
    magnusBivPrefix hW T A B m a b = magnusBivPrefix hW T A B (a + b) a b := by
  induction m with
  | zero => obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩; rfl
  | succ m ih =>
    by_cases heq : a + b = m + 1
    · rw [heq]
    · funext t ω; simp only [magnusBivPrefix, heq, ↓reduceIte]
      exact congrFun (congrFun (ih (by omega)) t) ω

/-- Bivariate Magnus term indexed by homogeneous degree `n` and `ε`-order `a` (`b = n - a`). -/
def magnusBivDeg (n a : ℕ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  if a ≤ n then magnusBivPrefix hW T A B n a (n - a) t ω else 0

/-- Bivariate Magnus process `Y^{(a, b)}_t` (`\label{eq:represent_Y_general}`,
`magnus_final.tex`, line 1502). -/
def magnusBivTerm (a b : ℕ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  magnusBivDeg hW T A B (a + b) a t ω

private lemma magnusBivTerm_eq_prefix (a b : ℕ) :
    magnusBivTerm hW T A B a b = magnusBivPrefix hW T A B (a + b) a b := by
  funext t ω; unfold magnusBivTerm magnusBivDeg
  simp only [Nat.le_add_right a b, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Recursive predictable diffusion coefficient `σ^{a, b, j}_s` on `[0, T]`
(`\label{eq:sigma_general}`, `magnus_final.tex`, line 1512). -/
def magnusSigmaProc (a b : ℕ) (j : Fin q) (s : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  if s ≤ T then
    magnusSigmaAlg (fun j' k' ↦ predictableLeftSample (magnusBivTerm hW T A B j' k') s ω)
      (fun j' ↦ progToPredMatrix ℱ (A j') s ω) a b j
  else 0

/-- Recursive drift coefficient `μ^{a, b}_s` on `[0, T]` (`\label{eq:mu_general}`,
`magnus_final.tex`, lines 1513–1516). -/
def magnusMuProc (a b : ℕ) (s : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  if s ≤ T then
    magnusMuAlg (fun j' k' ↦ magnusBivTerm hW T A B j' k' s ω) (fun j' ↦ A j' s ω) (B s ω) a b
  else 0

/-- Homogeneous `n`-th stochastic Magnus term `Y^{(n)}_t = ∑_{r=0}^n Y^{(r, n - r)}_t`
(`\label{eq:stoch_magnus_exp}`, `magnus_final.tex`, line 1419). -/
def magnusTerm (n : ℕ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ r ∈ Finset.range (n + 1), magnusBivTerm hW T A B r (n - r) t ω

/-- Parabolic `n`-th stochastic Magnus term `∑_{r=0}^{⌊n/2⌋} Y^{(n - 2r, r)}_t`
(`Remark`, `magnus_final.tex`, line 1430). -/
def magnusParabolicTerm (n : ℕ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ r ∈ Finset.range (n / 2 + 1), magnusBivTerm hW T A B (n - 2 * r) r t ω

theorem magnusBivTerm_def (a b : ℕ) :
    magnusBivTerm hW T A B a b = magnusBivDeg hW T A B (a + b) a := by
  unfold magnusBivTerm; rfl

theorem magnusSigmaProc_def (a b : ℕ) (j : Fin q) (s : ℝ≥0) (ω : Ω) :
    magnusSigmaProc hW T A B a b j s ω =
      if s ≤ T then
        magnusSigmaAlg (fun j' k' ↦ predictableLeftSample (magnusBivTerm hW T A B j' k') s ω)
          (fun j' ↦ progToPredMatrix ℱ (A j') s ω) a b j
      else 0 := by
  unfold magnusSigmaProc; rfl

theorem magnusMuProc_def (a b : ℕ) (s : ℝ≥0) (ω : Ω) :
    magnusMuProc hW T A B a b s ω =
      if s ≤ T then
        magnusMuAlg (fun j' k' ↦ magnusBivTerm hW T A B j' k' s ω) (fun j' ↦ A j' s ω) (B s ω) a b
      else 0 := by
  unfold magnusMuProc; rfl

theorem magnusTerm_def (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    magnusTerm hW T A B n t ω =
      ∑ r ∈ Finset.range (n + 1), magnusBivTerm hW T A B r (n - r) t ω := by
  unfold magnusTerm; rfl

theorem magnusParabolicTerm_def (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    magnusParabolicTerm hW T A B n t ω =
      ∑ r ∈ Finset.range (n / 2 + 1), magnusBivTerm hW T A B (n - 2 * r) r t ω := by
  unfold magnusParabolicTerm; rfl

@[simp]
theorem magnusBivTerm_zero_zero (t : ℝ≥0) (ω : Ω) :
    magnusBivTerm hW T A B 0 0 t ω = 0 := by
  rw [magnusBivTerm_eq_prefix]; rfl

@[simp]
theorem magnusTerm_zero (t : ℝ≥0) (ω : Ω) :
    magnusTerm hW T A B 0 t ω = 0 := by simp [magnusTerm_def]

@[simp]
theorem magnusParabolicTerm_zero (t : ℝ≥0) (ω : Ω) :
    magnusParabolicTerm hW T A B 0 t ω = 0 := by simp [magnusParabolicTerm_def]

@[simp]
theorem magnusSigmaProc_zero_left (b : ℕ) (j : Fin q) (s : ℝ≥0) (ω : Ω) :
    magnusSigmaProc hW T A B 0 b j s ω = 0 := by simp [magnusSigmaProc_def]

/-- Pointwise integral recursion identity `\label{eq:represent_Y_general}` (`magnus_final.tex`,
line 1502) for `0 < a + b`. -/
theorem magnusBivTerm_eq {a b : ℕ} (hab : 0 < a + b) (t : ℝ≥0) (ω : Ω) :
    magnusBivTerm hW T A B a b t ω =
      matTimeIntegral (fun s ↦ magnusMuProc hW T A B a b s ω) t +
        matLocalItoIntegral hW (magnusSigmaProc hW T A B a b) t ω := by
  rw [magnusBivTerm_eq_prefix]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hab.ne'
  rw [hm]; simp only [magnusBivPrefix, hm, ↓reduceIte]
  have hcongr (j' k' : ℕ) (_ : 1 ≤ j' + k') (hjk : j' + k' < a + b) :
      magnusBivPrefix hW T A B m j' k' = magnusBivTerm hW T A B j' k' := by
    rw [magnusBivTerm_eq_prefix]; exact magnusBivPrefix_eq_of_le hW T A B (by omega)
  congr 1
  · refine congrArg (fun f ↦ matTimeIntegral f t) (funext fun s ↦ ?_)
    dsimp only [magnusMuProc]
    split_ifs
    · exact magnusMuAlg_congr _ _ a b fun j' k' h1 h2 ↦ by rw [hcongr j' k' h1 h2]
    · rfl
  · refine congrArg (fun f ↦ matLocalItoIntegral hW f t ω)
      (funext fun j ↦ funext fun s ↦ funext fun ω' ↦ ?_)
    dsimp only [magnusSigmaProc]
    split_ifs
    · exact magnusSigmaAlg_congr _ a b j fun j' k' h1 h2 ↦ by rw [hcongr j' k' h1 h2]
    · rfl

/-- On `[0, T]`, `matTimeIntegral (magnusMuProc ...)` coincides with the un-truncated integral of
`magnusMuAlg`. -/
theorem magnusBivTerm_eq_on_Iic (a b : ℕ) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    matTimeIntegral (fun s ↦ magnusMuProc hW T A B a b s ω) t =
      matTimeIntegral (fun s ↦
        magnusMuAlg (fun j' k' ↦ magnusBivTerm hW T A B j' k' s ω)
          (fun j' ↦ A j' s ω) (B s ω) a b) t := by
  refine matTimeIntegral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)
  simp [magnusMuProc_def, show s ≤ T from hs.trans ht]

end RecursiveDefinitions

/-! ### 3. Well-Definedness Under Bounded Progressive Hypotheses -/

section WellDefinedness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}

private lemma nnvolume_restrict_Iic_eq_Ioc'' (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma comap_volume_restrict_Ioc_eq_nnvolume'' (S : ℝ≥0) :
    (volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ) = nnvolume.restrict (Ioc 0 S) := by
  rw [NNReal.comap_volume_restrict_Ioc, nnvolume_def]

private lemma isFiniteMeasure_nnvolume_restrict_Iic'' (T : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Iic T)) :=
  ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Iic]; exact ENNReal.coe_lt_top⟩

private lemma isBoundedProg_isProgressive {T : ℝ≥0} {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsBoundedProgMatrixProcess ℱ P T M) : IsProgressive ℱ M := by
  rw [isBoundedProgMatrixProcess_def] at hM; exact hM.1

private lemma isStronglyPredictable_matLocalItoIntegral
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    IsStronglyPredictable ℱ (matLocalItoIntegral hW σ) := by
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry (matLocalItoIntegral hW σ))
  rw [show Function.uncurry (matLocalItoIntegral hW σ) =
      fun p : ℝ≥0 × Ω ↦ Matrix.of fun r c ↦
        multiLocalItoIntegral hW (fun j s ω' ↦ σ j s ω' r c) p.1 p.2 by
    ext ⟨t, ω⟩ r c; simp [matLocalItoIntegral_apply]]
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦
    (hW.isStronglyPredictable_multiLocalItoIntegral _).measurable).stronglyMeasurable

private lemma isStronglyPredictable_matTimeIntegral_of_isProgressive
    {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hM : IsProgressive ℱ M) :
    IsStronglyPredictable ℱ (fun t ω ↦ matTimeIntegral (fun s ↦ M s ω) t) := by
  have hsp := hM.isStronglyProgressive
  have hentry (a b : Fin d) :
      IsStronglyPredictable ℱ (fun t ω ↦ matTimeIntegral (fun s ↦ M s ω) t a b) := by
    let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ M s ω a b
    have hcont : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X a b) :=
      (continuous_apply b).comp (continuous_apply a)
    have hH : IsStronglyProgressive ℱ H := fun t ↦ hcont.comp_stronglyMeasurable (hsp t)
    have hpred := isStronglyPredictable_integral_Ioc (isStronglyPredictable_progToPredReal hH)
    have heq : (fun t ω ↦ matTimeIntegral (fun s ↦ M s ω) t a b) =
        fun t ω ↦ ∫ s in Ioc 0 t, progToPredReal ℱ H s ω ∂nnvolume := by
      ext t ω; rw [matTimeIntegral_apply, nnvolume_restrict_Iic_eq_Ioc'']
      exact integral_congr_ae
        ((progToPredReal_ae_eq_time hH ω).symm.filter_mono (ae_mono Measure.restrict_le_self))
    rwa [heq]
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ matTimeIntegral (fun s ↦ M s p.2) p.1)
  exact (measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
    (hentry a b).measurable).stronglyMeasurable

private lemma stronglyMeasurable_matComm {α : Type*} {m : MeasurableSpace α}
    {f g : α → Matrix (Fin d) (Fin d) ℝ} (hf : StronglyMeasurable[m] f)
    (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun x ↦ matComm (f x) (g x)) := by
  rw [show (fun x ↦ matComm (f x) (g x)) = fun x ↦ f x * g x - g x * f x from
    funext fun _ ↦ matComm_def _ _]
  exact (hf.mul hg).sub (hg.mul hf)

private lemma stronglyMeasurable_magnusSOpPt {α : Type*} {m : MeasurableSpace α}
    {Y : ℕ → ℕ → α → Matrix (Fin d) (Fin d) ℝ}
    (hY : ∀ j k, StronglyMeasurable[m] (Y j k)) (p₁ p₂ i : ℕ)
    {M : α → Matrix (Fin d) (Fin d) ℝ} (hM : StronglyMeasurable[m] M) :
    StronglyMeasurable[m] (fun x ↦ magnusSOpPt (fun j k ↦ Y j k x) p₁ p₂ i (M x)) := by
  induction i generalizing p₁ p₂ with
  | zero =>
    simp only [magnusSOpPt_zero]; split_ifs <;> [exact hM; exact stronglyMeasurable_const]
  | succ i ih =>
    simp only [magnusSOpPt_succ]
    refine Finset.stronglyMeasurable_fun_sum _ fun j₁ _ ↦
      Finset.stronglyMeasurable_fun_sum _ fun k₁ _ ↦ ?_
    split_ifs
    · exact stronglyMeasurable_const
    · simpa only [adOp_apply] using
        stronglyMeasurable_matComm (hY j₁ k₁) (ih (p₁ - j₁) (p₂ - k₁))

private lemma stronglyMeasurable_magnusSigmaAlg {α : Type*} {m : MeasurableSpace α}
    {Y : ℕ → ℕ → α → Matrix (Fin d) (Fin d) ℝ}
    (hY : ∀ j k, StronglyMeasurable[m] (Y j k))
    {A_pt : Fin q → α → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, StronglyMeasurable[m] (A_pt j)) (a b : ℕ) (j : Fin q) :
    StronglyMeasurable[m] (fun x ↦
      magnusSigmaAlg (fun j' k' ↦ Y j' k' x) (fun j' ↦ A_pt j' x) a b j) := by
  simp only [magnusSigmaAlg_def]; split_ifs
  · exact stronglyMeasurable_const
  · exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (stronglyMeasurable_magnusSOpPt hY (a - 1) b i (hA j)).const_smul
        ((bernoulli i : ℝ) / (i.factorial : ℝ))

private lemma stronglyMeasurable_magnusQAlg {α : Type*} {m : MeasurableSpace α}
    {Y : ℕ → ℕ → α → Matrix (Fin d) (Fin d) ℝ}
    (hY : ∀ j k, StronglyMeasurable[m] (Y j k))
    {A_pt : Fin q → α → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, StronglyMeasurable[m] (A_pt j)) (q₁ q₂ : ℕ) (j : Fin q) :
    StronglyMeasurable[m] (fun x ↦
      magnusQAlg (fun j' k' ↦ Y j' k' x) (fun j' ↦ A_pt j' x) q₁ q₂ j) := by
  simp only [magnusQAlg_def]
  refine Finset.stronglyMeasurable_fun_sum _ fun i₁ _ ↦
    Finset.stronglyMeasurable_fun_sum _ fun i₂ _ ↦ Finset.stronglyMeasurable_fun_sum _ fun h₁ _ ↦
      Finset.stronglyMeasurable_fun_sum _ fun h₂ _ ↦
        Finset.stronglyMeasurable_fun_sum _ fun p₁ _ ↦
          Finset.stronglyMeasurable_fun_sum _ fun p₂ _ ↦
            Finset.stronglyMeasurable_fun_sum _ fun m₁ _ ↦
              Finset.stronglyMeasurable_fun_sum _ fun m₂ _ ↦ ?_
  have hS (a b m c d : ℕ) := stronglyMeasurable_magnusSOpPt hY a b m
    (stronglyMeasurable_magnusSigmaAlg hY hA c d j)
  exact (((hS p₁ p₂ m₁ h₁ h₂).const_smul (1 / ((m₁ + 1).factorial : ℝ))).mul
    ((hS (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) m₂ (i₁ - h₁) (i₂ - h₂)).const_smul
      (1 / ((m₂ + 1).factorial : ℝ)))).add
    ((stronglyMeasurable_matComm (hS p₁ p₂ m₁ (i₁ - h₁) (i₂ - h₂))
      (hS (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) m₂ h₁ h₂)).const_smul
      (1 / (((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)))

private lemma stronglyMeasurable_magnusMuAlg {α : Type*} {m : MeasurableSpace α}
    {Y : ℕ → ℕ → α → Matrix (Fin d) (Fin d) ℝ}
    (hY : ∀ j k, StronglyMeasurable[m] (Y j k))
    {A_pt : Fin q → α → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, StronglyMeasurable[m] (A_pt j))
    {B_pt : α → Matrix (Fin d) (Fin d) ℝ} (hB : StronglyMeasurable[m] B_pt) (a b : ℕ) :
    StronglyMeasurable[m] (fun x ↦
      magnusMuAlg (fun j' k' ↦ Y j' k' x) (fun j' ↦ A_pt j' x) (B_pt x) a b) := by
  simp only [magnusMuAlg_def]; refine StronglyMeasurable.sub ?_ ?_
  · split_ifs
    · exact stronglyMeasurable_const
    · exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        (stronglyMeasurable_magnusSOpPt hY a (b - 1) i hB).const_smul
          ((bernoulli i : ℝ) / (i.factorial : ℝ))
  · split_ifs
    · exact stronglyMeasurable_const
    · exact (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
          (Finset.stronglyMeasurable_fun_sum _ fun q₁ _ ↦
            Finset.stronglyMeasurable_fun_sum _ fun q₂ _ ↦
              stronglyMeasurable_magnusSOpPt hY (a - q₁) (b - q₂) i
                (stronglyMeasurable_magnusQAlg hY hA q₁ q₂ j)).const_smul
            ((bernoulli i : ℝ) / (i.factorial : ℝ))).const_smul (2⁻¹ : ℝ)

private lemma isStronglyProgressive_ite_le_const {E : Type*} [TopologicalSpace E] [Zero E]
    (T : ℝ≥0) {M : ℝ≥0 → Ω → E} (hM : IsStronglyProgressive ℱ M) :
    IsStronglyProgressive ℱ (fun s ω ↦ if s ≤ T then M s ω else 0) := by
  intro t
  have hms : MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)] {p : Iic t × Ω | p.1.1 ≤ T} := by
    rw [show {p : Iic t × Ω | p.1.1 ≤ T} = (Subtype.val ⁻¹' Iic T) ×ˢ Set.univ by
      ext ⟨s, ω⟩; simp]
    exact (measurableSet_Iic.preimage measurable_subtype_coe).prod MeasurableSet.univ
  exact (hM t).ite hms stronglyMeasurable_const

private lemma isStronglyPredictable_ite_le_const_mat {E : Type*} [TopologicalSpace E] [Zero E]
    (T : ℝ≥0) {M : ℝ≥0 → Ω → E} (hM : IsStronglyPredictable ℱ M) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then M s ω else 0) := by
  have heq : (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩; simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  have hIic : MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
    rw [heq]; exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
      (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)
  change StronglyMeasurable[ℱ.predictable] _
  rw [show Function.uncurry (fun s ω ↦ if s ≤ T then M s ω else 0) =
      ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry M) by
    ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]]
  exact hM.indicator hIic

private lemma isStronglyPredictable_magnusSigma_of_pred (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ j, IsProgressive ℱ (A j))
    {Y : ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : ∀ j' k', IsStronglyPredictable ℱ (Y j' k')) (a b : ℕ) (j : Fin q) :
    IsStronglyPredictable ℱ (fun s ω ↦
      if s ≤ T then
        magnusSigmaAlg (fun j' k' ↦ predictableLeftSample (Y j' k') s ω)
          (fun j' ↦ progToPredMatrix ℱ (A j') s ω) a b j
      else 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hYp (j' k' : ℕ) : StronglyMeasurable[ℱ.predictable]
      (Function.uncurry (predictableLeftSample (Y j' k'))) :=
    isStronglyPredictable_predictableLeftSample fun t ↦
      (hY j' k').isStronglyProgressive.stronglyAdapted t
  have hAp (j' : Fin q) : StronglyMeasurable[ℱ.predictable]
      (Function.uncurry (progToPredMatrix ℱ (A j'))) :=
    isStronglyPredictable_progToPredMatrix (hA j')
  exact isStronglyPredictable_ite_le_const_mat T (stronglyMeasurable_magnusSigmaAlg hYp hAp a b j)

private lemma isStronglyProgressive_magnusMu_of_prog (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ j, IsProgressive ℱ (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hB : IsProgressive ℱ B)
    {Y : ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : ∀ j' k', IsStronglyProgressive ℱ (Y j' k')) (a b : ℕ) :
    IsStronglyProgressive ℱ (fun s ω ↦
      if s ≤ T then
        magnusMuAlg (fun j' k' ↦ Y j' k' s ω) (fun j' ↦ A j' s ω) (B s ω) a b
      else 0) := by
  refine isStronglyProgressive_ite_le_const T fun t ↦ ?_
  let : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  exact stronglyMeasurable_magnusMuAlg (fun j' k' ↦ hY j' k' t)
    (fun j' ↦ (hA j').isStronglyProgressive t) (hB.isStronglyProgressive t) a b

private lemma isStronglyPredictable_magnusBivPrefix
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ j, IsProgressive ℱ (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hB : IsProgressive ℱ B) :
    ∀ n a b, IsStronglyPredictable ℱ (magnusBivPrefix hW T A B n a b)
  | 0, _, _ => stronglyMeasurable_const
  | n + 1, a, b => by
    have ih := isStronglyPredictable_magnusBivPrefix hW T hA hB n
    by_cases hab : a + b = n + 1
    · have heq : magnusBivPrefix hW T A B (n + 1) a b = fun t ω ↦
          matTimeIntegral (fun s ↦
            if s ≤ T then magnusMuAlg (fun j' k' ↦ magnusBivPrefix hW T A B n j' k' s ω)
              (fun j' ↦ A j' s ω) (B s ω) a b else 0) t +
          matLocalItoIntegral hW (fun j s ω' ↦
            if s ≤ T then magnusSigmaAlg (fun j' k' ↦
              predictableLeftSample (magnusBivPrefix hW T A B n j' k') s ω')
              (fun j' ↦ progToPredMatrix ℱ (A j') s ω') a b j else 0) t ω := by
        funext t ω; simp only [magnusBivPrefix, hab, ↓reduceIte]
      rw [heq]
      have hμ_sp := isStronglyProgressive_magnusMu_of_prog T hA hB
        (fun j' k' ↦ (ih j' k').isStronglyProgressive) a b
      have hμ_prog : IsProgressive ℱ (fun s ω ↦ if s ≤ T then
          magnusMuAlg (fun j' k' ↦ magnusBivPrefix hW T A B n j' k' s ω)
            (fun j' ↦ A j' s ω) (B s ω) a b else 0) := fun t ↦ (hμ_sp t).measurable
      exact (isStronglyPredictable_matTimeIntegral_of_isProgressive hμ_prog).add
        (isStronglyPredictable_matLocalItoIntegral hW _)
    · have heq : magnusBivPrefix hW T A B (n + 1) a b = magnusBivPrefix hW T A B n a b := by
        funext t ω; simp only [magnusBivPrefix, hab, ↓reduceIte]
      rw [heq]; exact ih a b

/-- Every recursive Magnus process `magnusBivTerm hW T A B a b` is strongly predictable on `ℱ`
under progressive coefficients `A, B`. -/
theorem isStronglyPredictable_magnusBivTerm (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ j, IsProgressive ℱ (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hB : IsProgressive ℱ B) (a b : ℕ) :
    IsStronglyPredictable ℱ (magnusBivTerm hW T A B a b) := by
  rw [magnusBivTerm_eq_prefix]
  exact isStronglyPredictable_magnusBivPrefix hW T hA hB (a + b) a b

/-- Every recursive Magnus process `magnusBivTerm hW T A B a b` is `ℱ`-adapted under progressive
coefficients `A, B`. -/
theorem adapted_magnusBivTerm (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ j, IsProgressive ℱ (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hB : IsProgressive ℱ B) (a b : ℕ) :
    Adapted ℱ (magnusBivTerm hW T A B a b) :=
  (isStronglyPredictable_magnusBivTerm hW T hA hB a b).isStronglyProgressive.stronglyAdapted.adapted

/-- Every recursive diffusion coefficient `magnusSigmaProc hW T A B a b j` is strongly
predictable on `ℱ` under progressive coefficients `A, B`. -/
theorem isStronglyPredictable_magnusSigmaProc (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ j, IsProgressive ℱ (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hB : IsProgressive ℱ B) (a b : ℕ) (j : Fin q) :
    IsStronglyPredictable ℱ (magnusSigmaProc hW T A B a b j) :=
  isStronglyPredictable_magnusSigma_of_pred T hA
    (isStronglyPredictable_magnusBivTerm hW T hA hB) a b j

private lemma norm_magnusSOpPt_le {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    (p₁ p₂ i : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hY : ∀ j k, 1 ≤ j + k → j + k ≤ p₁ + p₂ → ‖Y j k‖ ≤ K) :
    ‖magnusSOpPt Y p₁ p₂ i M‖ ≤ (2 * ((p₁ : ℝ) + 1) * ((p₂ : ℝ) + 1) * K) ^ i * ‖M‖ := by
  induction i generalizing p₁ p₂ with
  | zero => simp only [magnusSOpPt_zero, pow_zero, one_mul]; split_ifs <;> [exact le_rfl; simp]
  | succ i ih =>
    rw [magnusSOpPt_succ]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ∑ _ ∈ Finset.range (p₂ + 1),
        (2 * K * ((2 * ((p₁ : ℝ) + 1) * ((p₂ : ℝ) + 1) * K) ^ i * ‖M‖))) fun j₁ hj₁ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ ↦ ?_)).trans_eq ?_)
    · rw [Finset.mem_range] at hj₁ hk₁; split_ifs with h0
      · rw [norm_zero]; positivity
      · rw [adOp_apply]
        have h1 := ih (p₁ - j₁) (p₂ - k₁) fun j k hj hk ↦ hY j k hj (by omega)
        have hbase : 2 * (((p₁ - j₁ : ℕ) : ℝ) + 1) * (((p₂ - k₁ : ℕ) : ℝ) + 1) * K ≤
            2 * ((p₁ : ℝ) + 1) * ((p₂ : ℝ) + 1) * K := by
          gcongr <;> exact_mod_cast Nat.sub_le _ _
        exact (norm_matComm_le _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hY j₁ k₁ (by omega) (by omega)) zero_le_two)
          (h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _)
            (norm_nonneg _))) (norm_nonneg _) (by positivity))
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]; push_cast; ring

private lemma norm_sum_le_card_mul {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {f : ι → E} (M c : ℝ) (hs : (s.card : ℝ) ≤ M) (hf : ∀ x ∈ s, ‖f x‖ ≤ c) (hc : 0 ≤ c) :
    ‖∑ x ∈ s, f x‖ ≤ M * c :=
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hf).trans
    ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right hs hc)))

private lemma norm_sum_bern_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N m : ℕ) (hm : m ≤ N + 1) (X : ℕ → E) (C : ℝ) (hX : ∀ i < m, ‖X i‖ ≤ C) (hC : 0 ≤ C) :
    ‖∑ i ∈ Finset.range m, ((bernoulli i : ℝ) / (i.factorial : ℝ)) • X i‖ ≤
      (∑ i ∈ Finset.range (N + 1), |(bernoulli i : ℝ)| / (i.factorial : ℝ)) * C := by
  rw [Finset.sum_mul]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun _ _ _ ↦ by positivity)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (i.factorial : ℝ))]
  exact mul_le_mul_of_nonneg_left (hX i (Finset.mem_range.mp hi)) (by positivity)

private lemma norm_qTerm_le (m₁ m₂ : ℕ) {S₁ S₂ S₃ S₄ : Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ} (hB : 0 ≤ B) (h₁ : ‖S₁‖ ≤ B) (h₂ : ‖S₂‖ ≤ B) (h₃ : ‖S₃‖ ≤ B) (h₄ : ‖S₄‖ ≤ B) :
    ‖((1 / ((m₁ + 1).factorial : ℝ)) • S₁) * ((1 / ((m₂ + 1).factorial : ℝ)) • S₂) +
      (1 / (((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)) •
        matComm S₃ S₄‖ ≤ 3 * B ^ 2 := by
  have hinv1 (k : ℕ) : (1 : ℝ) / ((k + 1).factorial : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos _) (by positivity)
  have hpos : 1 ≤ (m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hinv2 : (1 : ℝ) / (((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hpos) (by positivity)
  have ha : ‖((1 / ((m₁ + 1).factorial : ℝ)) • S₁) * ((1 / ((m₂ + 1).factorial : ℝ)) • S₂)‖ ≤
      B ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul ((mul_le_mul (hinv1 m₁) h₁ (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)) ((mul_le_mul (hinv1 m₂) h₂ (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)) (by positivity) hB).trans_eq (sq _).symm
  have hb : ‖(1 / (((m₁ + m₂ + 2) * (m₁ + 1).factorial * m₂.factorial : ℕ) : ℝ)) •
      matComm S₃ S₄‖ ≤ 2 * B ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul hinv2 ((norm_matComm_le _ _).trans ?_) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul h₃ h₄ (norm_nonneg _) hB).trans_eq (sq _).symm) zero_le_two
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_magnusQAlg_le (N : ℕ) {B_S C_σ : ℝ} (hBS : 0 ≤ B_S) (hCσ : 0 ≤ C_σ)
    {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ} {A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ p₁ p₂ i M, p₁ + p₂ < N → i ≤ N → ‖magnusSOpPt Y p₁ p₂ i M‖ ≤ B_S * ‖M‖)
    (hσ : ∀ a b, a + b ≤ N → ∀ j, ‖magnusSigmaAlg Y A_pt a b j‖ ≤ C_σ)
    {q₁ q₂ : ℕ} (hq : q₁ + q₂ ≤ N) (j : Fin q) :
    ‖magnusQAlg Y A_pt q₁ q₂ j‖ ≤ ((N : ℝ) + 1) ^ 8 * (3 * (B_S * C_σ) ^ 2) := by
  have hIcc {a b : ℕ} (hb : b ≤ N) (c : ℝ) (hc : 0 ≤ c)
      (f : ℕ → Matrix (Fin d) (Fin d) ℝ) (hf : ∀ x ∈ Finset.Icc a b, ‖f x‖ ≤ c) :
      ‖∑ x ∈ Finset.Icc a b, f x‖ ≤ ((N : ℝ) + 1) * c :=
    norm_sum_le_card_mul _ ((N : ℝ) + 1) c
      (by exact_mod_cast (Nat.card_Icc a b ▸ Nat.sub_le (b + 1) a).trans (Nat.succ_le_succ hb))
      hf hc
  have hrng {m : ℕ} (hm : m ≤ N + 1) (c : ℝ) (hc : 0 ≤ c)
      (f : ℕ → Matrix (Fin d) (Fin d) ℝ) (hf : ∀ x ∈ Finset.range m, ‖f x‖ ≤ c) :
      ‖∑ x ∈ Finset.range m, f x‖ ≤ ((N : ℝ) + 1) * c :=
    norm_sum_le_card_mul _ ((N : ℝ) + 1) c (by rw [Finset.card_range]; exact_mod_cast hm) hf hc
  set C₀ : ℝ := 3 * (B_S * C_σ) ^ 2
  rw [magnusQAlg_def]
  refine (hIcc (by omega) (((N : ℝ) + 1) ^ 7 * C₀) (by positivity) _ fun i₁ hi₁ ↦ ?_).trans_eq
    (by ring)
  rw [Finset.mem_Icc] at hi₁
  refine (hrng (by omega) (((N : ℝ) + 1) ^ 6 * C₀) (by positivity) _ fun i₂ hi₂ ↦ ?_).trans_eq
    (by ring)
  rw [Finset.mem_range] at hi₂
  refine (hIcc (by omega) (((N : ℝ) + 1) ^ 5 * C₀) (by positivity) _ fun h₁ hh₁ ↦ ?_).trans_eq
    (by ring)
  rw [Finset.mem_Icc] at hh₁
  refine (hrng (by omega) (((N : ℝ) + 1) ^ 4 * C₀) (by positivity) _ fun h₂ hh₂ ↦ ?_).trans_eq
    (by ring)
  rw [Finset.mem_range] at hh₂
  refine (hrng (by omega) (((N : ℝ) + 1) ^ 3 * C₀) (by positivity) _ fun p₁ hp₁ ↦ ?_).trans_eq
    (by ring)
  rw [Finset.mem_range] at hp₁
  refine (hrng (by omega) (((N : ℝ) + 1) ^ 2 * C₀) (by positivity) _ fun p₂ hp₂ ↦ ?_).trans_eq
    (by ring)
  rw [Finset.mem_range] at hp₂
  refine (hrng (by omega) (((N : ℝ) + 1) * C₀) (by positivity) _ fun m₁ hm₁ ↦ ?_).trans_eq
    (by ring)
  rw [Finset.mem_range] at hm₁
  refine hrng (by omega) C₀ (by positivity) _ fun m₂ hm₂ ↦ ?_
  rw [Finset.mem_range] at hm₂
  have hbd (a b c d m : ℕ) (ha : a + b < N) (hm : m ≤ N) (hc : c + d ≤ N) :
      ‖magnusSOpPt Y a b m (magnusSigmaAlg Y A_pt c d j)‖ ≤ B_S * C_σ :=
    (hS a b m _ ha hm).trans (mul_le_mul_of_nonneg_left (hσ c d hc j) hBS)
  exact norm_qTerm_le m₁ m₂ (mul_nonneg hBS hCσ)
    (hbd p₁ p₂ h₁ h₂ m₁ (by omega) (by omega) (by omega))
    (hbd (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) (i₁ - h₁) (i₂ - h₂) m₂ (by omega) (by omega) (by omega))
    (hbd p₁ p₂ (i₁ - h₁) (i₂ - h₂) m₁ (by omega) (by omega) (by omega))
    (hbd (q₁ - i₁ - p₁) (q₂ - i₂ - p₂) h₁ h₂ m₂ (by omega) (by omega) (by omega))

private lemma exists_uniform_bounds_magnusAlg (N : ℕ) {K M_A M_B : ℝ}
    (hK : 0 ≤ K) (hMA : 0 ≤ M_A) (hMB : 0 ≤ M_B) :
    ∃ C_σ C_μ : ℝ, 0 ≤ C_σ ∧ 0 ≤ C_μ ∧
      ∀ (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ)
        (B_pt : Matrix (Fin d) (Fin d) ℝ),
        (∀ j' k', 1 ≤ j' + k' → j' + k' < N → ‖Y j' k'‖ ≤ K) →
        (∀ j', ‖A_pt j'‖ ≤ M_A) → ‖B_pt‖ ≤ M_B →
        (∀ a b, a + b ≤ N → ∀ j, ‖magnusSigmaAlg Y A_pt a b j‖ ≤ C_σ) ∧
        (∀ a b, a + b ≤ N → ‖magnusMuAlg Y A_pt B_pt a b‖ ≤ C_μ) := by
  set B_S : ℝ := (2 * ((N : ℝ) + 1) * ((N : ℝ) + 1) * K + 1) ^ N
  set C_bern : ℝ := ∑ i ∈ Finset.range (N + 1), |(bernoulli i : ℝ)| / (i.factorial : ℝ)
  set C_σ : ℝ := C_bern * (B_S * M_A)
  set C_Q : ℝ := ((N : ℝ) + 1) ^ 8 * (3 * (B_S * C_σ) ^ 2)
  set C_μ : ℝ := C_bern * (B_S * M_B) +
    (2⁻¹ : ℝ) * (q : ℝ) * (C_bern * (((N : ℝ) + 1) ^ 2 * (B_S * C_Q)))
  have hBbase : 1 ≤ 2 * ((N : ℝ) + 1) * ((N : ℝ) + 1) * K + 1 := by
    linarith [show 0 ≤ 2 * ((N : ℝ) + 1) * ((N : ℝ) + 1) * K from by positivity]
  have hBS0 : 0 ≤ B_S := by positivity
  have hCb0 : 0 ≤ C_bern := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCσ0 : 0 ≤ C_σ := by positivity
  have hCQ0 : 0 ≤ C_Q := by positivity
  refine ⟨C_σ, C_μ, hCσ0, by positivity, fun Y A_pt B_pt hY hA hB ↦ ?_⟩
  have hS_bd (p₁ p₂ i : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) (hp : p₁ + p₂ < N) (hi : i ≤ N) :
      ‖magnusSOpPt Y p₁ p₂ i M‖ ≤ B_S * ‖M‖ := by
    refine (norm_magnusSOpPt_le p₁ p₂ i M hK fun j k h1 h2 ↦ hY j k h1 (by omega)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hp1 : (p₁ : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (by omega)
    have hp2 : (p₂ : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (by omega)
    have hmul : 2 * ((p₁ : ℝ) + 1) * ((p₂ : ℝ) + 1) * K ≤
        2 * ((N : ℝ) + 1) * ((N : ℝ) + 1) * K := by gcongr
    exact (pow_le_pow_left₀ (by positivity) (by linarith) i).trans (pow_le_pow_right₀ hBbase hi)
  have hσ_le (a b : ℕ) (hab : a + b ≤ N) (j : Fin q) : ‖magnusSigmaAlg Y A_pt a b j‖ ≤ C_σ := by
    rw [magnusSigmaAlg_def]; split_ifs
    · simpa using hCσ0
    · exact norm_sum_bern_le N (a + b) (by omega) _ (B_S * M_A) (fun i hi ↦
        (hS_bd (a - 1) b i (A_pt j) (by omega) (hi.le.trans hab)).trans
          (mul_le_mul_of_nonneg_left (hA j) hBS0)) (by positivity)
  have hQ_le {q₁ q₂ : ℕ} (hq : q₁ + q₂ ≤ N) (j : Fin q) : ‖magnusQAlg Y A_pt q₁ q₂ j‖ ≤ C_Q :=
    norm_magnusQAlg_le N hBS0 hCσ0 hS_bd hσ_le hq j
  refine ⟨hσ_le, fun a b hab ↦ ?_⟩
  rw [magnusMuAlg_def]; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · rw [norm_zero]; positivity
    · exact norm_sum_bern_le N (a + b) (by omega) _ (B_S * M_B) (fun i hi ↦
        (hS_bd a (b - 1) i B_pt (by omega) (hi.le.trans hab)).trans
          (mul_le_mul_of_nonneg_left hB hBS0)) (by positivity)
  · split_ifs
    · rw [norm_zero]; positivity
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hcard_Icc : ((Finset.Icc 2 a).card : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast (Nat.card_Icc 2 a ▸ Nat.sub_le (a + 1) 2).trans (by omega)
      have hcard_rng : ((Finset.range (b + 1)).card : ℝ) ≤ (N : ℝ) + 1 := by
        rw [Finset.card_range]; exact_mod_cast (by omega : b + 1 ≤ N + 1)
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
        norm_sum_bern_le N (a + b - 1) (by omega) _ (((N : ℝ) + 1) ^ 2 * (B_S * C_Q))
          (fun i hi ↦ (norm_sum_le_card_mul _ ((N : ℝ) + 1) (((N : ℝ) + 1) * (B_S * C_Q))
            hcard_Icc (fun q₁ hq₁ ↦ norm_sum_le_card_mul _ ((N : ℝ) + 1) (B_S * C_Q) hcard_rng
              (fun q₂ hq₂ ↦ by
                rw [Finset.mem_Icc] at hq₁; rw [Finset.mem_range] at hq₂
                exact (hS_bd (a - q₁) (b - q₂) i (magnusQAlg Y A_pt q₁ q₂ j) (by omega)
                  (hi.le.trans (by omega))).trans
                  (mul_le_mul_of_nonneg_left (hQ_le (by omega) j) hBS0)) (by positivity))
            (by positivity)).trans_eq (by ring)) (by positivity))) (by positivity)).trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma ae_bound_progToPredMatrix_of_isBounded [SFinite P] {T : ℝ≥0}
    {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hM : IsBoundedProgMatrixProcess ℱ P T M) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume.restrict (Icc 0 T),
      Matrix.matrixFrobNorm (progToPredMatrix ℱ M s ω) ≤ procFrobSupNorm P T M := by
  have hMp := hM; rw [isBoundedProgMatrixProcess_def] at hMp
  have hfin : eLpNormEssSup (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2))
      ((nnvolume.restrict (Icc 0 T)).prod P) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hMp.2.aestronglyMeasurable]; exact hMp.2.eLpNorm_lt_top.ne
  have hprod : ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Icc 0 T)).prod P),
      Matrix.matrixFrobNorm (progToPredMatrix ℱ M p.1 p.2) ≤ procFrobSupNorm P T M := by
    filter_upwards [progToPredMatrix_ae_eq_prod P T hMp.1,
      ae_le_eLpNormEssSup (f := fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2))
        (μ := (nnvolume.restrict (Icc 0 T)).prod P)] with ⟨s, ω⟩ heq hle
    dsimp only [Function.uncurry] at heq ⊢
    rw [heq, procFrobSupNorm_def, eLpNorm_exponent_top hMp.2.aestronglyMeasurable]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (by
      simpa [ENNReal.ofReal_eq_coe_nnreal (Matrix.matrixFrobNorm_nonneg _),
        Real.eNorm_eq_ofReal (Matrix.matrixFrobNorm_nonneg _)] using hle)
  have hms : MeasurableSet {p : ℝ≥0 × Ω |
      Matrix.matrixFrobNorm (progToPredMatrix ℱ M p.1 p.2) ≤ procFrobSupNorm P T M} :=
    measurableSet_le (Matrix.continuous_matrixFrobNorm.measurable.comp
      ((isStronglyPredictable_progToPredMatrix hMp.1).mono ℱ.predictable_le_prod).measurable)
      measurable_const
  exact (Measure.ae_ae_comm hms).mp ((Measure.ae_prod_iff_ae_ae hms).mp hprod)

private lemma exists_finset_continuous_bound (T : ℝ≥0)
    {Y : ℕ → ℕ → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, Continuous (Y p.1 p.2)) :
    ∃ K ≥ 0, ∀ p ∈ S, ∀ s ∈ Icc 0 T, ‖Y p.1 p.2 s‖ ≤ K := by
  classical induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert p S _ ih =>
    obtain ⟨K₁, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hS p (Finset.mem_insert_self p S)).continuousOn (s := Icc 0 T))
    obtain ⟨K₂, hK₂0, hK₂⟩ := ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    refine ⟨max (max K₁ 0) K₂, le_trans hK₂0 (le_max_right _ _), fun q hq s hs ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact (hK₁ s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hK₂ q hqS s hs).trans (le_max_right _ _)

private lemma locallyBrownianIntegrable_sigma_of_ae_continuous [SFinite P] (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    {Y : ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY_pred : ∀ j' k', IsStronglyPredictable ℱ (Y j' k'))
    (hY_cont : ∀ j' k', ∀ᵐ ω ∂P, Continuous (fun t ↦ Y j' k' t ω))
    (a b : ℕ) (j : Fin q) (r c : Fin d) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦
      (if s ≤ T then
        magnusSigmaAlg (fun j' k' ↦ predictableLeftSample (Y j' k') s ω)
          (fun j' ↦ progToPredMatrix ℱ (A j') s ω) a b j
      else 0) r c) := by
  have hpred_mat := isStronglyPredictable_magnusSigma_of_pred T
    (fun j' ↦ isBoundedProg_isProgressive (hA j')) hY_pred a b j
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦
      (if s ≤ T then
        magnusSigmaAlg (fun j' k' ↦ predictableLeftSample (Y j' k') s ω)
          (fun j' ↦ progToPredMatrix ℱ (A j') s ω) a b j
      else 0) r c) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (((continuous_apply c).comp (continuous_apply r)).comp_stronglyMeasurable hpred_mat)
  refine ⟨hpred, ?_⟩
  let M_A : ℝ := ∑ j' : Fin q, procFrobSupNorm P T (A j')
  have hMA0 : 0 ≤ M_A := Finset.sum_nonneg fun j' _ ↦ procFrobSupNorm_nonneg P T (A j')
  filter_upwards [ae_all_iff.mpr fun j' ↦ ae_bound_progToPredMatrix_of_isBounded (hA j'),
    ae_all_iff.mpr fun j' ↦ ae_all_iff.mpr fun k' ↦ hY_cont j' k'] with ω hA_bd hcY S
  obtain ⟨K, hK0, hK⟩ := exists_finset_continuous_bound T (Y := fun j' k' s ↦ Y j' k' s ω)
    (Finset.range (a + b) ×ˢ Finset.range (a + b)) fun p _ ↦ hcY p.1 p.2
  obtain ⟨C_σ, _, hCσ0, _, hbd⟩ :=
    exists_uniform_bounds_magnusAlg (d := d) (q := q) (a + b) hK0 hMA0 le_rfl
  have hfin : IsFiniteMeasure ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
    rw [comap_volume_restrict_Ioc_eq_nnvolume'' S, ← nnvolume_restrict_Iic_eq_Ioc'']
    exact isFiniteMeasure_nnvolume_restrict_Iic'' S
  refine (memLp_top_of_bound (((hpred.mono ℱ.predictable_le_prod).measurable.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable) C_σ ?_).mono_exponent le_top
  rw [comap_volume_restrict_Ioc_eq_nnvolume'' S]
  have hA_ae := ae_all_iff.mpr hA_bd; rw [ae_restrict_iff' measurableSet_Icc] at hA_ae
  filter_upwards [hA_ae.filter_mono (ae_mono Measure.restrict_le_self)] with s hAs
  by_cases hs : s ≤ T
  · have hAs' := hAs ⟨zero_le, hs⟩
    simp only [Function.comp_apply, Function.uncurry, id_eq, hs, ↓reduceIte]
    refine (Matrix.norm_apply_le_l2_opNorm _ r c).trans ?_
    refine (hbd (fun j' k' ↦ predictableLeftSample (Y j' k') s ω)
      (fun j' ↦ progToPredMatrix ℱ (A j') s ω) 0 (fun j' k' _ hjk ↦ ?_) (fun j' ↦ ?_)
      (by simp)).1 a b le_rfl j
    · rw [predictableLeftSample_eq_of_continuous (hcY j' k') s]
      exact hK (j', k') (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩) s ⟨zero_le, hs⟩
    · exact ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans (hAs' j')).trans
        (Finset.single_le_sum (f := fun j'' : Fin q ↦ procFrobSupNorm P T (A j''))
          (fun _ _ ↦ procFrobSupNorm_nonneg _ _ _) (Finset.mem_univ j'))
  · simp only [Function.comp_apply, Function.uncurry, id_eq, hs, ↓reduceIte, Matrix.zero_apply,
      norm_zero]; exact hCσ0

private lemma ae_integrableOn_mu_of_ae_continuous [SFinite P] (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {Y : ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY_sp : ∀ j' k', IsStronglyProgressive ℱ (Y j' k'))
    (hY_cont : ∀ j' k', ∀ᵐ ω ∂P, Continuous (fun t ↦ Y j' k' t ω)) (a b : ℕ) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      if s ≤ T then magnusMuAlg (fun j' k' ↦ Y j' k' s ω) (fun j' ↦ A j' s ω) (B s ω) a b
      else 0) (Iic T) nnvolume := by
  have hμ_sp := isStronglyProgressive_magnusMu_of_prog T
    (fun j' ↦ isBoundedProg_isProgressive (hA j')) (isBoundedProg_isProgressive hB) hY_sp a b
  have hμ_meas : Measurable (fun p : Iic T × Ω ↦
      if p.1.1 ≤ T then
        magnusMuAlg (fun j' k' ↦ Y j' k' p.1.1 p.2) (fun j' ↦ A j' p.1.1 p.2) (B p.1.1 p.2) a b
      else 0) := ((hμ_sp T).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T))).measurable
  let M_A : ℝ := ∑ j' : Fin q, procFrobSupNorm P T (A j')
  have hMA0 : 0 ≤ M_A := Finset.sum_nonneg fun j' _ ↦ procFrobSupNorm_nonneg P T (A j')
  have hMB0 : 0 ≤ procFrobSupNorm P T B := procFrobSupNorm_nonneg P T B
  have : IsFiniteMeasure (nnvolume.restrict (Iic T)) := isFiniteMeasure_nnvolume_restrict_Iic'' T
  filter_upwards [ae_all_iff.mpr fun j' ↦ ae_bound_progToPredMatrix_of_isBounded (hA j'),
    ae_bound_progToPredMatrix_of_isBounded hB,
    ae_all_iff.mpr fun j' ↦ ae_all_iff.mpr fun k' ↦ hY_cont j' k'] with ω hA_bd hB_bd hcY
  obtain ⟨K, hK0, hK⟩ := exists_finset_continuous_bound T (Y := fun j' k' s ↦ Y j' k' s ω)
    (Finset.range (a + b) ×ˢ Finset.range (a + b)) fun p _ ↦ hcY p.1 p.2
  obtain ⟨_, C_μ, _, _, hbd⟩ :=
    exists_uniform_bounds_magnusAlg (d := d) (q := q) (a + b) hK0 hMA0 hMB0
  have haesm : AEStronglyMeasurable (fun s : ℝ≥0 ↦
      if s ≤ T then magnusMuAlg (fun j' k' ↦ Y j' k' s ω) (fun j' ↦ A j' s ω) (B s ω) a b
      else 0) (nnvolume.restrict (Iic T)) := by
    let f : Iic T → Matrix (Fin d) (Fin d) ℝ := fun q ↦
      if q.1 ≤ T then
        magnusMuAlg (fun j' k' ↦ Y j' k' q.1 ω) (fun j' ↦ A j' q.1 ω) (B q.1 ω) a b else 0
    have hg_meas : Measurable (fun s : ℝ≥0 ↦ if s ≤ T then f ⟨min s T, min_le_right s T⟩ else 0) :=
      Measurable.ite measurableSet_Iic ((hμ_meas.comp (measurable_id.prodMk measurable_const)).comp
        ((measurable_id.min measurable_const).subtype_mk (h := fun _ ↦ min_le_right _ _)))
        measurable_const
    exact hg_meas.stronglyMeasurable.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Iic).mono fun s (hs : s ≤ T) ↦ by simp [f, hs])
  have hA_ae : ∀ᵐ s ∂nnvolume.restrict (Iic T),
      ∀ j', progToPredMatrix ℱ (A j') s ω = A j' s ω :=
    ae_all_iff.mpr fun j' ↦
      (progToPredMatrix_ae_eq_time (isBoundedProg_isProgressive (hA j')) ω).filter_mono
        (ae_mono Measure.restrict_le_self)
  have hB_ae : ∀ᵐ s ∂nnvolume.restrict (Iic T),
      progToPredMatrix ℱ B s ω = B s ω :=
    (progToPredMatrix_ae_eq_time (isBoundedProg_isProgressive hB) ω).filter_mono
      (ae_mono Measure.restrict_le_self)
  rw [show (Icc 0 T : Set ℝ≥0) = Iic T from Set.Icc_bot] at hA_bd hB_bd
  refine (integrable_const C_μ).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic, ae_all_iff.mpr hA_bd, hB_bd, hA_ae, hB_ae]
    with s hsT hAs_bd hBs_bd hAs_eq hBs_eq
  have hsT' : s ≤ T := hsT; simp only [hsT', ↓reduceIte]
  refine (hbd (fun j' k' ↦ Y j' k' s ω) (fun j' ↦ A j' s ω) (B s ω) (fun j' k' _ hjk ↦ ?_)
    (fun j' ↦ ?_) ?_).2 a b le_rfl
  · exact hK (j', k') (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩) s ⟨zero_le, hsT'⟩
  · rw [← hAs_eq j']
    exact ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans (hAs_bd j')).trans
      (Finset.single_le_sum (f := fun j'' : Fin q ↦ procFrobSupNorm P T (A j''))
        (fun _ _ ↦ procFrobSupNorm_nonneg _ _ _) (Finset.mem_univ j'))
  · rw [← hBs_eq]; exact (Matrix.l2_opNorm_le_matrixFrobNorm _).trans hBs_bd

private lemma continuous_matTimeIntegral_cutoff (T : ℝ≥0)
    {M : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} (hM_cut : ∀ s, T < s → M s = 0)
    (hM_int : IntegrableOn M (Iic T) nnvolume) :
    Continuous (fun t ↦ matTimeIntegral M t) := by
  have h_all : Integrable M nnvolume := by
    have hind : M = (Iic T).indicator M := by
      ext s r c; by_cases hs : s ≤ T
      · simp [Set.indicator_of_mem (Set.mem_Iic.mpr hs)]
      · simp [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hs), hM_cut s (lt_of_not_ge hs)]
    rw [hind]; exact (integrable_indicator_iff measurableSet_Iic).mpr hM_int
  refine continuous_pi_iff.mpr fun r ↦ continuous_pi_iff.mpr fun c ↦ ?_
  let entryCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X r c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hentry : Continuous (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, M s r c ∂nnvolume) :=
    continuous_integral_Ioc_of_forall_integrable fun _ ↦
      (entryCLM.integrable_comp h_all).integrableOn
  simpa only [matTimeIntegral_apply, nnvolume_restrict_Iic_eq_Ioc''] using hentry

private lemma ae_continuous_magnusBivPrefix (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hB : IsBoundedProgMatrixProcess ℱ P T B) :
    ∀ n a b, ∀ᵐ ω ∂P, Continuous (fun t ↦ magnusBivPrefix hW T A B n a b t ω)
  | 0, _, _ => Eventually.of_forall fun _ ↦ continuous_const
  | n + 1, a, b => by
    have := hW.isProbabilityMeasure; have ih := ae_continuous_magnusBivPrefix hW hc T hA hB n
    by_cases hab : a + b = n + 1
    · have heq : magnusBivPrefix hW T A B (n + 1) a b = fun t ω ↦
          matTimeIntegral (fun s ↦
            if s ≤ T then magnusMuAlg (fun j' k' ↦ magnusBivPrefix hW T A B n j' k' s ω)
              (fun j' ↦ A j' s ω) (B s ω) a b else 0) t +
          matLocalItoIntegral hW (fun j s ω' ↦ if s ≤ T then magnusSigmaAlg (fun j' k' ↦
            predictableLeftSample (magnusBivPrefix hW T A B n j' k') s ω')
            (fun j' ↦ progToPredMatrix ℱ (A j') s ω') a b j else 0) t ω := by
        funext t ω; simp only [magnusBivPrefix, hab, ↓reduceIte]
      rw [heq]
      have hsp_pre := isStronglyPredictable_magnusBivPrefix hW T
        (fun j ↦ isBoundedProg_isProgressive (hA j)) (isBoundedProg_isProgressive hB) n
      have hσ_lbi (j : Fin q) (r c : Fin d) :=
        locallyBrownianIntegrable_sigma_of_ae_continuous T hA hsp_pre ih a b j r c
      have hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ matLocalItoIntegral hW (fun j s ω' ↦
          if s ≤ T then magnusSigmaAlg (fun j' k' ↦
            predictableLeftSample (magnusBivPrefix hW T A B n j' k') s ω')
            (fun j' ↦ progToPredMatrix ℱ (A j') s ω') a b j else 0) t ω) := by
        filter_upwards [ae_all_iff.mpr fun r : Fin d ↦ ae_all_iff.mpr fun c : Fin d ↦
          hW.ae_continuous_multiLocalItoIntegral hc (fun j ↦ hσ_lbi j r c)] with ω hω
        exact continuous_pi_iff.mpr fun r ↦ continuous_pi_iff.mpr fun c ↦ by
          simpa only [matLocalItoIntegral_apply] using hω r c
      have hμ_int := ae_integrableOn_mu_of_ae_continuous T hA hB
        (fun j' k' ↦ (hsp_pre j' k').isStronglyProgressive) ih a b
      filter_upwards [hμ_int, hM_cont] with ω hμω hMω
      exact (continuous_matTimeIntegral_cutoff T
        (fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs)) hμω).add hMω
    · have heq : magnusBivPrefix hW T A B (n + 1) a b = magnusBivPrefix hW T A B n a b := by
        funext t ω; simp only [magnusBivPrefix, hab, ↓reduceIte]
      rw [heq]; exact ih a b

/-- Almost every sample path of `magnusBivTerm hW T A B a b` is continuous on `ℝ≥0` under
`IsBoundedProgMatrixProcess`. -/
theorem ae_continuous_magnusBivTerm (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (a b : ℕ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ magnusBivTerm hW T A B a b t ω) := by
  rw [magnusBivTerm_eq_prefix]; exact ae_continuous_magnusBivPrefix hW hc T hA hB (a + b) a b

/-- Every entry `(r, c)` of `magnusSigmaProc hW T A B a b j` belongs to
`LocallyBrownianIntegrable ℱ P` under `IsBoundedProgMatrixProcess`. -/
theorem locallyBrownianIntegrable_magnusSigmaProc (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hB : IsBoundedProgMatrixProcess ℱ P T B)
    (a b : ℕ) (j : Fin q) (r c : Fin d) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ magnusSigmaProc hW T A B a b j s ω r c) := by
  have := hW.isProbabilityMeasure
  exact locallyBrownianIntegrable_sigma_of_ae_continuous T hA
    (isStronglyPredictable_magnusBivTerm hW T (fun j' ↦ isBoundedProg_isProgressive (hA j'))
      (isBoundedProg_isProgressive hB)) (ae_continuous_magnusBivTerm hW hc T hA hB) a b j r c

/-- Almost every sample path of `magnusMuProc hW T A B a b` is Lebesgue integrable on `[0, T]`
under `IsBoundedProgMatrixProcess`. -/
theorem ae_integrableOn_magnusMuProc (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (a b : ℕ) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ magnusMuProc hW T A B a b s ω) (Iic T) nnvolume := by
  have := hW.isProbabilityMeasure
  exact ae_integrableOn_mu_of_ae_continuous T hA hB
    (fun j' k' ↦ (isStronglyPredictable_magnusBivTerm hW T
      (fun j ↦ isBoundedProg_isProgressive (hA j))
      (isBoundedProg_isProgressive hB) j' k').isStronglyProgressive)
    (ae_continuous_magnusBivTerm hW hc T hA hB) a b

/-- Every bivariate Magnus term vanishes at time `0` `P`-almost surely
(`\label{rem:initial_condition}`, `magnus_final.tex`, line 1438). -/
theorem ae_magnusBivTerm_zero_time (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (a b : ℕ) :
    ∀ᵐ ω ∂P, magnusBivTerm hW T A B a b 0 ω = 0 := by
  rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
    exact Eventually.of_forall fun ω ↦ magnusBivTerm_zero_zero hW T A B 0 ω
  · have h0_ae (r c : Fin d) := hW.multiLocalItoIntegral_zero_time_ae_eq hc
      fun j ↦ locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB a b j r c
    filter_upwards [ae_all_iff.mpr fun r : Fin d ↦ ae_all_iff.mpr fun c : Fin d ↦ h0_ae r c]
      with ω hω
    rw [magnusBivTerm_eq hW T A B hpos, matTimeIntegral_zero_time, zero_add]
    ext r c; rw [matLocalItoIntegral_apply]; exact hω r c

/-- Every homogeneous Magnus term vanishes at time `0` `P`-almost surely
(`\label{rem:initial_condition}`, `magnus_final.tex`, line 1442). -/
theorem ae_magnusTerm_zero_time (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (n : ℕ) :
    ∀ᵐ ω ∂P, magnusTerm hW T A B n 0 ω = 0 := by
  filter_upwards [ae_all_iff.mpr fun r : ℕ ↦
      ae_magnusBivTerm_zero_time hW hc T hA hB r (n - r)] with ω hω
  rw [magnusTerm_def]; exact Finset.sum_eq_zero fun r _ ↦ hω r

/-- Horizon invariance of `magnusBivTerm`: for horizons `T₁, T₂`, the recursive Magnus processes
agree `P`-almost surely simultaneously for all `t ≤ min T₁ T₂`. -/
theorem magnusBivTerm_congr_horizon (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T₁ T₂ : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA₁ : ∀ j, IsBoundedProgMatrixProcess ℱ P T₁ (A j)) (hB₁ : IsBoundedProgMatrixProcess ℱ P T₁ B)
    (hA₂ : ∀ j, IsBoundedProgMatrixProcess ℱ P T₂ (A j)) (hB₂ : IsBoundedProgMatrixProcess ℱ P T₂ B)
    (a b : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ min T₁ T₂,
      magnusBivTerm hW T₁ A B a b t ω = magnusBivTerm hW T₂ A B a b t ω := by
  have hstrong : ∀ n a b, a + b = n → ∀ᵐ ω ∂P, ∀ t ≤ min T₁ T₂,
      magnusBivTerm hW T₁ A B a b t ω = magnusBivTerm hW T₂ A B a b t ω := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro a b hab
      rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
      · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
        exact Eventually.of_forall fun ω t _ ↦ by simp
      · have hih : ∀ᵐ ω ∂P, ∀ j' k', j' + k' < a + b → ∀ s ≤ min T₁ T₂,
            magnusBivTerm hW T₁ A B j' k' s ω = magnusBivTerm hW T₂ A B j' k' s ω := by
          filter_upwards [ae_all_iff.mpr fun j' : ℕ ↦ ae_all_iff.mpr fun k' : ℕ ↦
              ae_all_iff.mpr fun hlt : j' + k' < a + b ↦
                ih (j' + k') (by omega) j' k' rfl] with ω hω j' k' hlt s hs
          exact hω j' k' hlt s hs
        have hcont₁ := ae_all_iff.mpr fun j' ↦ ae_all_iff.mpr fun k' ↦
          ae_continuous_magnusBivTerm hW hc T₁ hA₁ hB₁ j' k'
        have hcont₂ := ae_all_iff.mpr fun j' ↦ ae_all_iff.mpr fun k' ↦
          ae_continuous_magnusBivTerm hW hc T₂ hA₂ hB₂ j' k'
        let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (min T₁ T₂ : WithTop ℝ≥0)
        have hτ : IsStoppingTime ℱ τ := isStoppingTime_const ℱ (min T₁ T₂)
        have hσ_eq (r c : Fin d) := hW.multiLocalItoIntegral_congr_ae_eq hc
          (fun j ↦ (locallyBrownianIntegrable_magnusSigmaProc
            hW hc T₁ hA₁ hB₁ a b j r c).ite_le hτ)
          (fun j ↦ (locallyBrownianIntegrable_magnusSigmaProc
            hW hc T₂ hA₂ hB₂ a b j r c).ite_le hτ |>.isStronglyPredictable)
          (fun j _ ↦ by
            filter_upwards [hih, hcont₁, hcont₂] with ω hω hc1 hc2
            refine Eventually.of_forall fun s ↦ ?_
            by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
            · have hs_min : s ≤ min T₁ T₂ := WithTop.coe_le_coe.mp hs
              have hs₁ : s ≤ T₁ := hs_min.trans (min_le_left _ _)
              have hs₂ : s ≤ T₂ := hs_min.trans (min_le_right _ _)
              simp only [hs, ↓reduceIte, magnusSigmaProc_def, hs₁, hs₂]
              refine congrArg (fun X ↦ X r c) (magnusSigmaAlg_congr _ a b j fun j' k' _ hjk ↦ ?_)
              rw [predictableLeftSample_eq_of_continuous (hc1 j' k') s,
                predictableLeftSample_eq_of_continuous (hc2 j' k') s, hω j' k' hjk s hs_min]
            · simp only [hs, ↓reduceIte])
        have hstop₁ (r c : Fin d) := hW.stoppedProcess_multiLocalItoIntegral_indist hc
          (fun j ↦ locallyBrownianIntegrable_magnusSigmaProc hW hc T₁ hA₁ hB₁ a b j r c) hτ
        have hstop₂ (r c : Fin d) := hW.stoppedProcess_multiLocalItoIntegral_indist hc
          (fun j ↦ locallyBrownianIntegrable_magnusSigmaProc hW hc T₂ hA₂ hB₂ a b j r c) hτ
        filter_upwards [hih, ae_all_iff.mpr fun r : Fin d ↦ ae_all_iff.mpr fun c : Fin d ↦
            (hstop₁ r c).trans ((hσ_eq r c).trans (hstop₂ r c).symm)] with ω hω hMω t ht
        rw [magnusBivTerm_eq hW T₁ A B hpos, magnusBivTerm_eq hW T₂ A B hpos]
        congr 1
        · refine matTimeIntegral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)
          have hs_min : s ≤ min T₁ T₂ := hs.trans ht
          simp only [magnusMuProc_def, hs_min.trans (min_le_left _ _), ↓reduceIte,
            hs_min.trans (min_le_right _ _)]
          exact magnusMuAlg_congr _ _ a b fun j' k' _ hjk ↦ hω j' k' hjk s hs_min
        · ext r c
          have hm := hMω r c t
          have hle : (t : WithTop ℝ≥0) ≤ τ ω := WithTop.coe_le_coe.mpr ht
          simp only [stoppedProcess_eq_of_le hle, matLocalItoIntegral_apply] at hm ⊢
          exact hm
  exact hstrong (a + b) a b rfl

end WellDefinedness

/-! ### 4. Explicit Order 0–2 Magnus Formulas -/

section ExplicitOrders

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}

private lemma magnusSOpPt_one_zero (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : magnusSOpPt Y 1 0 1 M = matComm (Y 1 0) M := by
  rw [magnusSOpPt_succ]; simp [Finset.sum_range_succ]

private lemma magnusSOpPt_zero_one (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : magnusSOpPt Y 0 1 1 M = matComm (Y 0 1) M := by
  rw [magnusSOpPt_succ]; simp [Finset.sum_range_succ]

private lemma magnusSigmaAlg_two_zero (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (j : Fin q) :
    magnusSigmaAlg Y A_pt 2 0 j = (2⁻¹ : ℝ) • matComm (A_pt j) (Y 1 0) := by
  rw [magnusSigmaAlg_of_pos Y A_pt (by omega) 0 j, show (2 + 0 : ℕ) = 2 from rfl,
    Finset.sum_range_succ, Finset.sum_range_one, show (2 - 1 : ℕ) = 1 from rfl,
    magnusSOpPt_zero, magnusSOpPt_one_zero]
  simp only [bernoulli_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [matComm_anticomm (Y 1 0) (A_pt j), smul_neg, ← neg_smul]; norm_num

private lemma magnusSigmaAlg_one_one (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ) (j : Fin q) :
    magnusSigmaAlg Y A_pt 1 1 j = (2⁻¹ : ℝ) • matComm (A_pt j) (Y 0 1) := by
  rw [magnusSigmaAlg_of_pos Y A_pt (by omega) 1 j, show (1 + 1 : ℕ) = 2 from rfl,
    Finset.sum_range_succ, Finset.sum_range_one, show (1 - 1 : ℕ) = 0 from rfl,
    magnusSOpPt_zero, magnusSOpPt_zero_one]
  simp only [bernoulli_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [matComm_anticomm (Y 0 1) (A_pt j), smul_neg, ← neg_smul]; norm_num

private lemma ae_matLocalItoIntegral_zero (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      matLocalItoIntegral hW (0 : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) t ω = 0 := by
  have hM0 (r c : Fin d) : multiLocalItoIntegral hW (fun _ _ _ ↦ (0 : ℝ)) ≡ᵐ[P] 0 := by
    filter_upwards [ae_all_iff.mpr fun j ↦
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_indist (hc j)] with ω hω t
    simp only [multiLocalItoIntegral_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ hω j t
  filter_upwards [ae_all_iff.mpr fun r : Fin d ↦ ae_all_iff.mpr fun c : Fin d ↦ hM0 r c]
    with ω hω t
  ext r c; rw [matLocalItoIntegral_apply]; exact hω r c t

/-- Exact order-`(1, 0)` Magnus formula `\label{eq:Y10}` (`magnus_final.tex`, line 1453). -/
theorem magnusBivTerm_one_zero_eq (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    magnusBivTerm hW T A B 1 0 t ω =
      matLocalItoIntegral hW
        (fun j s ω' ↦ if s ≤ T then progToPredMatrix ℱ (A j) s ω' else 0) t ω := by
  rw [magnusBivTerm_eq hW T A B (by omega)]
  have hμ : (fun s ↦ magnusMuProc hW T A B 1 0 s ω) = 0 := by
    ext s r c; simp [magnusMuProc_def, magnusMuAlg_def]
  have hσ : magnusSigmaProc hW T A B 1 0 =
      fun j s ω' ↦ if s ≤ T then progToPredMatrix ℱ (A j) s ω' else 0 := by
    ext j s ω' r c; simp [magnusSigmaProc_def, magnusSigmaAlg_def, bernoulli_zero]
  rw [hμ, matTimeIntegral_zero, zero_add, hσ]

/-- Almost-sure order-`(1, 0)` Magnus formula `\label{eq:Y10}` (`magnus_final.tex`, line 1453). -/
theorem magnusBivTerm_one_zero_ae (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T A B 1 0 t ω =
      matLocalItoIntegral hW
        (fun j s ω' ↦ if s ≤ T then progToPredMatrix ℱ (A j) s ω' else 0) t ω :=
  Eventually.of_forall fun ω t _ ↦ magnusBivTerm_one_zero_eq hW T A B t ω

/-- Almost-sure order-`(0, 1)` Magnus formula `\label{eq:Y01}` (`magnus_final.tex`, line 1461). -/
theorem magnusBivTerm_zero_one_ae (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T A B 0 1 t ω = matTimeIntegral (fun s ↦ B s ω) t := by
  have h0 : magnusSigmaProc hW T A B 0 1 = 0 := by ext; simp
  filter_upwards [ae_matLocalItoIntegral_zero (d := d) hW hc] with ω hω t ht
  rw [magnusBivTerm_eq hW T A B (by omega), magnusBivTerm_eq_on_Iic hW T A B 0 1 ht, h0]
  have hμ : (fun s ↦ magnusMuAlg (fun j' k' ↦ magnusBivTerm hW T A B j' k' s ω)
      (fun j' ↦ A j' s ω) (B s ω) 0 1) = fun s ↦ B s ω := by
    ext s r c; simp [magnusMuAlg_def, bernoulli_zero]
  rw [hμ, hω t, add_zero]

private lemma ae_continuous_magnusBivTerm_one_zero (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ magnusBivTerm hW T A B 1 0 t ω) := by
  have := hW.isProbabilityMeasure
  have hσ_lbi (j : Fin q) (r c : Fin d) :
      LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ (if s ≤ T then progToPredMatrix ℱ (A j) s ω else 0) r c) := by
    have h0 := locallyBrownianIntegrable_sigma_of_ae_continuous T hA
      (Y := fun _ _ _ _ ↦ (0 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ Eventually.of_forall fun _ ↦ continuous_const)
      1 0 j r c
    simpa [magnusSigmaAlg_def, bernoulli_zero] using h0
  filter_upwards [ae_all_iff.mpr fun r : Fin d ↦ ae_all_iff.mpr fun c : Fin d ↦
      hW.ae_continuous_multiLocalItoIntegral hc (fun j ↦ hσ_lbi j r c)] with ω hω
  rw [show (fun t ↦ magnusBivTerm hW T A B 1 0 t ω) = fun t ↦ matLocalItoIntegral hW
      (fun j s ω' ↦ if s ≤ T then progToPredMatrix ℱ (A j) s ω' else 0) t ω from
    funext fun t ↦ magnusBivTerm_one_zero_eq hW T A B t ω]
  exact continuous_pi_iff.mpr fun r ↦ continuous_pi_iff.mpr fun c ↦ by
    simpa only [matLocalItoIntegral_apply] using hω r c

private lemma half_matLocalItoIntegral_ae (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {σ G : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hσ_eq : σ = fun j s ω ↦ (2⁻¹ : ℝ) • G j s ω)
    (hσ_lbi : ∀ j r c, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω r c)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      matLocalItoIntegral hW σ t ω = (2⁻¹ : ℝ) • matLocalItoIntegral hW G t ω := by
  have hG_lbi (j : Fin q) (r c : Fin d) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ G j s ω r c) := by
    rw [show (fun s ω ↦ G j s ω r c) = fun s ω ↦ 2 * σ j s ω r c from by
      funext s ω; rw [hσ_eq]; simp only [Matrix.smul_apply, smul_eq_mul]; ring]
    exact (hσ_lbi j r c).const_mul 2
  have hM (r c : Fin d) :=
    hW.multiLocalItoIntegral_const_mul_indist hc (2⁻¹ : ℝ) fun j ↦ hG_lbi j r c
  filter_upwards [ae_all_iff.mpr fun r : Fin d ↦ ae_all_iff.mpr fun c : Fin d ↦ hM r c]
    with ω hω t
  rw [hσ_eq]; ext r c; have hr := hω r c t
  simp only [matLocalItoIntegral_apply, Matrix.smul_apply, smul_eq_mul] at hr ⊢; exact hr

/-- Almost-sure order-`(2, 0)` Magnus formula `\label{eq:Y20}` (`magnus_final.tex`, line 1468). -/
theorem magnusBivTerm_two_zero_ae (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T A B 2 0 t ω =
      -(2⁻¹ : ℝ) • matTimeIntegral (fun s ↦ ∑ j : Fin q, A j s ω ^ 2) t +
        (2⁻¹ : ℝ) • matLocalItoIntegral hW (fun j s ω' ↦
          if s ≤ T then matComm (progToPredMatrix ℱ (A j) s ω')
            (predictableLeftSample (magnusBivTerm hW T A B 1 0) s ω') else 0) t ω := by
  have := hW.isProbabilityMeasure
  let Y10 := magnusBivTerm hW T A B 1 0
  have hY10_pred : IsStronglyPredictable ℱ Y10 := by
    rw [show Y10 = matLocalItoIntegral hW
        (fun j s ω' ↦ if s ≤ T then progToPredMatrix ℱ (A j) s ω' else 0) from
      funext fun t ↦ funext fun ω ↦ magnusBivTerm_one_zero_eq hW T A B t ω]
    exact isStronglyPredictable_matLocalItoIntegral hW _
  let G : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j s ω' ↦
    if s ≤ T then matComm (progToPredMatrix ℱ (A j) s ω') (predictableLeftSample Y10 s ω') else 0
  have hσ_eq : magnusSigmaProc hW T A B 2 0 = fun j s ω' ↦ (2⁻¹ : ℝ) • G j s ω' := by
    funext j s ω'; dsimp only [magnusSigmaProc, G]; split_ifs
    · exact magnusSigmaAlg_two_zero _ _ j
    · simp
  have hσ_lbi (j : Fin q) (r c : Fin d) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ magnusSigmaProc hW T A B 2 0 j s ω r c) := by
    have h_lbi := locallyBrownianIntegrable_sigma_of_ae_continuous T hA
      (Y := fun j' k' ↦ if j' = 1 ∧ k' = 0 then Y10 else 0)
      (fun j' k' ↦ by split_ifs <;> [exact hY10_pred; exact stronglyMeasurable_const])
      (fun j' k' ↦ by
        split_ifs
        · exact ae_continuous_magnusBivTerm_one_zero hW hc T hA B
        · exact Eventually.of_forall fun _ ↦ continuous_const) 2 0 j r c
    rwa [show (fun s ω ↦ (if s ≤ T then magnusSigmaAlg (fun j' k' ↦ predictableLeftSample
          (if j' = 1 ∧ k' = 0 then Y10 else 0) s ω)
        (fun j' ↦ progToPredMatrix ℱ (A j') s ω) 2 0 j else 0) r c) =
        fun s ω ↦ magnusSigmaProc hW T A B 2 0 j s ω r c from by
      funext s ω; simp only [magnusSigmaProc_def]; split_ifs
      · rw [magnusSigmaAlg_two_zero, magnusSigmaAlg_two_zero]; simp [Y10]
      · rfl] at h_lbi
  filter_upwards [half_matLocalItoIntegral_ae hW hc hσ_eq hσ_lbi] with ω hω t ht
  rw [magnusBivTerm_eq hW T A B (by omega), magnusBivTerm_eq_on_Iic hW T A B 2 0 ht]
  have hμ : (fun s ↦ magnusMuAlg (fun j' k' ↦ magnusBivTerm hW T A B j' k' s ω)
      (fun j' ↦ A j' s ω) (B s ω) 2 0) = fun s ↦ -(2⁻¹ : ℝ) • ∑ j : Fin q, A j s ω ^ 2 := by
    funext s; rw [magnusMuAlg_def]
    simp only [show ¬ (2 < 2) by omega, show (2 + 0 - 1 : ℕ) = 1 from rfl, Nat.zero_add,
      Finset.range_one, Finset.sum_singleton, bernoulli_zero, Rat.cast_one, Nat.factorial_zero,
      Nat.cast_one, div_one, one_smul, Finset.Icc_self, Nat.sub_self, magnusSOpPt_zero,
      and_self, ↓reduceIte, zero_sub]
    rw [← neg_smul]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [magnusQAlg_def]
    simp only [Finset.Icc_self, Nat.sub_self, Nat.sub_zero, Nat.zero_add, Finset.range_one,
      Finset.sum_singleton, magnusSOpPt_zero, and_self, ↓reduceIte,
      magnusSigmaAlg_of_pos _ _ (by omega : 0 < 1) 0 j, bernoulli_zero, Rat.cast_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_smul, one_div, inv_one,
      matComm_self, smul_zero, add_zero, sq]
  rw [hμ, matTimeIntegral_smul, hω t]

/-- Almost-sure order-`(1, 1)` Magnus formula `\label{eq:Y11}` (`magnus_final.tex`, line 1477). -/
theorem magnusBivTerm_one_one_ae (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hB : IsBoundedProgMatrixProcess ℱ P T B) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T A B 1 1 t ω =
      (2⁻¹ : ℝ) • matTimeIntegral (fun s ↦ matComm (B s ω) (magnusBivTerm hW T A B 1 0 s ω)) t +
        (2⁻¹ : ℝ) • matLocalItoIntegral hW (fun j s ω' ↦
          if s ≤ T then matComm (progToPredMatrix ℱ (A j) s ω')
            (predictableLeftSample (magnusBivTerm hW T A B 0 1) s ω') else 0) t ω := by
  let G : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j s ω' ↦ if s ≤ T then
    matComm (progToPredMatrix ℱ (A j) s ω')
      (predictableLeftSample (magnusBivTerm hW T A B 0 1) s ω') else 0
  have hσ_eq : magnusSigmaProc hW T A B 1 1 = fun j s ω' ↦ (2⁻¹ : ℝ) • G j s ω' := by
    funext j s ω'; dsimp only [magnusSigmaProc, G]; split_ifs
    · exact magnusSigmaAlg_one_one _ _ j
    · simp
  filter_upwards [half_matLocalItoIntegral_ae hW hc hσ_eq
      (locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB 1 1)] with ω hω t ht
  rw [magnusBivTerm_eq hW T A B (by omega), magnusBivTerm_eq_on_Iic hW T A B 1 1 ht]
  have hμ : (fun s ↦ magnusMuAlg (fun j' k' ↦ magnusBivTerm hW T A B j' k' s ω)
      (fun j' ↦ A j' s ω) (B s ω) 1 1) =
      fun s ↦ (2⁻¹ : ℝ) • matComm (B s ω) (magnusBivTerm hW T A B 1 0 s ω) := by
    funext s; rw [magnusMuAlg_def]
    simp only [one_ne_zero, ↓reduceIte, show (1 : ℕ) < 2 by omega, sub_zero,
      show (1 + 1 : ℕ) = 2 from rfl, Finset.sum_range_succ, Nat.sub_self,
      magnusSOpPt_zero, bernoulli_one, Nat.factorial_one, Nat.cast_one, div_one,
      magnusSOpPt_one_zero]
    rw [matComm_anticomm (magnusBivTerm hW T A B 1 0 s ω) (B s ω), smul_neg, ← neg_smul]; norm_num
  rw [hμ, matTimeIntegral_smul, hω t]

/-- Almost-sure order-`(0, 2)` Magnus formula `\label{eq:Y02}` (`magnus_final.tex`, line 1489). -/
theorem magnusBivTerm_zero_two_ae (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T A B 0 2 t ω =
      (2⁻¹ : ℝ) • matTimeIntegral (fun s ↦ matComm (B s ω) (magnusBivTerm hW T A B 0 1 s ω)) t := by
  have h0 : magnusSigmaProc hW T A B 0 2 = 0 := by ext; simp
  filter_upwards [ae_matLocalItoIntegral_zero (d := d) hW hc] with ω hω t ht
  rw [magnusBivTerm_eq hW T A B (by omega), magnusBivTerm_eq_on_Iic hW T A B 0 2 ht, h0]
  have hμ : (fun s ↦ magnusMuAlg (fun j' k' ↦ magnusBivTerm hW T A B j' k' s ω)
      (fun j' ↦ A j' s ω) (B s ω) 0 2) =
      fun s ↦ (2⁻¹ : ℝ) • matComm (B s ω) (magnusBivTerm hW T A B 0 1 s ω) := by
    funext s; rw [magnusMuAlg_def]
    simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, show (0 : ℕ) < 2 by omega, sub_zero,
      show (2 - 1 : ℕ) = 1 from rfl, Finset.sum_range_succ, magnusSOpPt_zero,
      bernoulli_one, Nat.factorial_one, Nat.cast_one, div_one, magnusSOpPt_zero_one]
    rw [matComm_anticomm (magnusBivTerm hW T A B 0 1 s ω) (B s ω), smul_neg, ← neg_smul]; norm_num
  rw [hμ, matTimeIntegral_smul, hω t, add_zero]

end ExplicitOrders

end Papers.arxiv_2001_01098

end
end
