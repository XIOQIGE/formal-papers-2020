module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.Concentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.HasLaw

/-!
# Section 2 Positive Detection Results (Gaussian Wigner and Erdős–Rényi QAP Tests)

Positive (achievability) parts of Theorem 1 (`thm:gw`, Section 2.1) and Theorem 2 (`thm:er`,
Section 2.2) of *Testing Correlation of Unlabeled Random Graphs* (Wu, Xu, Yu, `arXiv:2008.10097`):
1. **Stirling upper bound and QAP test statistics**: `(n ! : ℝ) ≤ exp (1 + n * log n - n +
   (1 / 2) * log n)` (`factorial_le_exp_stirling`), `unlabeledQapStat`, `symQapStat`,
   `unlabeledSymQapStat`, `erQapStat`, and `unlabeledErQapStat`.
2. **Theorem 1 positive part (`thm:gw`, `eq:1upperbound`, `main.tex:955-963, 2338-2382`)**:
   product-Gaussian MGF `(√(1 - t ^ 2))⁻¹` (`mgf_mul_gaussianReal`), null Chernoff + union bound,
   planted Hanson–Wright tail bound, explicit strong detection via `qapStat` / `symQapStat`, and
   `probTvDist → 1` for both labeled and unlabeled observation models.
3. **Theorem 2 positive part (`thm:er`, `eq:2upperbound`, `main.tex:1000-1006, 2679-2770`)**:
   at equality `m * p * s₀^2 * (log (1 / p) - 1 + p) = n * log n`, explicit strong detection via
   `erQapStat` and `unlabeledErQapStat`, and for general `s n` above threshold, `probTvDist → 1`
   and existence of strong detection tests via subsampling monotonicity.

## Main declarations

- `factorial_le_exp_stirling`, `unlabeledQapStat`, `symQapStat`, `unlabeledSymQapStat`,
  `erQapStat`, `unlabeledErQapStat`, `mgf_mul_gaussianReal`.
- `achievesStrongDetection_qapStat_gaussian`, `achievesStrongDetection_unlabeledQapStat_gaussian`,
  `achievesStrongDetection_symQapStat_gaussian`,
  `achievesStrongDetection_unlabeledSymQapStat_gaussian`,
  `tendsto_probTvDist_gaussianPlanted_one`, `tendsto_probTvDist_gaussianUnlabeledPlanted_one`.
- `achievesStrongDetection_erQapStat_eq`, `achievesStrongDetection_unlabeledErQapStat_eq`,
  `tendsto_probTvDist_erPlanted_one`, `tendsto_probTvDist_erUnlabeledPlanted_one`,
  `exists_achievesStrongDetection_er`, `exists_achievesStrongDetection_erUnlabeled`.

## Source correspondence

Source: `main.tex` (, ,
, , `main.tex:2338-2382`, ,
, , , `main.tex:2679-2770`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

/-! ### 1. Stirling Upper Bound and Labeled/Unlabeled QAP Test Statistics -/

section SetupAndStirling

/-- **Effective Stirling upper bound** (`main.tex:2377`, `2746`): for every `1 ≤ n`,
`(n ! : ℝ) ≤ exp (1 + n * log n - n + (1 / 2) * log n)`. -/
theorem factorial_le_exp_stirling {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      Real.exp (1 + (n : ℝ) * Real.log n - (n : ℝ) + (1 / 2 : ℝ) * Real.log n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  set N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hle : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hle
  have hden : 0 < √(2 * N) * (N / Real.exp 1) ^ (m + 1) := by positivity
  have hfac : ((m + 1).factorial : ℝ) ≤ Real.exp 1 * √N * (N / Real.exp 1) ^ (m + 1) := by
    refine ((div_le_iff₀ hden).mp hle).trans_eq ?_
    rw [Real.sqrt_mul zero_le_two N]
    have hs2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hs2]
  refine hfac.trans_eq ?_
  have hsqN : √N = Real.exp ((1 / 2 : ℝ) * Real.log N) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN]; ring_nf
  have hpow : (N / Real.exp 1) ^ (m + 1) = Real.exp (N * (Real.log N - 1)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hN (Real.exp_pos 1)),
      Real.log_div hN.ne' (Real.exp_pos 1).ne', Real.log_exp]
    congr 1; dsimp [N]; ring
  rw [hsqN, hpow, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma qapStat_eq_sup' (V : Type*) [Fintype V] [DecidableEq V] (A B : OffDiagSym2 V → ℝ) :
    qapStat V A B = Finset.univ.sup' Finset.univ_nonempty
      (fun π : Equiv.Perm V ↦ ∑ e : OffDiagSym2 V, A e * B (graphEdgePerm π e)) := by
  rw [qapStat_def]
  exact le_antisymm
    (ciSup_le fun π ↦ Finset.le_sup'
      (fun σ : Equiv.Perm V ↦ ∑ e : OffDiagSym2 V, A e * B (graphEdgePerm σ e))
      (Finset.mem_univ π))
    (Finset.sup'_le _ _ fun π _ ↦ le_ciSup
      (Finite.bddAbove_range
        (fun σ : Equiv.Perm V ↦ ∑ e : OffDiagSym2 V, A e * B (graphEdgePerm σ e))) π)

theorem sum_mul_le_qapStat {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (A B : OffDiagSym2 V → ℝ) :
    (∑ e : OffDiagSym2 V, A e * B (graphEdgePerm π e)) ≤ qapStat V A B := by
  rw [qapStat_def]; exact le_ciSup (Finite.bddAbove_range
    (fun σ : Equiv.Perm V ↦ ∑ e : OffDiagSym2 V, A e * B (graphEdgePerm σ e))) π

private lemma two_mul_choose_two_real {n : ℕ} (hn : 1 ≤ n) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h := congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two n)
  push_cast at h; rw [Nat.cast_sub hn, Nat.cast_one] at h; exact h

private lemma bind_uniform_measureReal_le {V Ω : Type*} [Finite V]
    [MeasurableSpace Ω] [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {κ : Equiv.Perm V → Measure Ω} [∀ π, IsProbabilityMeasure (κ π)]
    {E : Set Ω} (hE : MeasurableSet E) {B : ℝ} (hB : 0 ≤ B) (hκ : ∀ π, (κ π).real E ≤ B) :
    ((Equiv.Perm.uniformMeasure V).bind κ).real E ≤ B := by
  have hbind : ((Equiv.Perm.uniformMeasure V).bind κ) E ≤ ENNReal.ofReal B := by
    rw [Measure.bind_apply hE (measurable_of_finite _).aemeasurable]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal B) fun π ↦ ?_).trans ?_
    · rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal (hκ π)
    · rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbind).trans_eq (ENNReal.toReal_ofReal hB)

theorem ge_qapStat_eq_iUnion {V : Type*} [Fintype V] [DecidableEq V] (τ : ℝ) :
    {p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) | τ ≤ qapStat V p.1 p.2} =
      ⋃ π : Equiv.Perm V, {p | τ ≤ ∑ e : OffDiagSym2 V, p.1 e * p.2 (graphEdgePerm π e)} := by
  ext ⟨A, B⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  refine ⟨fun hτ ↦ ?_, fun ⟨π, hπ⟩ ↦ hπ.trans (sum_mul_le_qapStat π A B)⟩
  rw [qapStat_eq_sup'] at hτ
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun σ : Equiv.Perm V ↦ ∑ e : OffDiagSym2 V, A e * B (graphEdgePerm σ e))
  exact ⟨π, hπ ▸ hτ⟩

theorem continuous_qapStat (V : Type*) [Fintype V] [DecidableEq V] :
    Continuous (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦ qapStat V p.1 p.2) := by
  have h : (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦ qapStat V p.1 p.2) =
      Finset.univ.sup' Finset.univ_nonempty fun π p ↦
        ∑ e : OffDiagSym2 V, p.1 e * p.2 (graphEdgePerm π e) := by
    ext p; rw [qapStat_eq_sup', Finset.sup'_apply]
  rw [h]; exact Finset.sup'_induction Finset.univ_nonempty
    (f := fun (π : Equiv.Perm V) (p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) ↦
      ∑ e : OffDiagSym2 V, p.1 e * p.2 (graphEdgePerm π e))
    (p := fun g ↦ Continuous g) (fun _ hg₁ _ hg₂ ↦ hg₁.sup hg₂) fun π _ ↦ by fun_prop

@[fun_prop]
theorem measurable_qapStat_pair (V : Type*) [Fintype V] [DecidableEq V] :
    Measurable (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦ qapStat V p.1 p.2) :=
  (continuous_qapStat V).measurable

/-- Unlabeled Gaussian QAP test statistic lifted to `UnlabeledGraph V ℝ × UnlabeledGraph V ℝ`. -/
noncomputable def unlabeledQapStat (V : Type*) [Fintype V] [DecidableEq V]
    (u : UnlabeledGraph V ℝ × UnlabeledGraph V ℝ) : ℝ :=
  Quotient.lift₂ (qapStat V) (fun _ _ _ _ h₁ h₂ ↦ by
    obtain ⟨σ₁, rfl⟩ := h₁; obtain ⟨σ₂, rfl⟩ := h₂; exact qapStat_relabelGraph σ₁ σ₂ _ _) u.1 u.2

@[simp, grind =]
theorem unlabeledQapStat_mk (V : Type*) [Fintype V] [DecidableEq V] (A B : OffDiagSym2 V → ℝ) :
    unlabeledQapStat V (toUnlabeledGraph A, toUnlabeledGraph B) = qapStat V A B := by
  unfold unlabeledQapStat; rfl

@[fun_prop]
theorem measurable_unlabeledQapStat (V : Type*) [Fintype V] [DecidableEq V] :
    Measurable (unlabeledQapStat V) := by
  unfold unlabeledQapStat
  exact measurable_unlabeledLift₂_of_continuous (qapStat V) (fun _ _ _ _ h₁ h₂ ↦ by
    obtain ⟨σ₁, rfl⟩ := h₁; obtain ⟨σ₂, rfl⟩ := h₂; exact qapStat_relabelGraph σ₁ σ₂ _ _)
    (continuous_qapStat V)

/-- Sign-symmetrized QAP test statistic `max (qapStat V A B) (qapStat V A (-B))` achieving strong
detection for arbitrary sign of `ρ` (`|ρ|^2 ≥ 4 log n / (n - 1)`). -/
noncomputable def symQapStat (V : Type*) [Fintype V] [DecidableEq V]
    (p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) : ℝ :=
  max (qapStat V p.1 p.2) (qapStat V p.1 (-p.2))

theorem symQapStat_def (V : Type*) [Fintype V] [DecidableEq V]
    (p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :
    symQapStat V p = max (qapStat V p.1 p.2) (qapStat V p.1 (-p.2)) := by unfold symQapStat; rfl

theorem symQapStat_relabelGraph {V : Type*} [Fintype V] [DecidableEq V]
    (σ₁ σ₂ : Equiv.Perm V) (A B : OffDiagSym2 V → ℝ) :
    symQapStat V (relabelGraph σ₁ A, relabelGraph σ₂ B) = symQapStat V (A, B) := by
  rw [symQapStat_def, symQapStat_def, show -(relabelGraph σ₂ B) = relabelGraph σ₂ (-B) from rfl,
    qapStat_relabelGraph, qapStat_relabelGraph]

theorem continuous_symQapStat (V : Type*) [Fintype V] [DecidableEq V] :
    Continuous (symQapStat V) :=
  (continuous_qapStat V).sup
    ((continuous_qapStat V).comp (continuous_fst.prodMk continuous_snd.neg))

@[fun_prop]
theorem measurable_symQapStat (V : Type*) [Fintype V] [DecidableEq V] :
    Measurable (symQapStat V) := (continuous_symQapStat V).measurable

/-- Unlabeled sign-symmetrized QAP test statistic. -/
noncomputable def unlabeledSymQapStat (V : Type*) [Fintype V] [DecidableEq V]
    (u : UnlabeledGraph V ℝ × UnlabeledGraph V ℝ) : ℝ :=
  Quotient.lift₂ (fun A B ↦ symQapStat V (A, B)) (fun _ _ _ _ h₁ h₂ ↦ by
    obtain ⟨σ₁, rfl⟩ := h₁; obtain ⟨σ₂, rfl⟩ := h₂; exact symQapStat_relabelGraph σ₁ σ₂ _ _) u.1 u.2

@[simp, grind =]
theorem unlabeledSymQapStat_mk (V : Type*) [Fintype V] [DecidableEq V] (A B : OffDiagSym2 V → ℝ) :
    unlabeledSymQapStat V (toUnlabeledGraph A, toUnlabeledGraph B) = symQapStat V (A, B) := by
  unfold unlabeledSymQapStat; rfl

@[fun_prop]
theorem measurable_unlabeledSymQapStat (V : Type*) [Fintype V] [DecidableEq V] :
    Measurable (unlabeledSymQapStat V) := by
  unfold unlabeledSymQapStat
  exact measurable_unlabeledLift₂_of_continuous (fun A B ↦ symQapStat V (A, B))
    (fun _ _ _ _ h₁ h₂ ↦ by
      obtain ⟨σ₁, rfl⟩ := h₁; obtain ⟨σ₂, rfl⟩ := h₂; exact symQapStat_relabelGraph σ₁ σ₂ _ _)
    (continuous_symQapStat V)

/-- Real `{0, 1}` edge-indicator coercion of a Boolean graph `OffDiagSym2 V → Bool`. -/
def boolToRealGraph {V : Type*} (A : OffDiagSym2 V → Bool) : OffDiagSym2 V → ℝ :=
  fun e ↦ if A e then 1 else 0

@[simp, grind =]
theorem boolToRealGraph_relabelGraph {V : Type*} (σ : Equiv.Perm V) (A : OffDiagSym2 V → Bool) :
    boolToRealGraph (relabelGraph σ A) = relabelGraph σ (boolToRealGraph A) := by
  unfold boolToRealGraph; rfl

/-- Erdős–Rényi QAP overlap statistic `max_π ∑_e 1_{A_e} 1_{B_{π(e)}}` (`eq:QAP_test`). -/
noncomputable def erQapStat (V : Type*) [Fintype V] [DecidableEq V]
    (p : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) : ℝ :=
  qapStat V (boolToRealGraph p.1) (boolToRealGraph p.2)

theorem erQapStat_def (V : Type*) [Fintype V] [DecidableEq V]
    (p : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    erQapStat V p = qapStat V (boolToRealGraph p.1) (boolToRealGraph p.2) := by
  unfold erQapStat; rfl

@[fun_prop]
theorem measurable_erQapStat (V : Type*) [Fintype V] [DecidableEq V] :
    Measurable (erQapStat V) := measurable_of_finite _

/-- Unlabeled Erdős–Rényi QAP overlap statistic on `UnlabeledGraph V Bool × UnlabeledGraph V Bool`.
-/
noncomputable def unlabeledErQapStat (V : Type*) [Fintype V] [DecidableEq V]
    (u : UnlabeledGraph V Bool × UnlabeledGraph V Bool) : ℝ :=
  Quotient.lift₂ (fun A B ↦ erQapStat V (A, B)) (fun _ _ _ _ h₁ h₂ ↦ by
    obtain ⟨σ₁, rfl⟩ := h₁; obtain ⟨σ₂, rfl⟩ := h₂
    rw [erQapStat_def, erQapStat_def, boolToRealGraph_relabelGraph, boolToRealGraph_relabelGraph,
      qapStat_relabelGraph]) u.1 u.2

@[simp, grind =]
theorem unlabeledErQapStat_mk (V : Type*) [Fintype V] [DecidableEq V]
    (A B : OffDiagSym2 V → Bool) :
    unlabeledErQapStat V (toUnlabeledGraph A, toUnlabeledGraph B) = erQapStat V (A, B) := by
  unfold unlabeledErQapStat; rfl

@[fun_prop]
theorem measurable_unlabeledErQapStat (V : Type*) [Fintype V] [DecidableEq V] :
    Measurable (unlabeledErQapStat V) := measurable_unlabeledPair_of_finite _

end SetupAndStirling

/-! ### 2. Positive Part of Theorem 1: Gaussian Wigner Model (`thm:gw`, Section 2.1) -/

section GaussianPositive

private lemma integrable_exp_mul_sq_gaussianReal {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun y : ℝ ↦ Real.exp (a * y ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ by simp [gaussianPDF])]
  have hb : 0 < 1 / 2 - a := sub_pos.mpr ha
  have hfn : (fun y : ℝ ↦ Real.exp (a * y ^ 2) * (gaussianPDF 0 1 y).toReal) =
      fun y ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * y ^ 2) := by
    ext y; rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_comm (Real.exp (a * y ^ 2)), mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hfn]; exact (integrable_exp_neg_mul_sq hb).const_mul _

private lemma integral_exp_mul_sq_gaussianReal {a : ℝ} (ha : a < 1 / 2) :
    ∫ y : ℝ, Real.exp (a * y ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * a))⁻¹ := by
  have hb : 0 < 1 / 2 - a := sub_pos.mpr ha
  have h12a : 0 < 1 - 2 * a := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hfn : (fun y : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * Real.exp (a * y ^ 2)) =
      fun y ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * y ^ 2) := by
    ext y; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hfn, integral_const_mul, integral_gaussian (1 / 2 - a),
    show Real.pi / (1 / 2 - a) = (2 * Real.pi) / (1 - 2 * a) by field_simp [hb.ne', h12a.ne'],
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hs0 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs1 : √(1 - 2 * a) ≠ 0 := (Real.sqrt_pos.mpr h12a).ne'
  field_simp [hs0, hs1]

private lemma integrable_exp_mul_prod_gaussianReal {t : ℝ} (ht : |t| < 1) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have ha : |t| / 2 < 1 / 2 := by linarith
  have hint_half := integrable_exp_mul_sq_gaussianReal ha
  have hdom : Integrable
      (fun p : ℝ × ℝ ↦ Real.exp ((|t| / 2) * p.1 ^ 2) * Real.exp ((|t| / 2) * p.2 ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hint_half.mul_prod hint_half
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hle : t * (p.1 * p.2) ≤ |t| * (|p.1| * |p.2|) := by
    simpa only [abs_mul] using le_abs_self (t * (p.1 * p.2))
  nlinarith [abs_nonneg t, sq_nonneg (|p.1| - |p.2|), sq_abs p.1, sq_abs p.2]

/-- **Exact MGF of the product of two independent standard Gaussians** (`eq:MGF_XY`,
`main.tex:2366-2367`): for `|t| < 1`, `E[exp (t * X * Y)] = (√(1 - t ^ 2))⁻¹`. -/
theorem mgf_mul_gaussianReal {t : ℝ} (ht : |t| < 1) :
    ∫ p : ℝ × ℝ, Real.exp (t * (p.1 * p.2))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = (√(1 - t ^ 2))⁻¹ := by
  rw [integral_prod _ (integrable_exp_mul_prod_gaussianReal ht)]
  have hinner (x : ℝ) : ∫ y : ℝ, Real.exp (t * (x * y)) ∂gaussianReal 0 1 =
      Real.exp ((t ^ 2 / 2) * x ^ 2) := by
    have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (t * x)
    dsimp only [mgf, id_eq] at hmgf
    simp only [NNReal.coe_one, zero_mul, zero_add, one_mul, mul_assoc] at hmgf
    rw [hmgf]; congr 1; ring
  simp_rw [hinner]
  have ht2 : t ^ 2 / 2 < 1 / 2 := by nlinarith [sq_abs t, abs_nonneg t]
  rw [integral_exp_mul_sq_gaussianReal ht2]; congr 2; ring

private lemma gaussianNull_sum_mul_tail {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (τ : ℝ) :
    (gaussianNullMeasure V).real
        {p | τ ≤ ∑ e : OffDiagSym2 V, p.1 e * p.2 (graphEdgePerm π e)} ≤
      Real.exp (-((Fintype.card (OffDiagSym2 V) : ℝ) / 2) * Real.log (1 - t ^ 2) - t * τ) := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  set N := gaussianReal 0 1
  set M_N := Measure.pi fun _ : OffDiagSym2 V ↦ N
  have hrel_B : M_N.map (relabelGraph π) = M_N := by
    have hfn : (relabelGraph π : (OffDiagSym2 V → ℝ) → (OffDiagSym2 V → ℝ)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : OffDiagSym2 V ↦ ℝ) (graphEdgePerm π)⁻¹) := by
      ext W e; change W (graphEdgePerm π e) = _
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]; rfl
    rw [hfn]; exact (measurePreserving_piCongrLeft (fun _ ↦ N) (graphEdgePerm π)⁻¹).map_eq
  let φ := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (OffDiagSym2 V)
  have hmp_φ := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (OffDiagSym2 V)
    (fun _ ↦ N) (fun _ ↦ N)
  let S_pair : (OffDiagSym2 V → ℝ × ℝ) → ℝ := fun f ↦ ∑ e : OffDiagSym2 V, (f e).1 * (f e).2
  have hS_meas : Measurable S_pair := by fun_prop
  let P_pi := Measure.pi fun _ : OffDiagSym2 V ↦ N.prod N
  have hmap_law : (gaussianNullMeasure V).map
      (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
        ∑ e : OffDiagSym2 V, p.1 e * p.2 (graphEdgePerm π e)) = P_pi.map S_pair := by
    have h1 : (gaussianNullMeasure V).map (Prod.map id (relabelGraph π)) =
        gaussianNullMeasure V := by
      rw [gaussianNullMeasure_def, ← Measure.map_prod_map M_N M_N measurable_id
        (measurable_relabelGraph π), Measure.map_id, hrel_B]
    have hsum1 : Measurable (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
        ∑ e : OffDiagSym2 V, p.1 e * p.2 e) := by fun_prop
    calc (gaussianNullMeasure V).map (fun p ↦ ∑ e, p.1 e * p.2 (graphEdgePerm π e))
        = ((gaussianNullMeasure V).map (Prod.map id (relabelGraph π))).map
            (fun p ↦ ∑ e, p.1 e * p.2 e) := by
          rw [Measure.map_map hsum1 (measurable_id.prodMap (measurable_relabelGraph π))]; rfl
      _ = (M_N.prod M_N).map (fun p ↦ ∑ e, p.1 e * p.2 e) := by rw [h1, gaussianNullMeasure_def]
      _ = P_pi.map S_pair := by
          rw [← hmp_φ.map_eq, Measure.map_map hsum1 φ.measurable]; rfl
  have hexp_prod : (fun f : OffDiagSym2 V → ℝ × ℝ ↦ Real.exp (t * S_pair f)) =
      fun f ↦ ∏ e : OffDiagSym2 V, Real.exp (t * ((f e).1 * (f e).2)) := by
    ext f; dsimp [S_pair]; rw [Finset.mul_sum, Real.exp_sum]
  have hint_prod : Integrable (fun f : OffDiagSym2 V → ℝ × ℝ ↦ Real.exp (t * S_pair f)) P_pi := by
    rw [hexp_prod]
    exact Integrable.fintype_prod fun _ ↦
      integrable_exp_mul_prod_gaussianReal (abs_lt.mpr ⟨by linarith, ht1⟩)
  have hint_eq : ∫ f, Real.exp (t * S_pair f) ∂P_pi =
      Real.exp (-((Fintype.card (OffDiagSym2 V) : ℝ) / 2) * Real.log (1 - t ^ 2)) := by
    rw [hexp_prod, integral_fintype_prod_eq_pow (fun q : ℝ × ℝ ↦ Real.exp (t * (q.1 * q.2))),
      mgf_mul_gaussianReal (abs_lt.mpr ⟨by linarith, ht1⟩)]
    have hbase : (√(1 - t ^ 2))⁻¹ = Real.exp (-(1 / 2 : ℝ) * Real.log (1 - t ^ 2)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1t2, ← Real.exp_neg]; congr 1; ring
    rw [hbase, ← Real.exp_nat_mul]; congr 1; ring
  have hprob_eq : (gaussianNullMeasure V).real
      {p | τ ≤ ∑ e : OffDiagSym2 V, p.1 e * p.2 (graphEdgePerm π e)} =
      P_pi.real {f | τ ≤ S_pair f} := by
    have hm_lhs : Measurable (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
        ∑ e : OffDiagSym2 V, p.1 e * p.2 (graphEdgePerm π e)) := by fun_prop
    have h1 := map_measureReal_apply (μ := gaussianNullMeasure V) hm_lhs
      (measurableSet_Ici (a := τ))
    have h2 := map_measureReal_apply (μ := P_pi) hS_meas (measurableSet_Ici (a := τ))
    exact h1.symm.trans ((congrArg (fun ν ↦ ν.real (Set.Ici τ)) hmap_law).trans h2)
  rw [hprob_eq]
  have hmarkov : Real.exp (t * τ) * P_pi.real {f | τ ≤ S_pair f} ≤
      ∫ f, Real.exp (t * S_pair f) ∂P_pi := by
    have hmeas_E : MeasurableSet {f : OffDiagSym2 V → ℝ × ℝ | τ ≤ S_pair f} :=
      measurableSet_le measurable_const hS_meas
    calc Real.exp (t * τ) * P_pi.real {f | τ ≤ S_pair f}
        = ∫ _f in {f | τ ≤ S_pair f}, Real.exp (t * τ) ∂P_pi := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ f in {f | τ ≤ S_pair f}, Real.exp (t * S_pair f) ∂P_pi :=
          setIntegral_mono_on (integrable_const _).integrableOn hint_prod.integrableOn hmeas_E
            fun f hf ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hf ht0.le)
      _ ≤ ∫ f, Real.exp (t * S_pair f) ∂P_pi :=
          setIntegral_le_integral hint_prod (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  rw [hint_eq] at hmarkov
  have hdiv := (le_div_iff₀' (Real.exp_pos (t * τ))).mpr hmarkov
  exact hdiv.trans_eq (by rw [← Real.exp_sub])

private lemma neg_log_one_sub_le {u : ℝ} (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  have h1u : 0 < 1 - u := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hlog
  have h1 : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
  have hfrac : (1 - u)⁻¹ - 1 ≤ u + 2 * u ^ 2 := by rw [h1, div_le_iff₀ h1u]; nlinarith
  exact hlog.trans hfrac

/-- Critical Gaussian correlation sequence `ρ₀(n) = √(4 log n / (n - 1))` (`eq:1upperbound`). -/
noncomputable def gaussianCritRho (n : ℕ) : ℝ :=
  √(4 * Real.log n / ((n : ℝ) - 1))

/-- Explicit Gaussian QAP threshold `τ₀(n) = ρ₀(n) * n.choose 2 - n ^ (11 / 10)`
(`eq:tau-gaussian`, `main.tex:2346, 2381`). -/
noncomputable def gaussianQapThreshold (n : ℕ) : ℝ :=
  gaussianCritRho n * (n.choose 2 : ℝ) - (n : ℝ) ^ (11 / 10 : ℝ)

private lemma log_le_rpow_tenth : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hn
  exact (le_abs_self _).trans hn

private lemma tendsto_exp_neg_const_mul_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ p)) atTop (𝓝 0) := by
  have hrp := (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have hbot : Tendsto (fun n : ℕ ↦ -c * (n : ℝ) ^ p) atTop atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp (hrp.const_mul_atTop hc)).congr
      fun n ↦ by dsimp only [Function.comp_apply]; ring
  exact Real.tendsto_exp_atBot.comp hbot

private lemma gaussian_crit_algebra {n : ℕ} (hn : 10 ≤ n) {m ρ₀ a τ : ℝ}
    (hlogn : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ))
    (hn20 : 80 ≤ (n : ℝ) ^ (1 / 20 : ℝ))
    (hm_def : m = (n.choose 2 : ℝ)) (hρ₀_def : ρ₀ = gaussianCritRho n)
    (ha_def : a = (n : ℝ) ^ (11 / 10 : ℝ)) (hτ_def : τ = ρ₀ * m - a) :
    0 < m ∧ 0 < τ / m ∧ τ / m < 1 ∧
      1 + (n : ℝ) * Real.log n - (n : ℝ) + (1 / 2 : ℝ) * Real.log n +
        (-(τ ^ 2) / (2 * m) + τ ^ 4 / m ^ 3) ≤ -(1 / 4 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm_eq : 2 * m = (n : ℝ) * ((n : ℝ) - 1) := hm_def ▸ two_mul_choose_two_real (by omega)
  have hm_pos : 0 < m := by nlinarith
  have hρ₀_nn : 0 ≤ ρ₀ := by rw [hρ₀_def, gaussianCritRho]; exact Real.sqrt_nonneg _
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hρ₀_sq : ρ₀ ^ 2 = 4 * Real.log n / ((n : ℝ) - 1) := by
    rw [hρ₀_def, gaussianCritRho]; exact Real.sq_sqrt (div_nonneg (by positivity) hn1_pos.le)
  have hρ₀_m_sq : ρ₀ ^ 2 * m = 2 * (n : ℝ) * Real.log n := by
    rw [hρ₀_sq]; field_simp [hn1_pos.ne']; nlinarith [hm_eq]
  have hrp_ge (c : ℝ) (hc : (1 / 20 : ℝ) ≤ c) : 80 ≤ (n : ℝ) ^ c :=
    hn20.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hc)
  have hρ₀_le : ρ₀ ≤ 4 * (n : ℝ) ^ (-(9 / 20 : ℝ)) := by
    have hdiv1 : 4 * Real.log n / ((n : ℝ) - 1) ≤ 8 * (n : ℝ) ^ (1 / 10 : ℝ) / (n : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith : (n : ℝ) / 2 ≤ n - 1)).trans <| by
        rw [show 4 * Real.log n / ((n : ℝ) / 2) = 8 * Real.log n / (n : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hrhs : 8 * (n : ℝ) ^ (1 / 10 : ℝ) / (n : ℝ) = 8 * (n : ℝ) ^ (-(9 / 10 : ℝ)) := by
      rw [mul_div_assoc, ← Real.rpow_sub_one hn_pos.ne']; norm_num
    rw [hrhs, ← hρ₀_sq] at hdiv1
    have h16 : ρ₀ ^ 2 ≤ 16 * (n : ℝ) ^ (-(9 / 10 : ℝ)) :=
      by linarith [Real.rpow_nonneg hn_pos.le (-(9 / 10 : ℝ))]
    refine (Real.sqrt_sq hρ₀_nn ▸ Real.sqrt_le_sqrt h16).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), show √(16 : ℝ) = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
  have ha_pos : 0 < a := ha_def ▸ Real.rpow_pos_of_pos hn_pos _
  have hρ₀m_gt_a : a < ρ₀ * m := by
    have hlog1 : 1 ≤ Real.log (n : ℝ) := by
      simpa using Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
    have hρ₀m_sq_lb : (2 * (n : ℝ)) * m ≤ (ρ₀ * m) ^ 2 := by
      rw [mul_pow, show ρ₀ ^ 2 * m ^ 2 = (ρ₀ ^ 2 * m) * m by ring, hρ₀_m_sq]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hm_pos.le
    have ha2 : a ^ 2 = (n : ℝ) ^ (11 / 5 : ℝ) := by
      rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hm_ge : (n : ℝ) ^ 2 ≤ 4 * m := by
      have := mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) / 2 ≤ (n : ℝ) - 1) hn_pos.le
      nlinarith [hm_eq]
    have hn3_le : (n : ℝ) ^ 3 ≤ 4 * (n : ℝ) * m := by
      have := mul_le_mul_of_nonneg_left hm_ge hn_pos.le; nlinarith
    have hmul := mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (by norm_num : (4 : ℝ) < 80) (hrp_ge (4 / 5) (by norm_num)))
      (Real.rpow_pos_of_pos hn_pos (11 / 5))
    rw [← Real.rpow_add hn_pos] at hmul; norm_num at hmul
    have h2nm : a ^ 2 < (2 * (n : ℝ)) * m := by rw [ha2]; linarith [mul_pos hn_pos hm_pos]
    nlinarith [mul_nonneg hρ₀_nn hm_pos.le]
  have hτ_pos : 0 < τ := hτ_def ▸ sub_pos.mpr hρ₀m_gt_a
  have hτ_le : τ ≤ ρ₀ * m := by linarith
  have h8 : (n : ℝ) ^ (-(9 / 20 : ℝ)) ≤ 1 / 8 := by
    rw [Real.rpow_neg hn_pos.le, one_div,
      inv_le_inv₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)]
    exact (by norm_num : (8 : ℝ) ≤ 80).trans (hrp_ge (9 / 20) (by norm_num))
  have hlam_lt1 : τ / m < 1 := by
    have : τ / m ≤ ρ₀ := (div_le_iff₀ hm_pos).mpr hτ_le
    linarith
  refine ⟨hm_pos, div_pos hτ_pos hm_pos, hlam_lt1, ?_⟩
  have hτ4 : τ ^ 4 / m ^ 3 ≤ 16 * (Real.log n) ^ 2 := by
    calc τ ^ 4 / m ^ 3 ≤ (ρ₀ * m) ^ 4 / m ^ 3 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hτ_pos.le hτ_le 4) (by positivity)
      _ = 8 * (n : ℝ) * (Real.log n) ^ 2 / ((n : ℝ) - 1) := by
          rw [show (ρ₀ * m) ^ 4 / m ^ 3 = (ρ₀ ^ 2 * m) ^ 2 / m by field_simp [hm_pos.ne'], hρ₀_m_sq]
          field_simp [hm_pos.ne', hn1_pos.ne']; nlinarith [hm_eq]
      _ ≤ 16 * (Real.log n) ^ 2 := by rw [div_le_iff₀ hn1_pos]; nlinarith [sq_nonneg (Real.log n)]
  have hτ2 : -(τ ^ 2) / (2 * m) ≤ -(n : ℝ) * Real.log n + ρ₀ * a := by
    have : -(τ ^ 2) / (2 * m) = -(ρ₀ ^ 2 * m) / 2 + ρ₀ * a - a ^ 2 / (2 * m) := by
      rw [hτ_def]; field_simp [hm_pos.ne']; ring
    rw [this, hρ₀_m_sq]; linarith [show 0 ≤ a ^ 2 / (2 * m) by positivity]
  have hρ₀a : ρ₀ * a ≤ (n : ℝ) / 4 := by
    have h1 : ρ₀ * a ≤ 4 * (n : ℝ) ^ (13 / 20 : ℝ) :=
      (mul_le_mul_of_nonneg_right hρ₀_le ha_pos.le).trans_eq
        (by rw [ha_def, mul_assoc, ← Real.rpow_add hn_pos]; norm_num)
    have h2 := mul_le_mul_of_nonneg_right
      ((by norm_num : (16 : ℝ) ≤ 80).trans (hrp_ge (7 / 20) (by norm_num)))
      (Real.rpow_nonneg hn_pos.le (13 / 20))
    rw [← Real.rpow_add hn_pos] at h2; norm_num at h2; linarith
  have hlog_sq : 16 * (Real.log n) ^ 2 ≤ (n : ℝ) / 4 := by
    have h1 : (Real.log n) ^ 2 ≤ (n : ℝ) ^ (1 / 5 : ℝ) :=
      (pow_le_pow_left₀ hlog_pos.le hlogn 2).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num)
    have h2 := mul_le_mul_of_nonneg_right
      ((by norm_num : (64 : ℝ) ≤ 80).trans (hrp_ge (4 / 5) (by norm_num)))
      (Real.rpow_nonneg hn_pos.le (1 / 5))
    rw [← Real.rpow_add hn_pos] at h2; norm_num at h2; linarith
  have hlog_lin : Real.log n ≤ (n : ℝ) / 8 := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n)
      (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5)
    have h2 := mul_le_mul_of_nonneg_right
      ((by norm_num : (64 : ℝ) ≤ 80).trans (hrp_ge (4 / 5) (by norm_num)))
      (Real.rpow_nonneg hn_pos.le (1 / 5))
    rw [← Real.rpow_add hn_pos] at h2; norm_num at h2; linarith
  rw [Real.rpow_one]; linarith

private lemma tendsto_gaussianNull_qapStat_zero :
    Tendsto (fun n : ℕ ↦ (gaussianNullMeasure (Fin n)).real
      {p | gaussianQapThreshold n ≤ qapStat (Fin n) p.1 p.2}) atTop (𝓝 0) := by
  have hrp80 : ∀ᶠ n : ℕ in atTop, 80 ≤ (n : ℝ) ^ (1 / 20 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 80
  have hbound : ∀ᶠ n : ℕ in atTop,
      (gaussianNullMeasure (Fin n)).real
        {p | gaussianQapThreshold n ≤ qapStat (Fin n) p.1 p.2} ≤
      Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 10, log_le_rpow_tenth, hrp80] with n hn hlogn hn20
    obtain ⟨hm_pos, hlam_pos, hlam_lt1, hexp_le⟩ :=
      gaussian_crit_algebra hn hlogn hn20 rfl rfl rfl (rfl : gaussianQapThreshold n = _)
    have hm_card : (Fintype.card (OffDiagSym2 (Fin n)) : ℝ) = (n.choose 2 : ℝ) := by
      rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
    have hlam2 : (gaussianQapThreshold n / (n.choose 2 : ℝ)) ^ 2 ≤ 1 / 2 := by
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (10 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have h8 : (n : ℝ) ^ (-(9 / 20 : ℝ)) ≤ 1 / 8 := by
        rw [Real.rpow_neg hn_pos.le, one_div,
          inv_le_inv₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)]
        exact (by norm_num : (8 : ℝ) ≤ 80).trans
          (hn20.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
      have hρ₀_le : gaussianCritRho n ≤ 1 / 2 := by
        have hdiv : 4 * Real.log n / ((n : ℝ) - 1) ≤ 1 / 4 := by
          have : (10 : ℝ) ≤ n := by exact_mod_cast hn
          have h1_rp : 1 ≤ (n : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          have hrp := mul_le_mul_of_nonneg_right
            ((by norm_num : (17 : ℝ) ≤ 80).trans
              (hn20.trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
                (by norm_num : (1 / 20 : ℝ) ≤ 9 / 10))))
            (Real.rpow_nonneg hn_pos.le (1 / 10))
          rw [← Real.rpow_add hn_pos] at hrp; norm_num at hrp
          rw [div_le_iff₀ hn1_pos]; linarith
        exact (Real.sqrt_le_sqrt hdiv).trans_eq (by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      have hlam_le : gaussianQapThreshold n / (n.choose 2 : ℝ) ≤ 1 / 2 :=
        ((div_le_iff₀ hm_pos).mpr (sub_le_self _ (by positivity))).trans hρ₀_le
      nlinarith
    have hperm (π : Equiv.Perm (Fin n)) :
        (gaussianNullMeasure (Fin n)).real
          {p | gaussianQapThreshold n ≤ ∑ e, p.1 e * p.2 (graphEdgePerm π e)} ≤
        Real.exp (-(gaussianQapThreshold n ^ 2) / (2 * (n.choose 2 : ℝ)) +
          gaussianQapThreshold n ^ 4 / (n.choose 2 : ℝ) ^ 3) := by
      refine (gaussianNull_sum_mul_tail π hlam_pos hlam_lt1 _).trans ?_
      rw [hm_card]; refine Real.exp_le_exp.mpr ?_
      have hlog_bd := neg_log_one_sub_le hlam2
      have h2 : ((n.choose 2 : ℝ) / 2) *
          ((gaussianQapThreshold n / (n.choose 2 : ℝ)) ^ 2 +
            2 * ((gaussianQapThreshold n / (n.choose 2 : ℝ)) ^ 2) ^ 2) -
          (gaussianQapThreshold n / (n.choose 2 : ℝ)) * gaussianQapThreshold n =
          -(gaussianQapThreshold n ^ 2) / (2 * (n.choose 2 : ℝ)) +
            gaussianQapThreshold n ^ 4 / (n.choose 2 : ℝ) ^ 3 := by
        field_simp [hm_pos.ne']; ring
      nlinarith
    have hunion : (gaussianNullMeasure (Fin n)).real
        {p | gaussianQapThreshold n ≤ qapStat (Fin n) p.1 p.2} ≤
        (n.factorial : ℝ) * Real.exp (-(gaussianQapThreshold n ^ 2) / (2 * (n.choose 2 : ℝ)) +
          gaussianQapThreshold n ^ 4 / (n.choose 2 : ℝ) ^ 3) := by
      rw [ge_qapStat_eq_iUnion]
      refine (measureReal_iUnion_fintype_le _).trans
        ((Finset.sum_le_sum fun π _ ↦ hperm π).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    refine hunion.trans ((mul_le_mul_of_nonneg_right
      (factorial_le_exp_stirling (by omega)) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_le
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
    (tendsto_exp_neg_const_mul_rpow (by norm_num) zero_lt_one)

private lemma gaussianPlanted_qapStat_lt_le {n : ℕ} (hn : 2 ≤ n)
    {ρ : ℝ} (hρ_le1 : |ρ| ≤ 1) (hρ_ge : gaussianCritRho n ≤ ρ) :
    (gaussianPlantedMeasure (Fin n) ρ).real
        {p | qapStat (Fin n) p.1 p.2 < gaussianQapThreshold n} ≤
      2 * Real.exp (-(1 / 128 : ℝ) *
        min (((n : ℝ) ^ (11 / 10 : ℝ)) ^ 2 / (n.choose 2 : ℝ)) ((n : ℝ) ^ (11 / 10 : ℝ))) := by
  have hm_card : Fintype.card (OffDiagSym2 (Fin n)) = n.choose 2 := by
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  have _ : Nonempty (OffDiagSym2 (Fin n)) :=
    Fintype.card_pos_iff.mp (hm_card.symm ▸ Nat.choose_pos hn)
  set a : ℝ := (n : ℝ) ^ (11 / 10 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hmeas_E : MeasurableSet
      {p : (OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ) |
        qapStat (Fin n) p.1 p.2 < gaussianQapThreshold n} :=
    measurableSet_lt (measurable_qapStat_pair (Fin n)) measurable_const
  refine bind_uniform_measureReal_le hmeas_E (by positivity) fun π ↦ ?_
  let P_pair := Measure.pi fun _ : OffDiagSym2 (Fin n) ↦ bivariateGaussian ρ
  have hind : iIndepFun (fun (e : OffDiagSym2 (Fin n)) (f : OffDiagSym2 (Fin n) → ℝ × ℝ) ↦
      ((f e).1, (f e).2)) P_pair := by
    simpa using iIndepFun_pi (μ := fun _ : OffDiagSym2 (Fin n) ↦ bivariateGaussian ρ)
      fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ e : OffDiagSym2 (Fin n),
      HasLaw (fun f : OffDiagSym2 (Fin n) → ℝ × ℝ ↦ ((f e).1, (f e).2))
        (bivariateGaussian ρ) P_pair := fun e ↦
    ⟨(measurable_pi_apply e).aemeasurable, (measurePreserving_eval _ e).map_eq⟩
  have hhw := bilinearHansonWright_sum_mul_le hρ_le1 hind hlaw ha
  rw [hm_card] at hhw
  let Φ_π : (OffDiagSym2 (Fin n) → ℝ × ℝ) →
      (OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ) :=
    fun f ↦ (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2)
  rw [gaussianPlantedCondMeasure_def, map_measureReal_apply (by fun_prop : Measurable Φ_π) hmeas_E]
  refine (measureReal_mono fun f hf ↦ ?_).trans hhw
  change qapStat (Fin n) (Φ_π f).1 (Φ_π f).2 < gaussianCritRho n * (n.choose 2 : ℝ) - a at hf
  change ∑ e : OffDiagSym2 (Fin n), (f e).1 * (f e).2 ≤ ρ * (n.choose 2 : ℝ) - a
  have hle_qap := sum_mul_le_qapStat π (Φ_π f).1 (Φ_π f).2
  have hsum_eq : (∑ e : OffDiagSym2 (Fin n), (Φ_π f).1 e * (Φ_π f).2 (graphEdgePerm π e)) =
      ∑ e : OffDiagSym2 (Fin n), (f e).1 * (f e).2 :=
    Finset.sum_congr rfl fun e _ ↦ by dsimp [Φ_π]; simp
  rw [hsum_eq] at hle_qap; nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose 2)]

/-- **Theorem 1 positive part (`thm:gw`, QAP test for `ρ n ≥ 0`)**: whenever `|ρ n| ≤ 1`,
`0 ≤ ρ n`, and `4 * log n / (n - 1) ≤ (ρ n) ^ 2` eventually (including `ρ = gaussianCritRho`),
the QAP threshold test `(qapStat, gaussianQapThreshold)` achieves strong detection. -/
theorem achievesStrongDetection_qapStat_gaussian {ρ : ℕ → ℝ}
    (hρ1 : ∀ᶠ (n : ℕ) in atTop, |ρ n| ≤ 1) (hρ0 : ∀ᶠ (n : ℕ) in atTop, 0 ≤ ρ n)
    (hρ_lb : ∀ᶠ (n : ℕ) in atTop, 4 * Real.log n / ((n : ℝ) - 1) ≤ (ρ n) ^ 2) :
    AchievesStrongDetection (fun n ↦ gaussianPlantedMeasure (Fin n) (ρ n))
      (fun n ↦ gaussianNullMeasure (Fin n))
      (fun n p ↦ qapStat (Fin n) p.1 p.2) gaussianQapThreshold := by
  rw [achievesStrongDetection_iff, show (0 : ℝ) = 0 + 0 by ring]
  refine Tendsto.add ?_ tendsto_gaussianNull_qapStat_zero
  have hplanted_bd : ∀ᶠ n : ℕ in atTop,
      (gaussianPlantedMeasure (Fin n) (ρ n)).real
        {p | qapStat (Fin n) p.1 p.2 < gaussianQapThreshold n} ≤
      2 * Real.exp (-(1 / 128 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hρ1, hρ0, hρ_lb] with n hn h1 h0 hlb
    have hcrit_le : gaussianCritRho n ≤ ρ n := by
      rw [gaussianCritRho, ← Real.sqrt_sq h0]; exact Real.sqrt_le_sqrt hlb
    refine (gaussianPlanted_qapStat_lt_le hn h1 hcrit_le).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hm_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have := two_mul_choose_two_real (by omega : 1 ≤ n); nlinarith
    have hm_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
    have hq_lb : (n : ℝ) ^ (1 / 5 : ℝ) ≤ ((n : ℝ) ^ (11 / 10 : ℝ)) ^ 2 / (n.choose 2 : ℝ) := by
      calc (n : ℝ) ^ (1 / 5 : ℝ) = ((n : ℝ) ^ (11 / 10 : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (n : ℝ) 2,
              ← Real.rpow_sub hn_pos]; norm_num
        _ ≤ ((n : ℝ) ^ (11 / 10 : ℝ)) ^ 2 / (n.choose 2 : ℝ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hm_pos hm_le
    have hmin := le_min hq_lb
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 5 : ℝ) ≤ 11 / 10))
    linarith
  have hg : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(1 / 128 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_exp_neg_const_mul_rpow (by norm_num : (0 : ℝ) < 1 / 128)
        (by norm_num : (0 : ℝ) < 1 / 5)).const_mul 2
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hplanted_bd hg

/-- **Unlabeled QAP strong detection (`prob:HypTesting`, `thm:gw`)** for `ρ n ≥ 0`. -/
theorem achievesStrongDetection_unlabeledQapStat_gaussian {ρ : ℕ → ℝ}
    (hρ1 : ∀ᶠ (n : ℕ) in atTop, |ρ n| ≤ 1) (hρ0 : ∀ᶠ (n : ℕ) in atTop, 0 ≤ ρ n)
    (hρ_lb : ∀ᶠ (n : ℕ) in atTop, 4 * Real.log n / ((n : ℝ) - 1) ≤ (ρ n) ^ 2) :
    AchievesStrongDetection (fun n ↦ gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))
      (fun n ↦ gaussianUnlabeledNullMeasure (Fin n))
      (fun n ↦ unlabeledQapStat (Fin n)) gaussianQapThreshold := by
  simp_rw [gaussianUnlabeledPlantedMeasure_def, gaussianUnlabeledNullMeasure_def]
  rw [achievesStrongDetection_unlabeled_iff_comp _ _ _ (fun n ↦ measurable_unlabeledQapStat _)]
  exact achievesStrongDetection_qapStat_gaussian hρ1 hρ0 hρ_lb

private lemma measurable_sndNeg (V : Type*) :
    Measurable (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦ (p.1, -p.2)) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun e ↦
    (measurable_pi_apply e).neg.comp measurable_snd)

private lemma gaussianSignFlip_null (V : Type*) [Fintype V] [DecidableEq V] :
    (gaussianNullMeasure V).map
      (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦ (p.1, -p.2)) =
      gaussianNullMeasure V := by
  let M_N := Measure.pi fun _ : OffDiagSym2 V ↦ gaussianReal 0 1
  have hneg_meas : Measurable (Neg.neg : (OffDiagSym2 V → ℝ) → (OffDiagSym2 V → ℝ)) :=
    measurable_pi_iff.mpr fun e ↦ (measurable_pi_apply e).neg
  have hneg_pi : M_N.map Neg.neg = M_N := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    have h1 : (gaussianReal 0 1).map (Neg.neg : ℝ → ℝ) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_const_mul (μ := 0) (v := 1) (-1 : ℝ)
    rw [Measure.map_apply hneg_meas (MeasurableSet.univ_pi ht),
      show (Neg.neg : (OffDiagSym2 V → ℝ) → (OffDiagSym2 V → ℝ)) ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun e ↦ Neg.neg ⁻¹' t e) by ext W; simp, Measure.pi_pi]
    exact Finset.prod_congr rfl fun e _ ↦ by rw [← Measure.map_apply measurable_neg (ht e), h1]
  have hprod := Measure.map_prod_map M_N M_N measurable_id hneg_meas
  rw [Measure.map_id, hneg_pi] at hprod
  rw [gaussianNullMeasure_def]; exact hprod.symm

private lemma gaussianSignFlip_planted (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)] (ρ : ℝ) :
    (gaussianPlantedMeasure V ρ).map
      (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦ (p.1, -p.2)) =
      gaussianPlantedMeasure V (-ρ) := by
  have hedge_neg : (bivariateGaussian ρ).map (fun q : ℝ × ℝ ↦ (q.1, -q.2)) =
      bivariateGaussian (-ρ) := by
    have hN_neg : (gaussianReal 0 1).map (Neg.neg : ℝ → ℝ) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_const_mul (μ := 0) (v := 1) (-1 : ℝ)
    have hprod := Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
      measurable_id measurable_neg
    rw [Measure.map_id, hN_neg] at hprod
    have hmap_rhs := congrArg (Measure.map
      fun p : ℝ × ℝ ↦ (p.1, -ρ * p.1 + √(1 - (-ρ) ^ 2) * p.2)) hprod
    rw [bivariateGaussian_def, bivariateGaussian_def, hmap_rhs,
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (measurable_id.prodMap measurable_neg)]
    congr 1; ext ⟨x, y⟩ <;> simp; ring
  have hflip_meas := measurable_sndNeg V
  change ((Equiv.Perm.uniformMeasure V).bind (gaussianPlantedCondMeasure V ρ)).map _ =
    (Equiv.Perm.uniformMeasure V).bind (gaussianPlantedCondMeasure V (-ρ))
  rw [Measure.map_bind (measurable_of_finite _).aemeasurable hflip_meas.aemeasurable]
  congr 1; funext π
  rw [gaussianPlantedCondMeasure_def, gaussianPlantedCondMeasure_def, ← hedge_neg]
  have hpi_neg : (Measure.pi fun _ : OffDiagSym2 V ↦ (bivariateGaussian ρ).map
      (fun q : ℝ × ℝ ↦ (q.1, -q.2))) =
      (Measure.pi fun _ : OffDiagSym2 V ↦ bivariateGaussian ρ).map
        (fun f e ↦ ((f e).1, -(f e).2)) := by
    refine Measure.pi_eq fun t ht ↦ ?_
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi ht),
      show (fun (f : OffDiagSym2 V → ℝ × ℝ) e ↦ ((f e).1, -(f e).2)) ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun e ↦ (fun q : ℝ × ℝ ↦ (q.1, -q.2)) ⁻¹' t e) by ext f; simp,
      Measure.pi_pi]
    exact Finset.prod_congr rfl fun e _ ↦ (Measure.map_apply (by fun_prop) (ht e)).symm
  rw [hpi_neg, Measure.map_map hflip_meas (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-- **Theorem 1 positive part (`thm:gw`, arbitrary sign of `ρ n`)**: for any `ρ : ℕ → ℝ` with
`|ρ n| ≤ 1` and `4 * log n / (n - 1) ≤ (ρ n) ^ 2` eventually, `(symQapStat, gaussianQapThreshold)`
achieves strong detection. -/
theorem achievesStrongDetection_symQapStat_gaussian {ρ : ℕ → ℝ}
    (hρ1 : ∀ᶠ (n : ℕ) in atTop, |ρ n| ≤ 1)
    (hρ_lb : ∀ᶠ (n : ℕ) in atTop, 4 * Real.log n / ((n : ℝ) - 1) ≤ (ρ n) ^ 2) :
    AchievesStrongDetection (fun n ↦ gaussianPlantedMeasure (Fin n) (ρ n))
      (fun n ↦ gaussianNullMeasure (Fin n))
      (fun n ↦ symQapStat (Fin n)) gaussianQapThreshold := by
  have habs := achievesStrongDetection_qapStat_gaussian (ρ := fun n ↦ |ρ n|)
    (by filter_upwards [hρ1] with n hn; rwa [abs_abs])
    (Eventually.of_forall fun n ↦ abs_nonneg _)
    (by filter_upwards [hρ_lb] with n hn; rwa [sq_abs])
  rw [achievesStrongDetection_iff] at habs ⊢
  have hg : Tendsto (fun n ↦
      (gaussianPlantedMeasure (Fin n) |ρ n|).real
        {p | qapStat (Fin n) p.1 p.2 < gaussianQapThreshold n} +
      2 * (gaussianNullMeasure (Fin n)).real
        {p | gaussianQapThreshold n ≤ qapStat (Fin n) p.1 p.2}) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 + 0 by ring]
    exact (habs.add tendsto_gaussianNull_qapStat_zero).congr fun n ↦ by ring
  refine squeeze_zero (fun _ ↦ add_nonneg measureReal_nonneg measureReal_nonneg) (fun n ↦ ?_) hg
  have hP_le : (gaussianPlantedMeasure (Fin n) (ρ n)).real
      {p | symQapStat (Fin n) p < gaussianQapThreshold n} ≤
      (gaussianPlantedMeasure (Fin n) |ρ n|).real
        {p | qapStat (Fin n) p.1 p.2 < gaussianQapThreshold n} := by
    rcases le_or_gt 0 (ρ n) with hnn | hneg
    · rw [abs_of_nonneg hnn]
      exact measureReal_mono fun p hp ↦
        show qapStat (Fin n) p.1 p.2 < gaussianQapThreshold n from (le_max_left _ _).trans_lt hp
    · rw [abs_of_neg hneg, ← gaussianSignFlip_planted (Fin n) (ρ n),
        map_measureReal_apply (measurable_sndNeg (Fin n))
          (measurableSet_lt (measurable_qapStat_pair (Fin n)) measurable_const)]
      exact measureReal_mono fun p hp ↦
        show qapStat (Fin n) p.1 (-p.2) < gaussianQapThreshold n from
          (le_max_right _ _).trans_lt hp
  have hQ_le : (gaussianNullMeasure (Fin n)).real
      {p | gaussianQapThreshold n ≤ symQapStat (Fin n) p} ≤
      2 * (gaussianNullMeasure (Fin n)).real
        {p | gaussianQapThreshold n ≤ qapStat (Fin n) p.1 p.2} := by
    have hunion : {p : (OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ) |
        gaussianQapThreshold n ≤ symQapStat (Fin n) p} =
        {p | gaussianQapThreshold n ≤ qapStat (Fin n) p.1 p.2} ∪
          {p | gaussianQapThreshold n ≤ qapStat (Fin n) p.1 (-p.2)} := by
      ext p; simp [symQapStat_def, le_max_iff]
    have hflip_Q : (gaussianNullMeasure (Fin n)).real
        {p | gaussianQapThreshold n ≤ qapStat (Fin n) p.1 (-p.2)} =
        (gaussianNullMeasure (Fin n)).real
          {p | gaussianQapThreshold n ≤ qapStat (Fin n) p.1 p.2} := by
      conv_rhs => rw [← gaussianSignFlip_null (Fin n)]
      rw [map_measureReal_apply (measurable_sndNeg (Fin n))
        (measurableSet_le measurable_const (measurable_qapStat_pair (Fin n)))]; rfl
    rw [hunion]; linarith [measureReal_union_le
      {p : (OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ) |
        gaussianQapThreshold n ≤ qapStat (Fin n) p.1 p.2}
      {p | gaussianQapThreshold n ≤ qapStat (Fin n) p.1 (-p.2)}
      (μ := gaussianNullMeasure (Fin n)), hflip_Q]
  exact add_le_add hP_le hQ_le

/-- **Unlabeled sign-symmetrized QAP strong detection (`thm:gw`)**. -/
theorem achievesStrongDetection_unlabeledSymQapStat_gaussian {ρ : ℕ → ℝ}
    (hρ1 : ∀ᶠ (n : ℕ) in atTop, |ρ n| ≤ 1)
    (hρ_lb : ∀ᶠ (n : ℕ) in atTop, 4 * Real.log n / ((n : ℝ) - 1) ≤ (ρ n) ^ 2) :
    AchievesStrongDetection (fun n ↦ gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))
      (fun n ↦ gaussianUnlabeledNullMeasure (Fin n))
      (fun n ↦ unlabeledSymQapStat (Fin n)) gaussianQapThreshold := by
  simp_rw [gaussianUnlabeledPlantedMeasure_def, gaussianUnlabeledNullMeasure_def]
  rw [achievesStrongDetection_unlabeled_iff_comp _ _ _ (fun n ↦ measurable_unlabeledSymQapStat _)]
  exact achievesStrongDetection_symQapStat_gaussian hρ1 hρ_lb

/-- **Theorem 1 positive part (`thm:gw`, `eq:1upperbound`, `main.tex:955-963`)**:
if `|ρ n| ≤ 1` and `4 * log n / (n - 1) ≤ (ρ n) ^ 2` eventually, then
`probTvDist (gaussianPlantedMeasure (Fin n) (ρ n)) (gaussianNullMeasure (Fin n)) → 1`. -/
theorem tendsto_probTvDist_gaussianPlanted_one {ρ : ℕ → ℝ}
    (hρ1 : ∀ᶠ (n : ℕ) in atTop, |ρ n| ≤ 1)
    (hρ_lb : ∀ᶠ (n : ℕ) in atTop, 4 * Real.log n / ((n : ℝ) - 1) ≤ (ρ n) ^ 2) :
    Tendsto (fun n ↦ probTvDist (gaussianPlantedMeasure (Fin n) (ρ n))
      (gaussianNullMeasure (Fin n))) atTop (𝓝 1) := by
  have hstrong := achievesStrongDetection_symQapStat_gaussian hρ1 hρ_lb
  rw [achievesStrongDetection_iff] at hstrong
  have h0 := squeeze_zero (fun n ↦ sub_nonneg.mpr (probTvDist_le_one _ _))
    (fun n ↦ one_sub_probTvDist_le_testingError _ _ (measurable_symQapStat (Fin n)) _) hstrong
  simpa only [sub_sub_cancel, sub_zero] using h0.const_sub 1

/-- **Unlabeled Theorem 1 positive part (`prob:HypTesting`, `thm:gw`)**:
`probTvDist (gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))`
`(gaussianUnlabeledNullMeasure (Fin n)) → 1`. -/
theorem tendsto_probTvDist_gaussianUnlabeledPlanted_one {ρ : ℕ → ℝ}
    (hρ1 : ∀ᶠ (n : ℕ) in atTop, |ρ n| ≤ 1)
    (hρ_lb : ∀ᶠ (n : ℕ) in atTop, 4 * Real.log n / ((n : ℝ) - 1) ≤ (ρ n) ^ 2) :
    Tendsto (fun n ↦ probTvDist (gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))
      (gaussianUnlabeledNullMeasure (Fin n))) atTop (𝓝 1) := by
  simp_rw [probTvDist_gaussianUnlabeled_eq]
  exact tendsto_probTvDist_gaussianPlanted_one hρ1 hρ_lb

end GaussianPositive

/-! ### 3. Positive Part of Theorem 2: Erdős–Rényi Graphs (`thm:er`, Section 2.2) -/

section ErdosRenyiPositive

private lemma half_sq_one_sub_le_erKL {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) ^ 2 / 2 ≤ Real.log (1 / p) - 1 + p := by
  let g : ℝ → ℝ := fun x ↦ -Real.log x - 1 + x - (1 - x) ^ 2 / 2
  have hcont : ContinuousOn g (Set.Icc p 1) :=
    ((((continuousOn_id' (Set.Icc p 1)).log fun _ hx ↦ (hp0.trans_le hx.1).ne').neg.sub
      continuousOn_const).add (continuousOn_id' _)).sub
      (((continuousOn_const.sub (continuousOn_id' _)).pow 2).div_const 2)
  have hderiv (x : ℝ) (hx : 0 < x) : HasDerivAt g (-(1 - x) ^ 2 / x) x :=
    ((((Real.hasDerivAt_log hx.ne').neg.sub (hasDerivAt_const x 1)).add (hasDerivAt_id x)).sub
      ((((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow 2).div_const 2)).congr_deriv
      (by dsimp only [Pi.sub_apply, id_eq]; field_simp [hx.ne']; ring)
  have hanti : AntitoneOn g (Set.Icc p 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc p 1) hcont
      (by rw [interior_Icc]; exact fun x hx ↦
        (hderiv x (hp0.trans hx.1)).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro x hx; rw [(hderiv x (hp0.trans hx.1)).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (hp0.trans hx.1).le)
  have hgp : g 1 ≤ g p := hanti ⟨le_rfl, hp1.le⟩ ⟨hp1.le, le_rfl⟩ hp1.le
  simp only [g, Real.log_one, neg_zero, zero_sub, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hgp
  rw [one_div, Real.log_inv]; linarith

private lemma hasLaw_boolSum_binomial {ι : Type*} [Fintype ι] (q : unitInterval) :
    HasLaw (fun f : ι → Bool ↦ ∑ i : ι, if f i then (1 : ℕ) else 0)
      Bin(Fintype.card ι, q) (Measure.pi fun _ : ι ↦ bernoulliMeasure true false q) := by
  let β : Bool → ℕ := fun b ↦ if b then 1 else 0
  have hβ_law : (bernoulliMeasure true false q).map β = bernoulliMeasure (1 : ℕ) 0 q := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton k)]
    by_cases hk1 : k = 1
    · subst hk1; rw [show β ⁻¹' {(1 : ℕ)} = {true} by ext (_ | _) <;> simp [β],
        bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
        bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton (1 : ℕ)) rfl (by simp)]
    · by_cases hk0 : k = 0
      · subst hk0; rw [show β ⁻¹' {(0 : ℕ)} = {false} by ext (_ | _) <;> simp [β],
          bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl,
          bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton (0 : ℕ)) (by simp) rfl]
      · rw [show β ⁻¹' {k} = ∅ by ext (_ | _) <;> simp [β, Ne.symm hk0, Ne.symm hk1], measure_empty,
          bernoulliMeasure_apply_of_notMem_of_notMem q (measurableSet_singleton k)
            (Ne.symm hk1) (Ne.symm hk0)]
  have hpi_map : (Measure.pi fun _ : ι ↦ bernoulliMeasure true false q).map (fun f i ↦ β (f i)) =
      Measure.pi fun _ : ι ↦ bernoulliMeasure (1 : ℕ) 0 q := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.univ_pi ht),
      show (fun (f : ι → Bool) i ↦ β (f i)) ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun i ↦ β ⁻¹' t i) by ext f; simp, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← hβ_law, Measure.map_apply (measurable_of_finite _) (ht i)]
  refine ⟨(measurable_of_finite _).aemeasurable, ?_⟩
  change ((Measure.pi fun _ : ι ↦ bernoulliMeasure true false q).map
    ((fun ω : ι → ℕ ↦ ∑ i : ι, ω i) ∘ fun f i ↦ β (f i))) = _
  rw [← Measure.map_map (by fun_prop) (measurable_of_finite _), hpi_map]
  exact (hasLaw_sum_pi_bernoulliMeasure ι q).map_eq

private lemma hasLaw_erPlantedCond_overlap {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (π : Equiv.Perm V) :
    HasLaw (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦
        ∑ e : OffDiagSym2 V, if q.1 e && q.2 (graphEdgePerm π e) then (1 : ℕ) else 0)
      Bin(Fintype.card (OffDiagSym2 V), unitIntervalMul (unitIntervalMul p s) s)
      (erPlantedCondMeasure V p s π) := by
  set r : unitInterval := unitIntervalMul (unitIntervalMul p s) s
  refine ⟨(measurable_of_finite _).aemeasurable, ?_⟩
  rw [erPlantedCondMeasure_def, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  have hcomp : ((fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦
        ∑ e : OffDiagSym2 V, if q.1 e && q.2 (graphEdgePerm π e) then (1 : ℕ) else 0) ∘
      (fun f : OffDiagSym2 V → Bool × Bool ↦
        (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2))) =
      (fun g : OffDiagSym2 V → Bool ↦ ∑ e : OffDiagSym2 V, if g e then (1 : ℕ) else 0) ∘
        (fun f : OffDiagSym2 V → Bool × Bool ↦ fun e ↦ (f e).1 && (f e).2) := by
    funext f; simp only [Function.comp_apply]
    exact Finset.sum_congr rfl fun e _ ↦ by simp
  rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  have hpi : (Measure.pi fun _ : OffDiagSym2 V ↦ correlatedBernoulli p s).map
      (fun f : OffDiagSym2 V → Bool × Bool ↦ fun e ↦ (f e).1 && (f e).2) =
      Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false r := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.univ_pi ht),
      show (fun (f : OffDiagSym2 V → Bool × Bool) e ↦ (f e).1 && (f e).2) ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun e ↦ (fun q : Bool × Bool ↦ q.1 && q.2) ⁻¹' t e) by ext f; simp,
      Measure.pi_pi]
    exact Finset.prod_congr rfl fun e _ ↦ by
      rw [← Measure.map_apply (measurable_of_finite _) (ht e), correlatedBernoulli_map_and]
  rw [hpi]; exact (hasLaw_boolSum_binomial r).map_eq

private lemma bernoulliMeasure_prod_map_and (q : unitInterval) :
    ((bernoulliMeasure true false q).prod (bernoulliMeasure true false q)).map
        (fun x : Bool × Bool ↦ x.1 && x.2) =
      bernoulliMeasure true false (unitIntervalMul q q) := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
  cases b
  · have hcompl : (fun x : Bool × Bool ↦ x.1 && x.2) ⁻¹' {false} = ({(true, true)} : Set _)ᶜ := by
      ext ⟨_ | _, _ | _⟩ <;> simp
    rw [hcompl, measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
      ← ENNReal.coe_one, ← ENNReal.coe_mul, ← ENNReal.coe_sub]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.eq <| by
      rw [NNReal.coe_sub (by exact_mod_cast (unitIntervalMul q q).2.2)]; rfl)
  · rw [show (fun x : Bool × Bool ↦ x.1 && x.2) ⁻¹' {true} = {(true, true)} by
        ext ⟨_ | _, _ | _⟩ <;> simp,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      ← ENNReal.coe_mul]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext rfl)

private lemma hasLaw_erNull_overlap {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (π : Equiv.Perm V) :
    HasLaw (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦
        ∑ e : OffDiagSym2 V, if q.1 e && q.2 (graphEdgePerm π e) then (1 : ℕ) else 0)
      Bin(Fintype.card (OffDiagSym2 V),
        unitIntervalMul (unitIntervalMul p s) (unitIntervalMul p s))
      (erNullMeasure V p s) := by
  set ps := unitIntervalMul p s; set r := unitIntervalMul ps ps
  refine ⟨(measurable_of_finite _).aemeasurable, ?_⟩
  have hrel : (Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false ps).map
      (relabelGraph π) = Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false ps := by
    have hfn : (relabelGraph π : (OffDiagSym2 V → Bool) → (OffDiagSym2 V → Bool)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : OffDiagSym2 V ↦ Bool) (graphEdgePerm π)⁻¹) := by
      ext W e; change W (graphEdgePerm π e) = _
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]; rfl
    rw [hfn]; exact (measurePreserving_piCongrLeft
      (fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false ps) (graphEdgePerm π)⁻¹).map_eq
  let φ := MeasurableEquiv.arrowProdEquivProdArrow Bool Bool (OffDiagSym2 V)
  have hmp_φ := measurePreserving_arrowProdEquivProdArrow Bool Bool (OffDiagSym2 V)
    (fun _ ↦ bernoulliMeasure true false ps) (fun _ ↦ bernoulliMeasure true false ps)
  have h1 : (erNullMeasure V p s).map (Prod.map id (relabelGraph π)) = erNullMeasure V p s := by
    have hprod := Measure.map_prod_map
      (Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false ps)
      (Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false ps)
      measurable_id (measurable_relabelGraph π)
    rw [Measure.map_id, hrel] at hprod; rw [erNullMeasure_def]; exact hprod.symm
  calc (erNullMeasure V p s).map
        (fun q ↦ ∑ e : OffDiagSym2 V, if q.1 e && q.2 (graphEdgePerm π e) then (1 : ℕ) else 0)
      = ((erNullMeasure V p s).map (Prod.map id (relabelGraph π))).map
          (fun q ↦ ∑ e : OffDiagSym2 V, if q.1 e && q.2 e then (1 : ℕ) else 0) := by
        rw [Measure.map_map (measurable_of_finite _)
          (measurable_id.prodMap (measurable_relabelGraph π))]; rfl
    _ = ((Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false ps).prod
          (Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false ps)).map
          (fun q ↦ ∑ e : OffDiagSym2 V, if q.1 e && q.2 e then (1 : ℕ) else 0) := by
        rw [h1, erNullMeasure_def]
    _ = ((Measure.pi fun _ : OffDiagSym2 V ↦
          (bernoulliMeasure true false ps).prod (bernoulliMeasure true false ps)).map
          (fun f : OffDiagSym2 V → Bool × Bool ↦ fun e ↦ (f e).1 && (f e).2)).map
          (fun g : OffDiagSym2 V → Bool ↦ ∑ e : OffDiagSym2 V, if g e then (1 : ℕ) else 0) := by
        rw [← hmp_φ.map_eq, Measure.map_map (measurable_of_finite _) φ.measurable,
          Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]; rfl
    _ = (Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false r).map
          (fun g : OffDiagSym2 V → Bool ↦ ∑ e : OffDiagSym2 V, if g e then (1 : ℕ) else 0) := by
        congr 1; refine (Measure.pi_eq fun t ht ↦ ?_).symm
        rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.univ_pi ht),
          show (fun (f : OffDiagSym2 V → Bool × Bool) e ↦ (f e).1 && (f e).2) ⁻¹' Set.univ.pi t =
            Set.univ.pi (fun e ↦ (fun q : Bool × Bool ↦ q.1 && q.2) ⁻¹' t e) by ext f; simp,
          Measure.pi_pi]
        exact Finset.prod_congr rfl fun e _ ↦ by
          rw [← Measure.map_apply (measurable_of_finite _) (ht e), bernoulliMeasure_prod_map_and]
    _ = Bin(Fintype.card (OffDiagSym2 V), r) := (hasLaw_boolSum_binomial r).map_eq

/-- Explicit Erdős–Rényi QAP threshold `τ(n) = m p s₀² (1 - (m p s₀²)^(-2/5))`
(`eq:tau-er`, `main.tex:2693, 2753`). -/
noncomputable def erQapThreshold (p s₀ : ℕ → unitInterval) (n : ℕ) : ℝ :=
  let M := (n.choose 2 : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2
  M * (1 - M ^ (-(2 / 5 : ℝ)))

private lemma mul_log_one_div_le_two_sqrt {p : ℝ} (hp : 0 < p) :
    p * Real.log (1 / p) ≤ 2 * √p := by
  have hsq : 0 < √p := Real.sqrt_pos.mpr hp
  have hlog : Real.log (1 / p) = 2 * Real.log ((√p)⁻¹) := by
    rw [one_div]; nth_rw 1 [← Real.sq_sqrt hp.le]; rw [← inv_pow, Real.log_pow, Nat.cast_ofNat]
  have hle : Real.log ((√p)⁻¹) ≤ (√p)⁻¹ :=
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)).trans (by linarith)
  calc p * Real.log (1 / p) = 2 * p * Real.log ((√p)⁻¹) := by rw [hlog]; ring
    _ ≤ 2 * p * (√p)⁻¹ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * √p := by nth_rw 1 [← Real.sq_sqrt hp.le]; field_simp [hsq.ne']

private lemma er_eq_basic_bounds {n : ℕ} (hn : 3 ≤ n) {P S M K : ℝ}
    (hP0 : 0 < P) (hP1 : P < 1) (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (hM_def : M = (n.choose 2 : ℝ) * P * S ^ 2) (hK_def : K = Real.log (1 / P) - 1 + P)
    (heq : M * K = (n : ℝ) * Real.log n) :
    0 < M ∧ (n : ℝ) / 2 ≤ M ∧ M ≤ (n : ℝ) ^ 2 / 2 ∧ Real.log (1 / P) ≤ 2 * Real.log n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  have hK_pos : 0 < K :=
    lt_of_lt_of_le (by positivity) (hK_def ▸ half_sq_one_sub_le_erKL hP0 hP1)
  have hM_pos : 0 < M := pos_of_mul_pos_left (heq ▸ mul_pos hn_pos (by linarith)) hK_pos.le
  have hm_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have := two_mul_choose_two_real (by omega : 1 ≤ n); nlinarith
  have hS_sq_le : S ^ 2 ≤ 1 := by nlinarith
  have hP_le1 : P ≤ 1 := hP1.le
  have hM_le_half : M ≤ (n : ℝ) ^ 2 / 2 := by
    rw [hM_def]
    exact (by gcongr : (n.choose 2 : ℝ) * P * S ^ 2 ≤ ((n : ℝ) ^ 2 / 2) * 1 * 1).trans_eq (by ring)
  have hK_le_log : K ≤ Real.log (1 / P) := by rw [hK_def]; linarith
  have hPK_le : P * K ≤ 2 * √P :=
    (mul_le_mul_of_nonneg_left hK_le_log hP0.le).trans (mul_log_one_div_le_two_sqrt hP0)
  have hPK_nn : 0 ≤ P * K := mul_nonneg hP0.le hK_pos.le
  have hn_le_sqrtP : (n : ℝ) ≤ (n : ℝ) ^ 2 * √P := by
    calc (n : ℝ) ≤ (n : ℝ) * Real.log n := le_mul_of_one_le_right hn_pos.le hlog1
      _ = (n.choose 2 : ℝ) * S ^ 2 * (P * K) := by rw [← heq, hM_def]; ring
      _ ≤ ((n : ℝ) ^ 2 / 2) * 1 * (2 * √P) := by gcongr
      _ = (n : ℝ) ^ 2 * √P := by ring
  have hinv_le : 1 / P ≤ (n : ℝ) ^ 2 := (div_le_iff₀ hP0).mpr <|
    (by nlinarith : (1 : ℝ) ≤ ((n : ℝ) * √P) ^ 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hP0.le])
  have hlogP_le : Real.log (1 / P) ≤ 2 * Real.log n :=
    (Real.log_le_log (one_div_pos.mpr hP0) hinv_le).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
  have hM_ge : (n : ℝ) / 2 ≤ M := by
    have := heq ▸ mul_le_mul_of_nonneg_left (hK_le_log.trans hlogP_le) hM_pos.le; nlinarith
  exact ⟨hM_pos, hM_ge, hM_le_half, hlogP_le⟩

private lemma er_eq_gap_bound {n : ℕ} (hn : 16 ≤ n) {P S M K : ℝ}
    (hP0 : 0 < P) (hP1 : P < 1) (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (hM_def : M = (n.choose 2 : ℝ) * P * S ^ 2) (hK_def : K = Real.log (1 / P) - 1 + P)
    (heq : M * K = (n : ℝ) * Real.log n) : M ^ (-(2 / 5 : ℝ)) < 1 - P := by
  obtain ⟨hM_pos, hM_ge, hM_half, -⟩ :=
    er_eq_basic_bounds (by omega) hP0 hP1 hS0 hS1 hM_def hK_def heq
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  suffices h5 : 1 < (M ^ (2 / 5 : ℝ) * (1 - P)) ^ 5 by
    have hX : 1 < M ^ (2 / 5 : ℝ) * (1 - P) := by
      by_contra! hle; linarith [pow_le_one₀ (by positivity) hle (n := 5)]
    rw [Real.rpow_neg hM_pos.le]
    exact (inv_lt_iff_one_lt_mul₀ (Real.rpow_pos_of_pos hM_pos _)).mpr (by rwa [mul_comm] at hX)
  rw [mul_pow, ← Real.rpow_natCast (M ^ (2 / 5 : ℝ)) 5, ← Real.rpow_mul hM_pos.le]; norm_num
  rcases le_or_gt P (1 / 2) with hP_half | hP_half
  · have h1P : (1 / 2 : ℝ) ^ 5 ≤ (1 - P) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    nlinarith
  · have hK_ub : K ≤ 2 * (1 - P) ^ 2 := by
      have hlog : Real.log (1 / P) ≤ (1 - P) / P :=
        (Real.log_le_sub_one_of_pos (one_div_pos.mpr hP0)).trans_eq
          (show 1 / P - 1 = (1 - P) / P by field_simp [hP0.ne'])
      have h1 : K ≤ (1 - P) ^ 2 / P := by
        rw [hK_def]
        exact (by linarith : Real.log (1 / P) - 1 + P ≤ (1 - P) / P - 1 + P).trans_eq
          (by field_simp [hP0.ne']; ring)
      exact h1.trans (by rw [div_le_iff₀ hP0]; nlinarith [sq_nonneg (1 - P)])
    have hn_le_2M : (n : ℝ) ≤ 2 * M * (1 - P) ^ 2 :=
      ((le_mul_of_one_le_right hn_pos.le hlog1).trans_eq heq.symm).trans
        ((mul_le_mul_of_nonneg_left hK_ub hM_pos.le).trans_eq (by ring))
    have h1_le_n1P : 1 ≤ (n : ℝ) * (1 - P) ^ 2 := by
      have := hn_le_2M.trans (by nlinarith [sq_nonneg (1 - P)] : 2 * M * (1 - P) ^ 2 ≤
        (n : ℝ) ^ 2 * (1 - P) ^ 2)
      nlinarith
    have hmul1 : (n : ℝ) ^ 2 * (1 - P) ≤ 4 * M ^ 2 * (1 - P) ^ 5 := by
      have hsq1 : (n : ℝ) ^ 2 ≤ 4 * M ^ 2 * (1 - P) ^ 4 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hsq1 (sub_pos.mpr hP1).le]
    have hsq_big : 16 < ((n : ℝ) ^ 2 * (1 - P)) ^ 2 := by
      calc (16 : ℝ) < (n : ℝ) ^ 3 := by nlinarith
        _ ≤ (n : ℝ) ^ 3 * ((n : ℝ) * (1 - P) ^ 2) :=
            le_mul_of_one_le_right (by positivity) h1_le_n1P
        _ = ((n : ℝ) ^ 2 * (1 - P)) ^ 2 := by ring
    have hpos : 0 < (n : ℝ) ^ 2 * (1 - P) := by positivity
    nlinarith

private lemma er_eq_subleading_bound {n : ℕ} (hn : 2 ^ 25 ≤ n)
    (hlogn : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ)) {P S M K : ℝ}
    (hP0 : 0 < P) (hP1 : P < 1) (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (hM_def : M = (n.choose 2 : ℝ) * P * S ^ 2) (hK_def : K = Real.log (1 / P) - 1 + P)
    (heq : M * K = (n : ℝ) * Real.log n) :
    M ^ (3 / 5 : ℝ) * Real.log (1 / P) ≤ (n : ℝ) / 4 := by
  obtain ⟨hM_pos, -, hM_half, hlogP_le⟩ :=
    er_eq_basic_bounds (by omega) hP0 hP1 hS0 hS1 hM_def hK_def heq
  have hM_le_n2 : M ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_big : (33554432 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 33554432 ≤ n by omega)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  have hlogP_pos : 0 < Real.log (1 / P) := Real.log_pos (one_lt_one_div hP0 hP1)
  have hlog10 : (Real.log (n : ℝ)) ^ 10 ≤ (n : ℝ) :=
    (pow_le_pow_left₀ (by linarith) hlogn 10).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num)
  suffices h10 : (M ^ (3 / 5 : ℝ) * Real.log (1 / P)) ^ 10 ≤ ((n : ℝ) / 4) ^ 10 from
    le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) h10
  have hpow10 : (M ^ (3 / 5 : ℝ) * Real.log (1 / P)) ^ 10 = M ^ 6 * (Real.log (1 / P)) ^ 10 := by
    rw [mul_pow, ← Real.rpow_natCast (M ^ (3 / 5 : ℝ)) 10, ← Real.rpow_mul hM_pos.le,
      show (3 / 5 : ℝ) * (10 : ℕ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hpow10]
  have htail : (2 ^ 28 : ℝ) * (n : ℝ) ^ 8 ≤ ((n : ℝ) / 4) ^ 10 := by
    calc (2 ^ 28 : ℝ) * (n : ℝ) ^ 8 = ((2 ^ 48 : ℝ) * (n : ℝ) ^ 8) / 4 ^ 10 := by ring
      _ ≤ ((n : ℝ) ^ 2 * (n : ℝ) ^ 8) / 4 ^ 10 := by gcongr; nlinarith
      _ = ((n : ℝ) / 4) ^ 10 := by ring
  refine le_trans ?_ htail
  rcases le_or_gt P (1 / 2) with hP_half | hP_half
  · have hK_lb : 1 / 8 ≤ K := by
      have := hK_def ▸ half_sq_one_sub_le_erKL hP0 hP1; nlinarith
    have hM_ub : M ≤ 8 * (n : ℝ) * Real.log n := by nlinarith
    have hlog16 : (Real.log (n : ℝ)) ^ 16 ≤ (n : ℝ) ^ 2 :=
      ((pow_le_pow_right₀ hlog1 (by omega : 16 ≤ 20)).trans_eq (by ring)).trans
        (pow_le_pow_left₀ (by positivity) hlog10 2)
    calc M ^ 6 * (Real.log (1 / P)) ^ 10
        ≤ (8 * (n : ℝ) * Real.log n) ^ 6 * (2 * Real.log n) ^ 10 :=
          mul_le_mul (pow_le_pow_left₀ hM_pos.le hM_ub 6)
            (pow_le_pow_left₀ hlogP_pos.le hlogP_le 10) (by positivity) (by positivity)
      _ = (2 ^ 28 : ℝ) * (n : ℝ) ^ 6 * (Real.log n) ^ 16 := by ring
      _ ≤ (2 ^ 28 : ℝ) * (n : ℝ) ^ 6 * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog16 (by positivity)
      _ = (2 ^ 28 : ℝ) * (n : ℝ) ^ 8 := by ring
  · have hM1P : M * (1 - P) ^ 2 ≤ 2 * (n : ℝ) * Real.log n := by
      have := mul_le_mul_of_nonneg_left (hK_def ▸ half_sq_one_sub_le_erKL hP0 hP1) hM_pos.le
      nlinarith
    have hlogP_ub : Real.log (1 / P) ≤ 2 * (1 - P) :=
      ((Real.log_le_sub_one_of_pos (one_div_pos.mpr hP0)).trans_eq
        (show 1 / P - 1 = (1 - P) / P by field_simp [hP0.ne'])).trans
        (by rw [div_le_iff₀ hP0]; nlinarith)
    have hlog5 : (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) :=
      (pow_le_pow_right₀ hlog1 (by omega : 5 ≤ 10)).trans hlog10
    calc M ^ 6 * (Real.log (1 / P)) ^ 10
        ≤ M ^ 6 * (2 * (1 - P)) ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogP_pos.le hlogP_ub 10) (by positivity)
      _ = 1024 * M * (M * (1 - P) ^ 2) ^ 5 := by ring
      _ ≤ 1024 * (n : ℝ) ^ 2 * (2 * (n : ℝ) * Real.log n) ^ 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_le_n2 (by norm_num))
            (pow_le_pow_left₀ (by positivity) hM1P 5) (by positivity) (by positivity)
      _ = (2 ^ 15 : ℝ) * (n : ℝ) ^ 7 * (Real.log n) ^ 5 := by ring
      _ ≤ (2 ^ 15 : ℝ) * (n : ℝ) ^ 7 * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog5 (by positivity)
      _ ≤ (2 ^ 28 : ℝ) * (n : ℝ) ^ 8 := by nlinarith [pow_nonneg hn_pos.le 8]

private lemma erOverlap_natCast_eq {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (A B : OffDiagSym2 V → Bool) :
    (∑ e : OffDiagSym2 V, boolToRealGraph A e * boolToRealGraph B (graphEdgePerm π e)) =
      ((∑ e : OffDiagSym2 V, (if A e && B (graphEdgePerm π e) then 1 else 0 : ℕ)) : ℝ) := by
  push_cast; refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold boolToRealGraph; cases A e <;> cases B (graphEdgePerm π e) <;> simp

private lemma erQap_planted_tail_le {n : ℕ} (hn : 3 ≤ n) {p s₀ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (heq : (n.choose 2 : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2 *
        (Real.log (1 / (p : ℝ)) - 1 + (p : ℝ)) = (n : ℝ) * Real.log n) :
    (erPlantedMeasure (Fin n) p s₀).real
      {q | erQapStat (Fin n) q < erQapThreshold (fun _ ↦ p) (fun _ ↦ s₀) n} ≤
      Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) := by
  set M : ℝ := (n.choose 2 : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2
  set δ : ℝ := M ^ (-(2 / 5 : ℝ))
  obtain ⟨hM_pos, hM_ge, -, -⟩ :=
    er_eq_basic_bounds hn hp0 hp1 s₀.2.1 s₀.2.2 (rfl : M = _) rfl heq
  have hδ_nn : 0 ≤ δ := Real.rpow_nonneg hM_pos.le _
  refine bind_uniform_measureReal_le
    (measurableSet_lt (measurable_of_finite _) measurable_const) (Real.exp_pos _).le fun π ↦ ?_
  set r : unitInterval := unitIntervalMul (unitIntervalMul p s₀) s₀
  have hlaw := hasLaw_erPlantedCond_overlap p s₀ π
  have hcard : Fintype.card (OffDiagSym2 (Fin n)) = n.choose 2 := by
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  have hr_coe : ((Fintype.card (OffDiagSym2 (Fin n)) : ℝ) * (r : ℝ)) = M := by
    rw [hcard]; simp only [r, M, coe_unitIntervalMul]; ring
  have hsub : {q : (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) |
      erQapStat (Fin n) q < erQapThreshold (fun _ ↦ p) (fun _ ↦ s₀) n} ⊆
      {q | ((∑ e : OffDiagSym2 (Fin n),
        (if q.1 e && q.2 (graphEdgePerm π e) then 1 else 0 : ℕ)) : ℝ) ≤
        (1 - δ) * ((Fintype.card (OffDiagSym2 (Fin n)) : ℝ) * (r : ℝ))} := fun q hq ↦ by
    change erQapStat (Fin n) q < M * (1 - δ) at hq
    rw [erQapStat_def] at hq
    have hle := sum_mul_le_qapStat π (boolToRealGraph q.1) (boolToRealGraph q.2)
    rw [erOverlap_natCast_eq] at hle
    change _ ≤ (1 - δ) * _; rw [hr_coe]; linarith
  have hprob : (erPlantedCondMeasure (Fin n) p s₀ π).real
      {q | ((∑ e : OffDiagSym2 (Fin n),
        (if q.1 e && q.2 (graphEdgePerm π e) then 1 else 0 : ℕ)) : ℝ) ≤
        (1 - δ) * ((Fintype.card (OffDiagSym2 (Fin n)) : ℝ) * (r : ℝ))} =
      Bin(Fintype.card (OffDiagSym2 (Fin n)), r).real
        {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((Fintype.card (OffDiagSym2 (Fin n)) : ℝ) * (r : ℝ))} := by
    rw [← hlaw.map_eq, map_measureReal_apply (measurable_of_finite _) MeasurableSet.of_discrete]
    congr 1; ext q; simp
  refine (measureReal_mono hsub).trans
    (hprob.trans_le ((binomial_chernoff_left _ r hδ_nn).trans ?_))
  rw [hr_coe]; refine Real.exp_le_exp.mpr ?_
  have hn_pos : (0 : ℝ) < n := by positivity
  have hδ2M : δ ^ 2 * M = M ^ (1 / 5 : ℝ) := by
    dsimp [δ]; rw [← Real.rpow_natCast (M ^ _) 2, ← Real.rpow_mul hM_pos.le,
      ← Real.rpow_add_one hM_pos.ne']; norm_num
  have hM5 : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) ≤ M ^ (1 / 5 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) ?_
    have h1 : ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = (n : ℝ) / 32 := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 5, ← Real.rpow_mul hn_pos.le]; norm_num; ring
    have h2 : (M ^ (1 / 5 : ℝ)) ^ 5 = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
    rw [h1, h2]; linarith
  rw [show -(δ ^ 2 / 2) * M = -(1 / 2 : ℝ) * (δ ^ 2 * M) by ring, hδ2M]; linarith

private lemma erQap_null_perm_tail {n : ℕ} (hn : 16 ≤ n) {p s₀ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (heq : (n.choose 2 : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2 *
        (Real.log (1 / (p : ℝ)) - 1 + (p : ℝ)) = (n : ℝ) * Real.log n)
    (π : Equiv.Perm (Fin n)) :
    (erNullMeasure (Fin n) p s₀).real
      {q | erQapThreshold (fun _ ↦ p) (fun _ ↦ s₀) n ≤
        ∑ e : OffDiagSym2 (Fin n),
          boolToRealGraph q.1 e * boolToRealGraph q.2 (graphEdgePerm π e)} ≤
      Real.exp (-(n : ℝ) * Real.log n +
        ((n.choose 2 : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2) ^ (3 / 5 : ℝ) * Real.log (1 / (p : ℝ))) := by
  set P : ℝ := (p : ℝ); set S : ℝ := (s₀ : ℝ)
  set M : ℝ := (n.choose 2 : ℝ) * P * S ^ 2
  set δ : ℝ := M ^ (-(2 / 5 : ℝ))
  obtain ⟨hM_pos, -, -, -⟩ :=
    er_eq_basic_bounds (by omega) hp0 hp1 s₀.2.1 s₀.2.2 (rfl : M = _) rfl heq
  have hδ_lt : δ < 1 - P := er_eq_gap_bound hn hp0 hp1 s₀.2.1 s₀.2.2 (rfl : M = _) rfl heq
  have h1δ_pos : 0 < 1 - δ := by linarith
  set η : ℝ := (1 - δ) / P - 1
  have hη_nn : 0 ≤ η := by dsimp [η]; rw [sub_nonneg, le_div_iff₀ hp0]; linarith
  set ps := unitIntervalMul p s₀; set r := unitIntervalMul ps ps
  have hcard : Fintype.card (OffDiagSym2 (Fin n)) = n.choose 2 := by
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  have hμ_eq : ((Fintype.card (OffDiagSym2 (Fin n)) : ℝ) * (r : ℝ)) = P * M := by
    rw [hcard]; simp only [r, ps, M, P, S, coe_unitIntervalMul]; ring
  have hτ_eq : (1 + η) * ((Fintype.card (OffDiagSym2 (Fin n)) : ℝ) * (r : ℝ)) = M * (1 - δ) := by
    rw [hμ_eq]; dsimp [η]; field_simp [hp0.ne']; ring
  have hlaw := hasLaw_erNull_overlap p s₀ π
  have hprob : (erNullMeasure (Fin n) p s₀).real
      {q | erQapThreshold (fun _ ↦ p) (fun _ ↦ s₀) n ≤
        ∑ e : OffDiagSym2 (Fin n),
          boolToRealGraph q.1 e * boolToRealGraph q.2 (graphEdgePerm π e)} =
      Bin(Fintype.card (OffDiagSym2 (Fin n)), r).real
        {k : ℕ | (1 + η) * ((Fintype.card (OffDiagSym2 (Fin n)) : ℝ) * (r : ℝ)) ≤ (k : ℝ)} := by
    change (erNullMeasure (Fin n) p s₀).real {q | M * (1 - δ) ≤ _} = _
    simp_rw [erOverlap_natCast_eq, ← hτ_eq]
    rw [← hlaw.map_eq, map_measureReal_apply (measurable_of_finite _) MeasurableSet.of_discrete]
    congr 1; ext q; simp
  rw [hprob]
  refine (binomial_chernoff_right _ r hη_nn).trans (Real.exp_le_exp.mpr ?_)
  rw [hμ_eq]
  have h1η : 1 + η = (1 - δ) / P := by dsimp [η]; ring
  have hlog_div : Real.log ((1 - δ) / P) = Real.log (1 - δ) + Real.log (1 / P) := by
    rw [div_eq_mul_one_div, Real.log_mul h1δ_pos.ne' (one_div_pos.mpr hp0).ne']
  have h1δ_log : -1 ≤ (1 - δ) * Real.log (1 - δ) - (1 - δ) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1δ_pos)
    rw [Real.log_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv h1δ_pos.le
    have hsimp : (1 - δ) * ((1 - δ)⁻¹ - 1) = 1 - (1 - δ) := by field_simp [h1δ_pos.ne']
    linarith
  have hrate_id : (P * M) * ((1 + η) * Real.log (1 + η) - η) =
      M * (((1 - δ) * Real.log (1 - δ) - (1 - δ)) + (1 - δ) * Real.log (1 / P) + P) := by
    rw [h1η, hlog_div]; dsimp [η]; field_simp [hp0.ne']; ring
  have hMδ : M * δ = M ^ (3 / 5 : ℝ) := by
    dsimp [δ]; rw [← Real.rpow_one_add' hM_pos.le (by norm_num)]; norm_num
  have hrate_lb : (n : ℝ) * Real.log n - M ^ (3 / 5 : ℝ) * Real.log (1 / P) ≤
      (P * M) * ((1 + η) * Real.log (1 + η) - η) := by
    rw [hrate_id]
    calc (n : ℝ) * Real.log n - M ^ (3 / 5 : ℝ) * Real.log (1 / P)
        = M * (Real.log (1 / P) - 1 + P) - (M * δ) * Real.log (1 / P) := by rw [heq, hMδ]
      _ = M * (-1 + (1 - δ) * Real.log (1 / P) + P) := by ring
      _ ≤ M * (((1 - δ) * Real.log (1 - δ) - (1 - δ)) + (1 - δ) * Real.log (1 / P) + P) :=
          mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
  change -(P * M) * ((1 + η) * Real.log (1 + η) - η) ≤
    -(n : ℝ) * Real.log n + M ^ (3 / 5 : ℝ) * Real.log (1 / P)
  linarith

/-- **Theorem 2 positive part at equality (`thm:er`, `eq:2upperbound_eq`, `main.tex:2686-2770`)**:
when `m p n (s₀ n)² (log (1 / p n) - 1 + p n) = n log n` eventually, the explicit QAP threshold
test `(erQapStat, erQapThreshold p s₀)` achieves strong detection. -/
theorem achievesStrongDetection_erQapStat_eq {p s₀ : ℕ → unitInterval}
    (hp : ∀ᶠ (n : ℕ) in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (heq : ∀ᶠ (n : ℕ) in atTop, (n.choose 2 : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2 *
        (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ)) = (n : ℝ) * Real.log n) :
    AchievesStrongDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s₀ n))
      (fun n ↦ erNullMeasure (Fin n) (p n) (s₀ n))
      (fun n ↦ erQapStat (Fin n)) (erQapThreshold p s₀) := by
  rw [achievesStrongDetection_iff, show (0 : ℝ) = 0 + 0 by ring]
  refine Tendsto.add ?_ ?_
  · have hbd : ∀ᶠ n : ℕ in atTop,
        (erPlantedMeasure (Fin n) (p n) (s₀ n)).real
          {q | erQapStat (Fin n) q < erQapThreshold p s₀ n} ≤
        Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 3, hp, heq] with n hn ⟨hp0, hp1⟩ heqn
      exact erQap_planted_tail_le hn hp0 hp1 heqn
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbd
      (tendsto_exp_neg_const_mul_rpow (by norm_num) (by norm_num))
  · have hbd : ∀ᶠ n : ℕ in atTop,
        (erNullMeasure (Fin n) (p n) (s₀ n)).real
          {q | erQapThreshold p s₀ n ≤ erQapStat (Fin n) q} ≤
        Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (2 ^ 25), log_le_rpow_tenth, hp, heq]
        with n hn hlogn ⟨hp0, hp1⟩ heqn
      set M : ℝ := (n.choose 2 : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2
      have hunion_eq : {q : (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) |
          erQapThreshold p s₀ n ≤ erQapStat (Fin n) q} =
          ⋃ π : Equiv.Perm (Fin n), {q | erQapThreshold p s₀ n ≤
            ∑ e, boolToRealGraph q.1 e * boolToRealGraph q.2 (graphEdgePerm π e)} := by
        ext q; simpa only [erQapStat_def, Set.mem_ofPred_eq, Set.mem_iUnion] using
          Set.ext_iff.mp (ge_qapStat_eq_iUnion (V := Fin n) (erQapThreshold p s₀ n))
            (boolToRealGraph q.1, boolToRealGraph q.2)
      have hunion : (erNullMeasure (Fin n) (p n) (s₀ n)).real
          {q | erQapThreshold p s₀ n ≤ erQapStat (Fin n) q} ≤
          (n.factorial : ℝ) *
            Real.exp (-(n : ℝ) * Real.log n + M ^ (3 / 5 : ℝ) * Real.log (1 / (p n : ℝ))) := by
        rw [hunion_eq]
        refine (measureReal_iUnion_fintype_le _).trans
          ((Finset.sum_le_sum fun π _ ↦ erQap_null_perm_tail (by omega) hp0 hp1 heqn π).trans ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      refine hunion.trans ((mul_le_mul_of_nonneg_right
        (factorial_le_exp_stirling (by omega)) (Real.exp_pos _).le).trans ?_)
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsub := er_eq_subleading_bound hn hlogn hp0 hp1 (s₀ n).2.1 (s₀ n).2.2
        (rfl : M = _) rfl heqn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn_big : (33554432 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 33554432 ≤ n by omega)
      have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) / 4 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) ?_
        have hlog10 : (Real.log (n : ℝ)) ^ 10 ≤ (n : ℝ) :=
          (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogn 10).trans_eq
            (by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num)
        have hn10 : (n : ℝ) ≤ ((n : ℝ) / 4) ^ 10 := by
          rw [div_pow]
          have h9 : (4 ^ 10 : ℝ) ≤ (n : ℝ) ^ 9 :=
            le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn_big 9)
          have hmul := mul_le_mul_of_nonneg_right h9 hn_pos.le
          rw [show (n : ℝ) ^ 9 * (n : ℝ) = (n : ℝ) ^ 10 by ring] at hmul
          norm_num at hmul ⊢; linarith
        exact hlog10.trans hn10
      rw [Real.rpow_one]; linarith
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbd
      (tendsto_exp_neg_const_mul_rpow (by norm_num) (by norm_num))

/-- **Unlabeled Erdős–Rényi QAP strong detection at equality (`prob:HypTesting`, `thm:er`)**. -/
theorem achievesStrongDetection_unlabeledErQapStat_eq {p s₀ : ℕ → unitInterval}
    (hp : ∀ᶠ (n : ℕ) in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (heq : ∀ᶠ (n : ℕ) in atTop, (n.choose 2 : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2 *
        (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ)) = (n : ℝ) * Real.log n) :
    AchievesStrongDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s₀ n))
      (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s₀ n))
      (fun n ↦ unlabeledErQapStat (Fin n)) (erQapThreshold p s₀) := by
  simp_rw [erUnlabeledPlantedMeasure_def, erUnlabeledNullMeasure_def]
  rw [achievesStrongDetection_unlabeled_iff_comp _ _ _ (fun n ↦ measurable_unlabeledErQapStat _)]
  exact achievesStrongDetection_erQapStat_eq hp heq

/-- **Theorem 2 positive part (`thm:er`, `eq:2upperbound`, `main.tex:1000-1006, 2679-2770`)**:
if `0 < p n < 1` and `2 log n / ((n - 1) p n (log (1 / p n) - 1 + p n)) ≤ (s n)^2` eventually,
then `probTvDist (erPlantedMeasure (Fin n) (p n) (s n)) (erNullMeasure (Fin n) (p n) (s n)) → 1`. -/
theorem tendsto_probTvDist_erPlanted_one {p s : ℕ → unitInterval}
    (hp : ∀ᶠ (n : ℕ) in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (hs_lb : ∀ᶠ (n : ℕ) in atTop, 2 * Real.log n /
      (((n : ℝ) - 1) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ))) ≤ (s n : ℝ) ^ 2) :
    Tendsto (fun n ↦ probTvDist (erPlantedMeasure (Fin n) (p n) (s n))
      (erNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun n ↦
    √(2 * Real.log n / (((n : ℝ) - 1) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ))))
  let s₀ : ℕ → unitInterval := fun n ↦
    ⟨min (s n : ℝ) (r n), le_min (s n).2.1 (Real.sqrt_nonneg _), (min_le_left _ _).trans (s n).2.2⟩
  have heq : ∀ᶠ (n : ℕ) in atTop, (n.choose 2 : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2 *
      (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ)) = (n : ℝ) * Real.log n := by
    filter_upwards [eventually_ge_atTop 2, hp, hs_lb] with n hn ⟨hp0, hp1⟩ hslb
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
    have hK_pos : 0 < Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ) :=
      lt_of_lt_of_le (by positivity) (half_sq_one_sub_le_erKL hp0 hp1)
    have hs₀_eq : (s₀ n : ℝ) = r n :=
      min_eq_right ((Real.sqrt_sq (s n).2.1) ▸ Real.sqrt_le_sqrt hslb)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [hs₀_eq, Real.sq_sqrt (by positivity)]
    field_simp [hn1_pos.ne', hp0.ne', hK_pos.ne']
    nlinarith [two_mul_choose_two_real (by omega : 1 ≤ n)]
  have hstrong₀ := achievesStrongDetection_erQapStat_eq hp heq
  rw [achievesStrongDetection_iff] at hstrong₀
  have h0 := squeeze_zero (fun n ↦ sub_nonneg.mpr (probTvDist_le_one _ _))
    (fun n ↦ (sub_le_sub_left (probTvDist_erPlanted_mono (Fin n) (p n) (min_le_left _ _)) 1).trans
      (one_sub_probTvDist_le_testingError _ _ (measurable_erQapStat _) _)) hstrong₀
  simpa only [sub_sub_cancel, sub_zero] using h0.const_sub 1

/-- **Unlabeled Theorem 2 positive part (`prob:HypTesting`, `thm:er`)**:
`probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))`
`(erUnlabeledNullMeasure (Fin n) (p n) (s n)) → 1`. -/
theorem tendsto_probTvDist_erUnlabeledPlanted_one {p s : ℕ → unitInterval}
    (hp : ∀ᶠ (n : ℕ) in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (hs_lb : ∀ᶠ (n : ℕ) in atTop, 2 * Real.log n /
      (((n : ℝ) - 1) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ))) ≤ (s n : ℝ) ^ 2) :
    Tendsto (fun n ↦ probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
      (erUnlabeledNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 1) := by
  simp_rw [probTvDist_erUnlabeled_eq]; exact tendsto_probTvDist_erPlanted_one hp hs_lb

/-- **Existence of measurable unlabeled strong-detection tests in Theorem 2 (`thm:er`)**. -/
theorem exists_achievesStrongDetection_erUnlabeled {p s : ℕ → unitInterval}
    (hp : ∀ᶠ (n : ℕ) in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (hs_lb : ∀ᶠ (n : ℕ) in atTop, 2 * Real.log n /
      (((n : ℝ) - 1) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ))) ≤ (s n : ℝ) ^ 2) :
    ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesStrongDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ := by
  have htv := tendsto_probTvDist_erUnlabeledPlanted_one hp hs_lb
  refine ⟨fun n u ↦ ((erUnlabeledPlantedMeasure (Fin n) (p n) (s n)).rnDeriv
      (erUnlabeledNullMeasure (Fin n) (p n) (s n)) u).toReal,
    fun _ ↦ 1, fun _ ↦ measurable_unlabeledPair_of_finite _, ?_⟩
  rw [achievesStrongDetection_iff]
  have h0 : Tendsto (fun n ↦ 1 - probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
      (erUnlabeledNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 0) := by
    simpa only [sub_self] using Tendsto.const_sub 1 htv
  refine h0.congr' ?_
  filter_upwards [hp] with n ⟨hp0, hp1⟩
  have hps : (p n : ℝ) * (s n : ℝ) < 1 := by nlinarith [(s n).2.1, (s n).2.2]
  have hac : erUnlabeledPlantedMeasure (Fin n) (p n) (s n) ≪
      erUnlabeledNullMeasure (Fin n) (p n) (s n) := by
    rw [erUnlabeledPlantedMeasure_def, erUnlabeledNullMeasure_def]
    exact (erPlanted_absolutelyContinuous (Fin n) hp0 hps).map
      (measurable_toUnlabeledGraph.prodMap measurable_toUnlabeledGraph)
  exact (testingError_likelihoodRatio_eq _ _ hac).symm

/-- **Existence of measurable strong-detection tests in Theorem 2 (`thm:er`)**. -/
theorem exists_achievesStrongDetection_er {p s : ℕ → unitInterval}
    (hp : ∀ᶠ (n : ℕ) in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1)
    (hs_lb : ∀ᶠ (n : ℕ) in atTop, 2 * Real.log n /
      (((n : ℝ) - 1) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ))) ≤ (s n : ℝ) ^ 2) :
    ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesStrongDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ := by
  obtain ⟨T, τ, hT, hdet⟩ := exists_achievesStrongDetection_erUnlabeled hp hs_lb
  simp_rw [erUnlabeledPlantedMeasure_def, erUnlabeledNullMeasure_def] at hdet
  rw [achievesStrongDetection_unlabeled_iff_comp _ _ _ hT] at hdet
  exact ⟨fun n q ↦ T n (toUnlabeledGraph q.1, toUnlabeledGraph q.2), τ,
    fun _ ↦ measurable_of_finite _, hdet⟩

end ErdosRenyiPositive

end Papers.arxiv_2008_10097
