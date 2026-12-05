module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schaden, Elisabeth Ullmann,
   "Asymptotic Analysis of Multilevel Best Linear Unbiased Estimators", arXiv:2012.03658,
   https://arxiv.org/abs/2012.03658. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03658.BLUEModel
public import Papers.arxiv_2012_03658.RichardsonDefs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Field.GeomSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Richardson Extrapolation Bias, Variance, Cost, and Weighted Basis Estimates

Formalizes the inductive Richardson extrapolation (RE) asymptotic error expansion, the
$(\mathrm{RE}, \mathrm{M1})$--$(\mathrm{RE}, \mathrm{M3})$ bias, variance, quadratic-form, and
group-cost bounds, the linear independence of RE vectors and RE difference vectors, the weighted
RE basis representation, uniform boundedness of the weighted RE coefficients for $s \le t$, and
the $(\mathrm{WRE}, \mathrm{M1})$--$(\mathrm{WRE}, \mathrm{M3})$ bounds from Sections 3.5--3.6 and
Appendices B--C of Schaden and Ullmann (`arXiv:2012.03658`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_03658.reVector_shifted_expansion`: inductive elimination of lower-order
  error terms.
- `Papers.arxiv_2012_03658.reVector_l2_error_bound`,
  `Papers.arxiv_2012_03658.reModelGroup_cost_bound`,
  `Papers.arxiv_2012_03658.reVector_bias_variance_cost`,
  `Papers.arxiv_2012_03658.reVector_sub_dotProduct_mulVec_le`: bias, variance, quadratic-form,
  and group-cost estimates for Richardson extrapolation.
- `Papers.arxiv_2012_03658.linearIndependent_reVector`,
  `Papers.arxiv_2012_03658.linearIndependent_reDiffVector`,
  `Papers.arxiv_2012_03658.reDiffBasis`, `Papers.arxiv_2012_03658.weightedRECoeff`,
  `Papers.arxiv_2012_03658.reVector_eq_sum_weightedRECoeff`,
  `Papers.arxiv_2012_03658.weightedRECoeff_self`: basis property of the RE difference vectors
  and weighted RE basis representation.
- `Papers.arxiv_2012_03658.weightedRECoeff_bounded`,
  `Papers.arxiv_2012_03658.weightedRE_bias_variance_cost`,
  `Papers.arxiv_2012_03658.weightedRE_sub_dotProduct_mulVec_le`: uniform weight boundedness for
  $s \le t$ and weighted RE estimates.

## Source correspondence

- `\label{equation_re_small_expansion}` (Appendix B): `reVector_shifted_expansion`.
- `\label{lemma_re_bias_variance}`,
  `\label{equation_M3_re}`: `reVector_l2_error_bound`, `reModelGroup_cost_bound`,
  `reVector_bias_variance_cost`, `reVector_sub_dotProduct_mulVec_le`.
- `\label{equation_re_basis}`: `linearIndependent_reVector`, `linearIndependent_reDiffVector`,
  `reDiffBasis`, `weightedRECoeff`, `reVector_eq_sum_weightedRECoeff`, `weightedRECoeff_self`.
- `\label{lemma_weighted_re_bias_variance}`,
  `\label{equation_M3_wre}` (Appendix C): `weightedRECoeff_bounded`,
  `weightedRE_bias_variance_cost`, `weightedRE_sub_dotProduct_mulVec_le`.

## Formalization Notes

In the proof of `\label{lemma_weighted_re_bias_variance}` (Appendix C), the source writes
$D^{L - t} v^{t, t} = \sum_{k = 1}^t d_k v^{L - t + k, s}$ starting the sum at $k = 1$; however,
$D v^{k, s} = v^{k + 1, s}$ holds for $k \ge \max(s - 1, 1)$ (not for $1 \le k < s - 1$, where
$v^{k + 1, s}$ involves a linear combination). Expanding $v^{r, t}$ in the span of
$\{v^{j, s} \mid \max(s - 1, 1) \le j \le r\}$ (starting from $v^{r, t} = v^{r, s}$ at
$r = \max(s - 1, 1)$ when $s \le t$) makes the shift identity
$D^{L - r_0} v^{j, s} = v^{L - r_0 + j, s}$ valid for every summand and yields the claimed uniform
bound $|a_k| \le c$.
-/

public section

namespace Papers.arxiv_2012_03658

open scoped BigOperators
open MeasureTheory Matrix ProbabilityTheory

/-! ### Helper lemmas for $L^2$ and finite sums -/

private lemma sum_fin_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    ∑ i : Fin n, f i = ∑ j ∈ Finset.range n, if hj : j < n then f ⟨j, hj⟩ else 0 := by
  refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.mpr i.isLt
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro j hj; exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
  · intro i _; rw [dite_eq_left i.isLt]

private lemma memLp_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_mem : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
    have hs_mem : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hsum]
    exact ha_mem.add hs_mem

private lemma integral_sq_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, (f ω + g ω) ^ 2 ∂μ ≤ 2 * ∫ ω, f ω ^ 2 ∂μ + 2 * ∫ ω, g ω ^ 2 ∂μ := by
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) μ := hg.integrable_sq
  have hfg2 : Integrable (fun ω ↦ (f ω + g ω) ^ 2) μ := (hf.add hg).integrable_sq
  have hpoint : ∀ ω, (f ω + g ω) ^ 2 ≤ 2 * f ω ^ 2 + 2 * g ω ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg (f ω - g ω)]
  calc ∫ ω, (f ω + g ω) ^ 2 ∂μ
      ≤ ∫ ω, (2 * f ω ^ 2 + 2 * g ω ^ 2) ∂μ :=
        integral_mono hfg2 ((hf2.const_mul 2).add (hg2.const_mul 2)) hpoint
    _ = 2 * ∫ ω, f ω ^ 2 ∂μ + 2 * ∫ ω, g ω ^ 2 ∂μ := by
        rw [integral_add (hf2.const_mul 2) (hg2.const_mul 2),
          integral_const_mul, integral_const_mul]

private lemma integral_sq_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, (f ω - g ω) ^ 2 ∂μ ≤ 2 * ∫ ω, f ω ^ 2 ∂μ + 2 * ∫ ω, g ω ^ 2 ∂μ := by
  have h := integral_sq_add_le hf hg.neg
  simpa [sub_eq_add_neg] using h

private lemma integral_sq_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℝ) (f : Ω → ℝ) :
    ∫ ω, (c * f ω) ^ 2 ∂μ = c ^ 2 * ∫ ω, f ω ^ 2 ∂μ := by
  simp_rw [mul_pow]
  exact integral_const_mul (c ^ 2) (fun ω ↦ f ω ^ 2)

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have hv : 0 ≤ variance f μ := variance_nonneg f μ
  rw [variance_eq_sub hf] at hv
  simp only [Pi.pow_apply] at hv
  linarith

private lemma abs_integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) {B : ℝ}
    (hB : ∫ ω, f ω ^ 2 ∂μ ≤ B) :
    |∫ ω, f ω ∂μ| ≤ Real.sqrt B := by
  have h1 : (∫ ω, f ω ∂μ) ^ 2 ≤ B := le_trans (sq_integral_le_integral_sq hf) hB
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h1

private lemma two_rpow_neg_shift (a : ℕ) (g : ℝ) :
    (2 : ℝ) ^ (-((a : ℕ) : ℝ) * g) = (2 : ℝ) ^ g * (2 : ℝ) ^ (-((a + 1 : ℕ) : ℝ) * g) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  ring

/-! ### Inductive RE expansion and `(RE, M1)`--`(RE, M3)` estimates -/

private lemma shifted_reVector_sum_step {L k q ℓ₀ : ℕ} {γ : ℕ → ℝ} {ZSeq : ℕ → ℝ}
    (hkL : k + 1 ≤ L - ℓ₀) :
    ∑ i : Fin (L - ℓ₀), (downShiftMatrix L *ᵥ reVector L γ k q) ⟨i.val, by omega⟩ *
      ZSeq (i.val + 1 + ℓ₀) =
    ∑ i : Fin (L - (ℓ₀ + 1)), reVector L γ k q ⟨i.val, by omega⟩ *
      ZSeq (i.val + 1 + (ℓ₀ + 1)) := by
  have hsplit :
      ∑ i : Fin (L - ℓ₀), (downShiftMatrix L *ᵥ reVector L γ k q) ⟨i.val, by omega⟩ *
        ZSeq (i.val + 1 + ℓ₀) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (L - ℓ₀) ↦ 0 < i.val),
        (downShiftMatrix L *ᵥ reVector L γ k q) ⟨i.val, by omega⟩ *
          ZSeq (i.val + 1 + ℓ₀) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
    rw [downShiftMatrix_mulVec_zero _ _ (by dsimp; exact hi), zero_mul]
  rw [hsplit]
  refine Finset.sum_bij
    (fun i hi ↦ ⟨i.val - 1, by
      rw [Finset.mem_filter] at hi
      have := hi.2
      have := i.isLt
      omega⟩) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_filter] at hi₁ hi₂
    have h₁ := hi₁.2
    have h₂ := hi₂.2
    have hv : i₁.val - 1 = i₂.val - 1 := by simpa using congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro j _
    exact ⟨⟨j.val + 1, by omega⟩, by simp, Fin.ext (Nat.add_sub_cancel j.val 1)⟩
  · intro i hi
    rw [Finset.mem_filter] at hi
    rw [downShiftMatrix_mulVec_succ _ _ (by dsimp; exact hi.2)]
    have hadd : i.val + 1 + ℓ₀ = (i.val - 1) + 1 + (ℓ₀ + 1) := by
      have := hi.2
      omega
    dsimp only
    rw [hadd]

private lemma reVector_shifted_expansion_aux {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω}
    {q : ℕ} {γ : ℕ → ℝ} {γCost : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ q γ γCost) :
    ∀ k, 1 ≤ k → k < q →
      ∃ (cCoeff : ℕ → Ω → ℝ) (Ck : ℝ) (ℓMin : ℕ),
        0 < Ck ∧
        (∀ j, k + 1 ≤ j → j < q → MemLp (cCoeff j) 2 μ) ∧
        ∀ (L ℓ₀ : ℕ), k ≤ L - ℓ₀ → ℓMin ≤ ℓ₀ + 1 →
          ∫ ω, (∑ i : Fin (L - ℓ₀), reVector L γ k q ⟨i.val, by omega⟩ *
            ZSeq (i.val + 1 + ℓ₀) ω - Z ω -
            ∑ j ∈ Finset.Ico (k + 1) q,
              cCoeff j ω * (2 : ℝ) ^ (-((k + ℓ₀ : ℕ) : ℝ) * γ j)) ^ 2 ∂μ ≤
            Ck * (2 : ℝ) ^ (-2 * ((k + ℓ₀ : ℕ) : ℝ) * γ q) := by
  intro k hk1 hkq
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rcases hexp.exists_expansion with ⟨cCoeff, Crem, ℓMin, hCrem, hcMem, hbound⟩
      refine ⟨cCoeff, Crem, max 1 ℓMin, hCrem, hcMem, ?_⟩
      intro L ℓ₀ hL hℓ₀
      have hsum_eq : ∀ ω,
          ∑ i : Fin (L - ℓ₀), reVector L γ 1 q ⟨i.val, by omega⟩ * ZSeq (i.val + 1 + ℓ₀) ω =
            ZSeq (1 + ℓ₀) ω := by
        intro ω
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro i _ hi
          have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      simp_rw [hsum_eq]
      have harg : 1 + ℓ₀ = ℓ₀ + 1 := Nat.add_comm 1 ℓ₀
      rw [harg]
      exact hbound (ℓ₀ + 1) hℓ₀
    · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rcases ih hk1' (by omega) with ⟨cPrev, Cprev, ℓMin, hCprev, hcPrevMem, hPrevBound⟩
      set a : ℝ := (2 : ℝ) ^ γ (k + 1)
      have ha_gt : 1 < a :=
        one_lt_two_rpow_gamma hexp.gamma_one hexp.gamma_strictMono (by omega) (by omega)
      have hden_pos : 0 < a - 1 := sub_pos.mpr ha_gt
      have hden_ne : a - 1 ≠ 0 := ne_of_gt hden_pos
      let cNew : ℕ → Ω → ℝ := fun j ω ↦
        (a - 1)⁻¹ * (a - (2 : ℝ) ^ γ j) * cPrev j ω
      let Cnew : ℝ :=
        2 * ((a / (a - 1)) ^ 2 + ((a - 1)⁻¹) ^ 2 * (2 : ℝ) ^ (2 * γ q)) * Cprev
      have hCnew_pos : 0 < Cnew := by
        have h1 : 0 < a / (a - 1) := div_pos (by linarith) hden_pos
        have h2 : 0 < (2 : ℝ) ^ (2 * γ q) := Real.rpow_pos_of_pos (by norm_num) _
        positivity
      refine ⟨cNew, Cnew, ℓMin, hCnew_pos, ?_, ?_⟩
      · intro j hj1 hjq
        exact (hcPrevMem j (by omega) hjq).const_mul _
      · intro L ℓ₀ hL hℓ₀
        let R1 : Ω → ℝ := fun ω ↦
          ∑ i : Fin (L - (ℓ₀ + 1)), reVector L γ k q ⟨i.val, by omega⟩ *
            ZSeq (i.val + 1 + (ℓ₀ + 1)) ω - Z ω -
          ∑ j ∈ Finset.Ico (k + 1) q,
            cPrev j ω * (2 : ℝ) ^ (-((k + (ℓ₀ + 1) : ℕ) : ℝ) * γ j)
        let R0 : Ω → ℝ := fun ω ↦
          ∑ i : Fin (L - ℓ₀), reVector L γ k q ⟨i.val, by omega⟩ *
            ZSeq (i.val + 1 + ℓ₀) ω - Z ω -
          ∑ j ∈ Finset.Ico (k + 1) q,
            cPrev j ω * (2 : ℝ) ^ (-((k + ℓ₀ : ℕ) : ℝ) * γ j)
        have hR1_mem : MemLp R1 2 μ := by
          refine ((memLp_finset_sum fun i _ ↦ ?_).sub hexp.memLp_Z).sub
            (memLp_finset_sum fun j hj ↦ ?_)
          · exact (hexp.memLp_ZSeq _ (by omega)).const_mul _
          · rw [Finset.mem_Ico] at hj
            exact (hcPrevMem j hj.1 hj.2).mul_const _
        have hR0_mem : MemLp R0 2 μ := by
          refine ((memLp_finset_sum fun i _ ↦ ?_).sub hexp.memLp_Z).sub
            (memLp_finset_sum fun j hj ↦ ?_)
          · exact (hexp.memLp_ZSeq _ (by omega)).const_mul _
          · rw [Finset.mem_Ico] at hj
            exact (hcPrevMem j hj.1 hj.2).mul_const _
        have hpoint : ∀ ω,
            ∑ i : Fin (L - ℓ₀), reVector L γ (k + 1) q ⟨i.val, by omega⟩ *
              ZSeq (i.val + 1 + ℓ₀) ω - Z ω -
            ∑ j ∈ Finset.Ico (k + 1 + 1) q,
              cNew j ω * (2 : ℝ) ^ (-((k + 1 + ℓ₀ : ℕ) : ℝ) * γ j) =
            (a / (a - 1)) * R1 ω - (a - 1)⁻¹ * R0 ω := by
          intro ω
          have hvec :
              ∑ i : Fin (L - ℓ₀), reVector L γ (k + 1) q ⟨i.val, by omega⟩ *
                ZSeq (i.val + 1 + ℓ₀) ω =
              (a / (a - 1)) *
                (∑ i : Fin (L - (ℓ₀ + 1)), reVector L γ k q ⟨i.val, by omega⟩ *
                  ZSeq (i.val + 1 + (ℓ₀ + 1)) ω) -
              (a - 1)⁻¹ *
                (∑ i : Fin (L - ℓ₀), reVector L γ k q ⟨i.val, by omega⟩ *
                  ZSeq (i.val + 1 + ℓ₀) ω) := by
            simp only [reVector_succ_of_lt hk1' hkq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            have hlin :
                ∑ i : Fin (L - ℓ₀),
                  ((2 : ℝ) ^ γ (k + 1) - 1)⁻¹ *
                    ((2 : ℝ) ^ γ (k + 1) *
                      (downShiftMatrix L *ᵥ reVector L γ k q) ⟨i.val, by omega⟩ -
                      reVector L γ k q ⟨i.val, by omega⟩) * ZSeq (i.val + 1 + ℓ₀) ω =
                (a / (a - 1)) *
                  (∑ i : Fin (L - ℓ₀),
                    (downShiftMatrix L *ᵥ reVector L γ k q) ⟨i.val, by omega⟩ *
                      ZSeq (i.val + 1 + ℓ₀) ω) -
                (a - 1)⁻¹ *
                  (∑ i : Fin (L - ℓ₀), reVector L γ k q ⟨i.val, by omega⟩ *
                    ZSeq (i.val + 1 + ℓ₀) ω) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [a]
              ring
            rw [hlin, shifted_reVector_sum_step (ZSeq := fun n ↦ ZSeq n ω) hL]
          have hsum_c :
              (a / (a - 1)) *
                (∑ j ∈ Finset.Ico (k + 1) q,
                  cPrev j ω * (2 : ℝ) ^ (-((k + (ℓ₀ + 1) : ℕ) : ℝ) * γ j)) -
              (a - 1)⁻¹ *
                (∑ j ∈ Finset.Ico (k + 1) q,
                  cPrev j ω * (2 : ℝ) ^ (-((k + ℓ₀ : ℕ) : ℝ) * γ j)) =
              ∑ j ∈ Finset.Ico (k + 1 + 1) q,
                cNew j ω * (2 : ℝ) ^ (-((k + 1 + ℓ₀ : ℕ) : ℝ) * γ j) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_sum_Ico_succ_bot hkq]
            have hcancel :
                a / (a - 1) * (cPrev (k + 1) ω *
                    (2 : ℝ) ^ (-((k + (ℓ₀ + 1) : ℕ) : ℝ) * γ (k + 1))) -
                  (a - 1)⁻¹ * (cPrev (k + 1) ω *
                    (2 : ℝ) ^ (-((k + ℓ₀ : ℕ) : ℝ) * γ (k + 1))) = 0 := by
              have hpow := two_rpow_neg_shift (k + ℓ₀) (γ (k + 1))
              have hidx : k + (ℓ₀ + 1) = k + ℓ₀ + 1 := by omega
              rw [hidx, hpow]
              dsimp only [a]
              ring
            rw [hcancel, zero_add]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hpow := two_rpow_neg_shift (k + ℓ₀) (γ j)
            have hidx1 : k + (ℓ₀ + 1) = k + ℓ₀ + 1 := by omega
            have hidx2 : k + 1 + ℓ₀ = k + ℓ₀ + 1 := by omega
            rw [hidx1, hidx2, hpow]
            dsimp only [cNew]
            ring
          have hZ : a / (a - 1) * Z ω - (a - 1)⁻¹ * Z ω = Z ω := by
            have : a / (a - 1) - (a - 1)⁻¹ = 1 := by
              field_simp [hden_ne]
            calc a / (a - 1) * Z ω - (a - 1)⁻¹ * Z ω
                = (a / (a - 1) - (a - 1)⁻¹) * Z ω := by ring
              _ = 1 * Z ω := by rw [this]
              _ = Z ω := one_mul _
          dsimp only [R1, R0]
          rw [hvec]
          linarith [hsum_c, hZ]
        simp_rw [hpoint]
        have hI1 :
            ∫ ω, R1 ω ^ 2 ∂μ ≤ Cprev * (2 : ℝ) ^ (-2 * ((k + 1 + ℓ₀ : ℕ) : ℝ) * γ q) := by
          have hidx : k + (ℓ₀ + 1) = k + 1 + ℓ₀ := by omega
          have h := hPrevBound L (ℓ₀ + 1) (by omega) (by omega)
          simpa only [R1, hidx] using h
        have hI0 : ∫ ω, R0 ω ^ 2 ∂μ ≤
            Cprev * (2 : ℝ) ^ (2 * γ q) * (2 : ℝ) ^ (-2 * ((k + 1 + ℓ₀ : ℕ) : ℝ) * γ q) := by
          have h := hPrevBound L ℓ₀ (by omega) hℓ₀
          have hpow :
              (2 : ℝ) ^ (-2 * ((k + ℓ₀ : ℕ) : ℝ) * γ q) =
                (2 : ℝ) ^ (2 * γ q) * (2 : ℝ) ^ (-2 * ((k + 1 + ℓ₀ : ℕ) : ℝ) * γ q) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1
            push_cast
            ring
          rw [hpow] at h
          linarith
        calc ∫ ω, ((a / (a - 1)) * R1 ω - (a - 1)⁻¹ * R0 ω) ^ 2 ∂μ
            ≤ 2 * ∫ ω, ((a / (a - 1)) * R1 ω) ^ 2 ∂μ +
                2 * ∫ ω, ((a - 1)⁻¹ * R0 ω) ^ 2 ∂μ :=
              integral_sq_sub_le (hR1_mem.const_mul _) (hR0_mem.const_mul _)
          _ = 2 * ((a / (a - 1)) ^ 2 * ∫ ω, R1 ω ^ 2 ∂μ) +
                2 * (((a - 1)⁻¹) ^ 2 * ∫ ω, R0 ω ^ 2 ∂μ) := by
              rw [integral_sq_const_mul, integral_sq_const_mul]
          _ ≤ 2 * ((a / (a - 1)) ^ 2 *
                  (Cprev * (2 : ℝ) ^ (-2 * ((k + 1 + ℓ₀ : ℕ) : ℝ) * γ q))) +
                2 * (((a - 1)⁻¹) ^ 2 *
                  (Cprev * (2 : ℝ) ^ (2 * γ q) *
                    (2 : ℝ) ^ (-2 * ((k + 1 + ℓ₀ : ℕ) : ℝ) * γ q))) := by
              gcongr
          _ = Cnew * (2 : ℝ) ^ (-2 * ((k + 1 + ℓ₀ : ℕ) : ℝ) * γ q) := by
              dsimp only [Cnew]
              ring

/-- Inductive error expansion: for every $1 \le k < q$,
combining $Z_{\ell + \ell_0}$ with $v^{k, q}$ eliminates all expansion terms of order
$j \le k$ and leaves a square-integrable remainder of order $2^{-(k + \ell_0)\gamma(q)}$. -/
theorem reVector_shifted_expansion {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω}
    {q : ℕ} {γ : ℕ → ℝ} {γCost : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ q γ γCost)
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k < q) :
    ∃ (cCoeff : ℕ → Ω → ℝ) (Ck : ℝ) (ℓMin : ℕ),
      0 < Ck ∧
      (∀ j, k + 1 ≤ j → j < q → MemLp (cCoeff j) 2 μ) ∧
      ∀ (L ℓ₀ : ℕ), k ≤ L - ℓ₀ → ℓMin ≤ ℓ₀ + 1 →
        ∫ ω, (∑ i : Fin (L - ℓ₀), reVector L γ k q ⟨i.val, by omega⟩ *
          ZSeq (i.val + 1 + ℓ₀) ω - Z ω -
          ∑ j ∈ Finset.Ico (k + 1) q,
            cCoeff j ω * (2 : ℝ) ^ (-((k + ℓ₀ : ℕ) : ℝ) * γ j)) ^ 2 ∂μ ≤
          Ck * (2 : ℝ) ^ (-2 * ((k + ℓ₀ : ℕ) : ℝ) * γ q) :=
  reVector_shifted_expansion_aux hexp k hk1 hkq

private lemma reVector_sum_shift_reduce {L q : ℕ} {γ : ℕ → ℝ} {ZSeq : ℕ → ℝ}
    (hq : 2 ≤ q) :
    ∀ d ℓ₀, q - 1 + d ≤ L - ℓ₀ →
      ∑ i : Fin (L - ℓ₀), reVector L γ (q - 1 + d) q ⟨i.val, by omega⟩ *
        ZSeq (i.val + 1 + ℓ₀) =
      ∑ i : Fin (L - (ℓ₀ + d)), reVector L γ (q - 1) q ⟨i.val, by omega⟩ *
        ZSeq (i.val + 1 + (ℓ₀ + d)) := by
  intro d
  induction d with
  | zero =>
    intro ℓ₀ _
    simp
  | succ d ih =>
    intro ℓ₀ hL
    have hge : q ≤ q - 1 + d + 1 := by omega
    have hk1 : 1 ≤ q - 1 + d := by omega
    have hstep :
        ∑ i : Fin (L - ℓ₀), reVector L γ (q - 1 + (d + 1)) q ⟨i.val, by omega⟩ *
          ZSeq (i.val + 1 + ℓ₀) =
        ∑ i : Fin (L - (ℓ₀ + 1)), reVector L γ (q - 1 + d) q ⟨i.val, by omega⟩ *
          ZSeq (i.val + 1 + (ℓ₀ + 1)) := by
      have hidx : q - 1 + (d + 1) = (q - 1 + d) + 1 := by omega
      rw [hidx]
      simp_rw [reVector_succ_of_ge hk1 hge]
      exact shifted_reVector_sum_step (by omega)
    rw [hstep, ih (ℓ₀ + 1) (by omega)]
    refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ ?_)
    congr 2
    dsimp only
    omega

private lemma reVector_one_eq_two (L k : ℕ) (γ : ℕ → ℝ) :
    reVector L γ k 1 = reVector L γ k 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [reVector_succ_of_ge (by omega) (by omega),
        reVector_succ_of_ge (by omega) (by omega), ih]

/-- Global $L^2$ error bound for the Richardson extrapolation linear combination $v^{k, q}$ across
all levels $1 \le k \le L$. -/
theorem reVector_l2_error_bound {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω}
    {q : ℕ} {γ : ℕ → ℝ} {γCost : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ q γ γCost) :
    ∃ C > 0, ∀ (L k : ℕ), 1 ≤ k → k ≤ L →
      ∫ ω, (∑ i : Fin L, reVector L γ k q i * ZSeq (i.val + 1) ω - Z ω) ^ 2 ∂μ ≤
        C * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) := by
  have htail :
      ∃ (Ctail : ℝ) (kMin : ℕ), 0 < Ctail ∧
        ∀ (L k : ℕ), max 1 kMin ≤ k → k ≤ L →
          ∫ ω, (∑ i : Fin L, reVector L γ k q i * ZSeq (i.val + 1) ω - Z ω) ^ 2 ∂μ ≤
            Ctail * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) := by
    by_cases hq1 : q = 1
    · subst hq1
      rcases hexp.exists_expansion with ⟨_, Crem, ℓMin, hCrem, _, hbound⟩
      refine ⟨Crem, ℓMin, hCrem, ?_⟩
      intro L k hk hkL
      have hsingle : reVector L γ k 1 = Pi.single ⟨k - 1, by omega⟩ (1 : ℝ) := by
        rw [reVector_one_eq_two]
        exact reVector_two_eq_single (by omega) hkL
      have hsum : ∀ ω,
          ∑ i : Fin L, reVector L γ k 1 i * ZSeq (i.val + 1) ω = ZSeq k ω := by
        intro ω
        rw [hsingle, Finset.sum_eq_single ⟨k - 1, by omega⟩]
        · simp [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        · intro i _ hi
          simp [Pi.single_eq_of_ne hi]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      simp_rw [hsum]
      simpa using hbound k hk
    · have hq2 : 2 ≤ q := by
        have := hexp.one_le_q
        omega
      rcases reVector_shifted_expansion hexp (k := q - 1) (by omega) (by omega) with
        ⟨_, Cq, ℓMin, hCq, _, hqBound⟩
      refine ⟨Cq, q - 1 + ℓMin, hCq, ?_⟩
      intro L k hk hkL
      let d : ℕ := k - (q - 1)
      have hkd : q - 1 + d = k := by omega
      have hsum : ∀ ω,
          ∑ i : Fin L, reVector L γ k q i * ZSeq (i.val + 1) ω =
            ∑ i : Fin (L - d), reVector L γ (q - 1) q ⟨i.val, by omega⟩ *
              ZSeq (i.val + 1 + d) ω := by
        intro ω
        have h := reVector_sum_shift_reduce (L := L) (q := q) (γ := γ)
          (ZSeq := fun n ↦ ZSeq n ω) hq2 d 0 (by omega)
        have h1 :
            ∑ i : Fin L, reVector L γ k q i * ZSeq (i.val + 1) ω =
              ∑ i : Fin (L - 0), reVector L γ (q - 1 + d) q ⟨i.val, by omega⟩ *
                ZSeq (i.val + 1 + 0) ω := by
          refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun i _ ↦ ?_)
          dsimp only
          rw [hkd]
        have h2 :
            ∑ i : Fin (L - (0 + d)), reVector L γ (q - 1) q ⟨i.val, by omega⟩ *
              ZSeq (i.val + 1 + (0 + d)) ω =
            ∑ i : Fin (L - d), reVector L γ (q - 1) q ⟨i.val, by omega⟩ *
              ZSeq (i.val + 1 + d) ω := by
          refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun i _ ↦ ?_)
          congr 2
          dsimp only
          omega
        exact h1.trans (h.trans h2)
      simp_rw [hsum]
      have hb := hqBound L d (by omega) (by omega)
      have hIco : Finset.Ico (q - 1 + 1) q = ∅ := by
        rw [Finset.Ico_eq_empty_iff]
        omega
      rw [hIco, hkd] at hb
      simpa using hb
  rcases htail with ⟨Ctail, kMin, hCtail, htail_bound⟩
  let errVal : ℕ → ℝ := fun k ↦
    (∫ ω, (∑ i : Fin k, reVector k γ k q i * ZSeq (i.val + 1) ω - Z ω) ^ 2 ∂μ) *
      (2 : ℝ) ^ (2 * (k : ℝ) * γ q)
  let C : ℝ := Ctail + ∑ k ∈ Finset.Ico 1 (max 1 kMin), max (errVal k) 0
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ k ∈ Finset.Ico 1 (max 1 kMin), max (errVal k) 0 :=
      Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith
  refine ⟨C, hC_pos, ?_⟩
  intro L k hk1 hkL
  by_cases hbig : max 1 kMin ≤ k
  · have h1 := htail_bound L k hbig hkL
    have hnn : 0 ≤ (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) := by positivity
    have hC_ge : Ctail ≤ C := by
      have : 0 ≤ ∑ j ∈ Finset.Ico 1 (max 1 kMin), max (errVal j) 0 :=
        Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right hC_ge hnn)
  · have hmem : k ∈ Finset.Ico 1 (max 1 kMin) := by
      rw [Finset.mem_Ico]
      omega
    have hsame : ∀ ω,
        ∑ i : Fin L, reVector L γ k q i * ZSeq (i.val + 1) ω =
          ∑ i : Fin k, reVector k γ k q i * ZSeq (i.val + 1) ω := by
      intro ω
      rw [sum_fin_eq_sum_range, sum_fin_eq_sum_range]
      rw [← Finset.sum_subset (Finset.range_mono hkL)]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnk : n < k := Finset.mem_range.mp hn
        rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        rw [reVector_level_consistent (γ := γ) (k := k) (q := q) hkL ⟨n, hnk⟩]
      · intro n hnL hnk
        rw [Finset.mem_range] at hnL hnk
        rw [dite_eq_left (by omega), reVector_eq_zero_of_ge ⟨n, hnL⟩ (by dsimp; omega),
          zero_mul]
    simp_rw [hsame]
    have herr_le : errVal k ≤ C := by
      have h1 : errVal k ≤ max (errVal k) 0 := le_max_left _ _
      have h2 : max (errVal k) 0 ≤ ∑ j ∈ Finset.Ico 1 (max 1 kMin), max (errVal j) 0 :=
        Finset.single_le_sum (f := fun j ↦ max (errVal j) 0)
          (fun _ _ ↦ le_max_right _ _) hmem
      linarith
    have hpow_pos : 0 < (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hpow_mul :
        (2 : ℝ) ^ (2 * (k : ℝ) * γ q) * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp
    calc ∫ ω, (∑ i : Fin k, reVector k γ k q i * ZSeq (i.val + 1) ω - Z ω) ^ 2 ∂μ
        = errVal k * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) := by
            dsimp only [errVal]
            rw [mul_assoc, hpow_mul, mul_one]
      _ ≤ C * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) :=
            mul_le_mul_of_nonneg_right herr_le (le_of_lt hpow_pos)

/-- Geometric cost estimate `(RE, M3)`: the total cost of evaluating all models in the RE group
$S^k$ is bounded by $C_3 2^{k \gamma_{\mathrm{cost}}}$. -/
lemma reModelGroup_cost_bound {cost : ℕ → ℝ} {γCost : ℝ}
    (hγCost : 0 < γCost)
    (hcost : ∃ Ccost > 0, ∀ ℓ ≥ 1, 0 < cost ℓ ∧ cost ℓ ≤ Ccost * (2 : ℝ) ^ ((ℓ : ℝ) * γCost)) :
    ∃ C₃ > 0, ∀ (L q k : ℕ), 1 ≤ k →
      ∑ i ∈ reModelGroup L q k, cost (i.val + 1) ≤ C₃ * (2 : ℝ) ^ ((k : ℝ) * γCost) := by
  rcases hcost with ⟨Ccost, hCcost, hbound⟩
  set r : ℝ := (2 : ℝ) ^ γCost
  have hr_gt : 1 < r := Real.one_lt_rpow (by norm_num) hγCost
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr_gt
  have hr_ne : r ≠ 1 := ne_of_gt hr_gt
  refine ⟨Ccost * (r / (r - 1)), by positivity, ?_⟩
  intro L q k hk1
  have h1 :
      ∑ i ∈ reModelGroup L q k, cost (i.val + 1) ≤
        ∑ i ∈ reModelGroup L q k, Ccost * (2 : ℝ) ^ (((i.val + 1 : ℕ) : ℝ) * γCost) :=
    Finset.sum_le_sum fun i _ ↦ (hbound (i.val + 1) (by omega)).2
  have hsub : (reModelGroup L q k).image (fun i : Fin L ↦ i.val + 1) ⊆ Finset.Icc 1 k := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
    rw [mem_reModelGroup_iff] at hi
    rw [Finset.mem_Icc]
    omega
  have h2 :
      ∑ i ∈ reModelGroup L q k, Ccost * (2 : ℝ) ^ (((i.val + 1 : ℕ) : ℝ) * γCost) =
        ∑ n ∈ (reModelGroup L q k).image (fun i : Fin L ↦ i.val + 1),
          Ccost * (2 : ℝ) ^ ((n : ℝ) * γCost) := by
    symm
    refine Finset.sum_image ?_
    intro a _ b _ hab
    dsimp only at hab
    exact Fin.ext (by omega)
  have h3 :
      ∑ n ∈ (reModelGroup L q k).image (fun i : Fin L ↦ i.val + 1),
        Ccost * (2 : ℝ) ^ ((n : ℝ) * γCost) ≤
      ∑ n ∈ Finset.Icc 1 k, Ccost * (2 : ℝ) ^ ((n : ℝ) * γCost) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ ((n : ℝ) * γCost) = r ^ n := fun n ↦ by
    dsimp only [r]
    rw [mul_comm, Real.rpow_mul_natCast (by norm_num)]
  have hgeom :
      ∑ n ∈ Finset.Icc 1 k, (2 : ℝ) ^ ((n : ℝ) * γCost) ≤ (r / (r - 1)) * r ^ k := by
    simp_rw [hpow]
    have hIcc : ∑ n ∈ Finset.Icc 1 k, r ^ n = r * ∑ m ∈ Finset.range k, r ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_Icc] at hn
        rw [Finset.mem_range]
        omega
      · intro a ha b hb hab
        rw [Finset.mem_Icc] at ha hb
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨m + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
      · intro n hn
        rw [Finset.mem_Icc] at hn
        rw [← pow_succ', Nat.sub_add_cancel hn.1]
    rw [hIcc, geom_sum_eq hr_ne]
    have hle : r ^ k - 1 ≤ r ^ k := by linarith
    calc r * ((r ^ k - 1) / (r - 1))
        = (r / (r - 1)) * (r ^ k - 1) := by ring
      _ ≤ (r / (r - 1)) * r ^ k :=
          mul_le_mul_of_nonneg_left hle (div_nonneg (by linarith) (le_of_lt hr_sub_pos))
  calc ∑ i ∈ reModelGroup L q k, cost (i.val + 1)
      ≤ ∑ n ∈ Finset.Icc 1 k, Ccost * (2 : ℝ) ^ ((n : ℝ) * γCost) := le_trans h1 (h2 ▸ h3)
    _ = Ccost * ∑ n ∈ Finset.Icc 1 k, (2 : ℝ) ^ ((n : ℝ) * γCost) := (Finset.mul_sum ..).symm
    _ ≤ Ccost * ((r / (r - 1)) * r ^ k) := mul_le_mul_of_nonneg_left hgeom (le_of_lt hCcost)
    _ = Ccost * (r / (r - 1)) * (2 : ℝ) ^ ((k : ℝ) * γCost) := by
        rw [hpow k, mul_assoc]

/-- Bias, variance, and cost estimates for Richardson extrapolation: under
`HasPathwiseExpansion`, there exists a constant $C > 0$
independent of $k$ and $L$ such that `(RE, M1)`, `(RE, M2)`, and `(RE, M3)` hold for all
$1 \le k \le L$. -/
theorem reVector_bias_variance_cost {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℕ} {γ : ℕ → ℝ} {γCost : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ q γ γCost) :
    ∃ C > 0, ∀ (L k : ℕ), 1 ≤ k → k ≤ L →
      |∑ i : Fin L, reVector L γ k q i * (∫ ω, ZSeq (i.val + 1) ω ∂μ) - ∫ ω, Z ω ∂μ| ≤
        C * (2 : ℝ) ^ (-(k : ℝ) * γ q) ∧
      variance (fun ω ↦ ∑ i : Fin L,
        (reVector L γ k q i - reVector L γ (k - 1) q i) * ZSeq (i.val + 1) ω) μ ≤
        C * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) ∧
      ∑ i ∈ reModelGroup L q k, cost (i.val + 1) ≤ C * (2 : ℝ) ^ ((k : ℝ) * γCost) := by
  rcases reVector_l2_error_bound hexp with ⟨Cl2, hCl2, hl2⟩
  rcases reModelGroup_cost_bound hexp.gammaCost_pos hexp.exists_cost_bound with ⟨C3, hC3, hcost⟩
  let C1 : ℝ := Real.sqrt Cl2
  let C2base : ℝ := 2 * Cl2 * (1 + (2 : ℝ) ^ (2 * γ q))
  let C2first : ℝ := variance (ZSeq 1) μ * (2 : ℝ) ^ (2 * γ q)
  let C2 : ℝ := max C2base C2first
  let C : ℝ := max (max C1 C2) C3
  have hC_pos : 0 < C := lt_of_lt_of_le hC3 (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro L k hk1 hkL
  have hC1_le : C1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2_le : C2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3_le : C3 ≤ C := le_max_right _ _
  refine ⟨?_, ?_, ?_⟩
  · -- (RE, M1): bias bound via Cauchy-Schwarz / Jensen on the L^2 error
    let E : Ω → ℝ := fun ω ↦ ∑ i : Fin L, reVector L γ k q i * ZSeq (i.val + 1) ω - Z ω
    have hE_mem : MemLp E 2 μ :=
      (memLp_finset_sum fun i _ ↦ (hexp.memLp_ZSeq _ (by omega)).const_mul _).sub hexp.memLp_Z
    have hIntTerms :
        ∀ i ∈ (Finset.univ : Finset (Fin L)),
          Integrable (fun ω ↦ reVector L γ k q i * ZSeq (i.val + 1) ω) μ := fun i _ ↦
      ((hexp.memLp_ZSeq _ (by omega)).integrable one_le_two).const_mul _
    have hE_int :
        ∫ ω, E ω ∂μ =
          ∑ i : Fin L, reVector L γ k q i * (∫ ω, ZSeq (i.val + 1) ω ∂μ) - ∫ ω, Z ω ∂μ := by
      dsimp only [E]
      rw [integral_sub (integrable_finsetSum _ hIntTerms) (hexp.memLp_Z.integrable one_le_two)]
      congr 1
      rw [integral_finsetSum _ hIntTerms]
      refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    rw [← hE_int]
    have hsqrt :
        Real.sqrt (Cl2 * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q)) =
          C1 * (2 : ℝ) ^ (-(k : ℝ) * γ q) := by
      have hsq :
          (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) = ((2 : ℝ) ^ (-(k : ℝ) * γ q)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        push_cast
        ring
      rw [Real.sqrt_mul (le_of_lt hCl2), hsq, Real.sqrt_sq (by positivity)]
    calc |∫ ω, E ω ∂μ|
        ≤ Real.sqrt (Cl2 * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q)) :=
          abs_integral_le_sqrt_integral_sq hE_mem (hl2 L k hk1 hkL)
      _ = C1 * (2 : ℝ) ^ (-(k : ℝ) * γ q) := hsqrt
      _ ≤ C * (2 : ℝ) ^ (-(k : ℝ) * γ q) :=
          mul_le_mul_of_nonneg_right hC1_le (by positivity)
  · -- (RE, M2): variance bound for level difference
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have hfun :
          (fun ω ↦ ∑ i : Fin L,
            (reVector L γ 1 q i - reVector L γ 0 q i) * ZSeq (i.val + 1) ω) =
            ZSeq 1 := by
        ext ω
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro i _ hi
          have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hfun]
      have hpow_mul :
          (2 : ℝ) ^ (2 * γ q) * (2 : ℝ) ^ (-2 * ((1 : ℕ) : ℝ) * γ q) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        simp
      have hle : C2first ≤ C := le_trans (le_max_right _ _) hC2_le
      calc variance (ZSeq 1) μ
          = C2first * (2 : ℝ) ^ (-2 * ((1 : ℕ) : ℝ) * γ q) := by
              dsimp only [C2first]
              rw [mul_assoc, hpow_mul, mul_one]
        _ ≤ C * (2 : ℝ) ^ (-2 * ((1 : ℕ) : ℝ) * γ q) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
    · have hk2 : 2 ≤ k := by omega
      let Ek : Ω → ℝ := fun ω ↦ ∑ i : Fin L, reVector L γ k q i * ZSeq (i.val + 1) ω - Z ω
      let Ep : Ω → ℝ := fun ω ↦ ∑ i : Fin L, reVector L γ (k - 1) q i * ZSeq (i.val + 1) ω - Z ω
      have hEk_mem : MemLp Ek 2 μ :=
        (memLp_finset_sum fun i _ ↦ (hexp.memLp_ZSeq _ (by omega)).const_mul _).sub hexp.memLp_Z
      have hEp_mem : MemLp Ep 2 μ :=
        (memLp_finset_sum fun i _ ↦ (hexp.memLp_ZSeq _ (by omega)).const_mul _).sub hexp.memLp_Z
      have hdiff :
          (fun ω ↦ ∑ i : Fin L,
            (reVector L γ k q i - reVector L γ (k - 1) q i) * ZSeq (i.val + 1) ω) =
          fun ω ↦ Ek ω - Ep ω := by
        ext ω
        dsimp only [Ek, Ep]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hdiff]
      have hvar_le : variance (fun ω ↦ Ek ω - Ep ω) μ ≤ ∫ ω, (Ek ω - Ep ω) ^ 2 ∂μ :=
        variance_le_expectation_sq (hEk_mem.sub hEp_mem).aestronglyMeasurable
      have hpow_prev :
          (2 : ℝ) ^ (-2 * ((k - 1 : ℕ) : ℝ) * γ q) =
            (2 : ℝ) ^ (2 * γ q) * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1]
          simp
        rw [hcast]
        ring
      have h1 := hl2 L k hk1 hkL
      have h2 := hl2 L (k - 1) (by omega) (by omega)
      rw [hpow_prev] at h2
      have hle : C2base ≤ C := le_trans (le_max_left _ _) hC2_le
      calc variance (fun ω ↦ Ek ω - Ep ω) μ
          ≤ ∫ ω, (Ek ω - Ep ω) ^ 2 ∂μ := hvar_le
        _ ≤ 2 * ∫ ω, Ek ω ^ 2 ∂μ + 2 * ∫ ω, Ep ω ^ 2 ∂μ :=
            integral_sq_sub_le hEk_mem hEp_mem
        _ ≤ 2 * (Cl2 * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q)) +
              2 * (Cl2 * ((2 : ℝ) ^ (2 * γ q) * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q))) := by
            gcongr
        _ = C2base * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) := by
            dsimp only [C2base]
            ring
        _ ≤ C * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
  · -- (RE, M3): group cost bound
    exact le_trans (hcost L q k hk1) (mul_le_mul_of_nonneg_right hC3_le (by positivity))

/-- Exact equality between the model covariance quadratic form on $v^{k, q} - v^{k - 1, q}$ and
the variance of the corresponding linear combination of $Z_1, \dots, Z_L$. -/
lemma reVector_sub_dotProduct_mulVec_eq {Ω : Type*} [MeasurableSpace Ω]
    {ZSeq : ℕ → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hZ : ∀ ℓ ≥ 1, MemLp (ZSeq ℓ) 2 μ) (L : ℕ) (γ : ℕ → ℝ) (k q : ℕ) :
    (reVector L γ k q - reVector L γ (k - 1) q) ⬝ᵥ
        (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ *ᵥ
          (reVector L γ k q - reVector L γ (k - 1) q)) =
      variance (fun ω ↦ ∑ i : Fin L,
        (reVector L γ k q i - reVector L γ (k - 1) q i) * ZSeq (i.val + 1) ω) μ := by
  have hmem : ∀ i : Fin L, MemLp (ZSeq (i.val + 1)) 2 μ := fun i ↦ hZ (i.val + 1) (by omega)
  simpa [Pi.sub_apply] using
    (variance_linearComb_eq_dotProduct_mulVec hmem
      (reVector L γ k q - reVector L γ (k - 1) q)).symm

/-- Quadratic-form variance estimate `(RE, M2)`: under
`HasPathwiseExpansion`, there exists a constant $C > 0$ independent of $k$ and $L$ such that
$(v^{k, q} - v^{k - 1, q})^\top C_L (v^{k, q} - v^{k - 1, q}) \le C 2^{-2 k \gamma(q)}$ for all
$1 \le k \le L$. -/
theorem reVector_sub_dotProduct_mulVec_le {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℕ} {γ : ℕ → ℝ} {γCost : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ q γ γCost) :
    ∃ C > 0, ∀ (L k : ℕ), 1 ≤ k → k ≤ L →
      (reVector L γ k q - reVector L γ (k - 1) q) ⬝ᵥ
        (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ *ᵥ
          (reVector L γ k q - reVector L γ (k - 1) q)) ≤
        C * (2 : ℝ) ^ (-2 * (k : ℝ) * γ q) := by
  rcases reVector_bias_variance_cost hexp with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun L k hk1 hkL ↦ ?_⟩
  rw [reVector_sub_dotProduct_mulVec_eq hexp.memLp_ZSeq L γ k q]
  exact (hbound L k hk1 hkL).2.1

/-! ### Basis property and weighted Richardson extrapolation -/

/-- The RE vectors $\{v^{1, s}, \dots, v^{L, s}\}$ are linearly independent in $\mathbb{R}^L$. -/
theorem linearIndependent_reVector {L s : ℕ} {γ : ℕ → ℝ}
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) :
    LinearIndependent ℝ (fun k : Fin L ↦ reVector L γ (k.val + 1) s) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hzero : ∀ d, ∀ m (hm : m < L), L - 1 - m = d → g ⟨m, hm⟩ = 0 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro m hm hd
      have hcoord :
          (∑ k : Fin L, g k • reVector L γ (k.val + 1) s) ⟨m, hm⟩ = 0 := by
        rw [hg]
        rfl
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
      have hsingle :
          ∑ k : Fin L, g k * reVector L γ (k.val + 1) s ⟨m, hm⟩ =
            g ⟨m, hm⟩ * reVector L γ (m + 1) s ⟨m, hm⟩ := by
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · intro k _ hk
          by_cases hlt : k.val < m
          · have hv : reVector L γ (k.val + 1) s ⟨m, hm⟩ = 0 :=
              reVector_eq_zero_of_ge ⟨m, hm⟩ (by dsimp; omega)
            rw [hv, mul_zero]
          · have hgt : m < k.val := by
              have hne : k.val ≠ m := fun h ↦ hk (Fin.ext h)
              omega
            have hgk : g k = 0 := by
              have h := ih (L - 1 - k.val) (by omega) k.val k.isLt rfl
              simpa using h
            rw [hgk, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsingle] at hcoord
      have hdiag : 0 < reVector L γ (m + 1) s ⟨m, hm⟩ := by
        have h :=
          reVector_diag_pos (L := L) (k := m + 1) (q := s) hγ1 hγ (by omega) (by omega)
        simpa using h
      exact (mul_eq_zero.mp hcoord).resolve_right (ne_of_gt hdiag)
  intro i
  exact hzero (L - 1 - i.val) i.val i.isLt rfl

private lemma sum_smul_reDiff_eq_sum_sub_smul {L s : ℕ} {γ : ℕ → ℝ} (a : Fin L → ℝ) :
    ∑ k : Fin L, a k • (reVector L γ (k.val + 1) s - reVector L γ k.val s) =
      ∑ k : Fin L,
        (a k - (if h : k.val + 1 < L then a ⟨k.val + 1, h⟩ else 0)) •
          reVector L γ (k.val + 1) s := by
  have h1 :
      ∑ k : Fin L, a k • (reVector L γ (k.val + 1) s - reVector L γ k.val s) =
        ∑ k : Fin L, a k • reVector L γ (k.val + 1) s -
          ∑ k : Fin L, a k • reVector L γ k.val s := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
  have h2 :
      ∑ k : Fin L,
        (a k - (if h : k.val + 1 < L then a ⟨k.val + 1, h⟩ else 0)) •
          reVector L γ (k.val + 1) s =
        ∑ k : Fin L, a k • reVector L γ (k.val + 1) s -
          ∑ k : Fin L, (if h : k.val + 1 < L then a ⟨k.val + 1, h⟩ else 0) •
            reVector L γ (k.val + 1) s := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
  rw [h1, h2]
  congr 1
  rw [sum_fin_eq_sum_range, sum_fin_eq_sum_range]
  cases L with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, reVector_zero, smul_zero, add_zero,
      Nat.lt_add_one, lt_self_iff_false, zero_smul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnm : n < m := Finset.mem_range.mp hn
    rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]

/-- The RE difference vectors $\{v^{1, s} - v^{0, s}, \dots, v^{L, s} - v^{L - 1, s}\}$ are
linearly independent in $\mathbb{R}^L$. -/
theorem linearIndependent_reDiffVector {L s : ℕ} {γ : ℕ → ℝ}
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) :
    LinearIndependent ℝ
      (fun k : Fin L ↦ reVector L γ (k.val + 1) s - reVector L γ k.val s) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [sum_smul_reDiff_eq_sum_sub_smul] at ha
  have hdiff_zero :
      ∀ k : Fin L, a k - (if h : k.val + 1 < L then a ⟨k.val + 1, h⟩ else 0) = 0 :=
    (Fintype.linearIndependent_iff.mp (linearIndependent_reVector (L := L) hγ1 hγ)) _ ha
  have hzero : ∀ d, ∀ m (hm : m < L), L - 1 - m = d → a ⟨m, hm⟩ = 0 := by
    intro d
    induction d with
    | zero =>
      intro m hm hd
      have hnot : ¬ (m + 1 < L) := by omega
      have h := hdiff_zero ⟨m, hm⟩
      simp only [hnot, ↓reduceDIte, sub_zero] at h
      exact h
    | succ d ih =>
      intro m hm hd
      have hlt : m + 1 < L := by omega
      have h := hdiff_zero ⟨m, hm⟩
      simp only [hlt, ↓reduceDIte] at h
      have hnext : a ⟨m + 1, hlt⟩ = 0 := ih (m + 1) hlt (by omega)
      linarith
  intro k
  exact hzero (L - 1 - k.val) k.val k.isLt rfl

/-- The basis of $\mathbb{R}^L$ formed by the RE difference vectors
$\{v^{1, s} - v^{0, s}, \dots, v^{L, s} - v^{L - 1, s}\}$. -/
noncomputable def reDiffBasis (L : ℕ) (γ : ℕ → ℝ) (s : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) :
    Module.Basis (Fin L) ℝ (Fin L → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun k : Fin L ↦ reVector L γ (k.val + 1) s - reVector L γ k.val s)
    (linearIndependent_reDiffVector (L := L) hγ1 hγ)
    (Module.finrank_fintype_fun_eq_card ℝ).symm

/-- Definitional expansion of `reDiffBasis`. -/
lemma reDiffBasis_def (L : ℕ) (γ : ℕ → ℝ) (s : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) :
    reDiffBasis L γ s hγ1 hγ =
      basisOfLinearIndependentOfCardEqFinrank'
        (fun k : Fin L ↦ reVector L γ (k.val + 1) s - reVector L γ k.val s)
        (linearIndependent_reDiffVector (L := L) hγ1 hγ)
        (Module.finrank_fintype_fun_eq_card ℝ).symm := by rfl

/-- Evaluation of `reDiffBasis` on `k : Fin L`. -/
@[simp, grind =]
lemma reDiffBasis_apply (L : ℕ) (γ : ℕ → ℝ) (s : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) (k : Fin L) :
    reDiffBasis L γ s hγ1 hγ k = reVector L γ (k.val + 1) s - reVector L γ k.val s := by
  rw [reDiffBasis_def]
  simp

/-- The weighted Richardson extrapolation basis coefficients $a_1, \dots, a_L$ satisfying
$v^{L, t} = \sum_{k=1}^L a_k (v^{k, s} - v^{k - 1, s})$. -/
noncomputable def weightedRECoeff (L : ℕ) (γ : ℕ → ℝ) (s t : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) : Fin L → ℝ :=
  (reDiffBasis L γ s hγ1 hγ).repr (reVector L γ L t)

/-- Definitional expansion of `weightedRECoeff`. -/
lemma weightedRECoeff_def (L : ℕ) (γ : ℕ → ℝ) (s t : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) :
    weightedRECoeff L γ s t hγ1 hγ = (reDiffBasis L γ s hγ1 hγ).repr (reVector L γ L t) := by
  rfl

/-- Evaluation of `weightedRECoeff` at `k : Fin L`. -/
@[simp, grind =]
lemma weightedRECoeff_apply (L : ℕ) (γ : ℕ → ℝ) (s t : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) (k : Fin L) :
    weightedRECoeff L γ s t hγ1 hγ k =
      (reDiffBasis L γ s hγ1 hγ).repr (reVector L γ L t) k := by rfl

/-- Weighted RE basis decomposition: $v^{L, t}$ is expressed uniquely
in the RE difference basis $\{v^{k, s} - v^{k - 1, s}\}_{k=1}^L$ with coefficients
`weightedRECoeff`. -/
theorem reVector_eq_sum_weightedRECoeff (L : ℕ) (γ : ℕ → ℝ) (s t : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) :
    reVector L γ L t =
      ∑ k : Fin L, weightedRECoeff L γ s t hγ1 hγ k •
        (reVector L γ (k.val + 1) s - reVector L γ k.val s) := by
  have h := ((reDiffBasis L γ s hγ1 hγ).sum_repr (reVector L γ L t)).symm
  simpa [weightedRECoeff_def, reDiffBasis_apply] using h

/-- When $s = t$, all weighted RE basis coefficients equal $1$. -/
lemma weightedRECoeff_self (L : ℕ) (γ : ℕ → ℝ) (s : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) (k : Fin L) :
    weightedRECoeff L γ s s hγ1 hγ k = 1 := by
  have htel :
      reVector L γ L s =
        ∑ j : Fin L, (1 : ℝ) • (reVector L γ (j.val + 1) s - reVector L γ j.val s) := by
    simp only [one_smul]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ reVector L γ (n + 1) s - reVector L γ n s)]
    rw [Finset.sum_range_sub (fun n ↦ reVector L γ n s) L, reVector_zero, sub_zero]
  have huniq := reVector_eq_sum_weightedRECoeff L γ s s hγ1 hγ
  have heq :
      ∑ j : Fin L, (weightedRECoeff L γ s s hγ1 hγ j - 1) •
        (reVector L γ (j.val + 1) s - reVector L γ j.val s) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← huniq, ← htel, sub_self]
  have hzero :=
    (Fintype.linearIndependent_iff.mp (linearIndependent_reDiffVector (L := L) hγ1 hγ)) _ heq k
  linarith

private lemma reVector_in_shifted_span (γ : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    ∀ r, max (s - 1) 1 ≤ r → r ≤ max (t - 1) 1 →
      ∃ d : ℕ → ℝ, ∀ L : ℕ,
        reVector L γ r t =
          ∑ j ∈ Finset.Icc (max (s - 1) 1) r, d j • reVector L γ j s := by
  set s₀ : ℕ := max (s - 1) 1
  intro r hr_lo hr_hi
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hbase : r + 1 = s₀
    · refine ⟨fun j ↦ if j = s₀ then 1 else 0, fun L ↦ ?_⟩
      rw [hbase, Finset.Icc_self, Finset.sum_singleton]
      simp only [↓reduceIte, one_smul]
      exact (reVector_eq_of_le hst (le_refl s₀)).symm
    · have hr_lo' : s₀ ≤ r := by omega
      have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr_lo'
      have hrt : r + 1 < t := by omega
      rcases ih hr_lo' (by omega) with ⟨dPrev, hdPrev⟩
      set a : ℝ := (2 : ℝ) ^ γ (r + 1)
      set inv : ℝ := (a - 1)⁻¹
      let dNew : ℕ → ℝ := fun j ↦
        (if s₀ + 1 ≤ j then inv * a * dPrev (j - 1) else 0) -
          (if j ≤ r then inv * dPrev j else 0)
      refine ⟨dNew, fun L ↦ ?_⟩
      rw [reVector_succ_of_lt hr1 hrt, hdPrev L, Matrix.mulVec_sum]
      have hshift_sum :
          ∑ j ∈ Finset.Icc s₀ r,
            inv • a • (downShiftMatrix L *ᵥ (dPrev j • reVector L γ j s)) =
          ∑ j ∈ Finset.Icc (s₀ + 1) (r + 1),
            (inv * a * dPrev (j - 1)) • reVector L γ j s := by
        refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Icc] at hj ⊢
          omega
        · intro j₁ _ j₂ _ heq
          omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          exact ⟨j - 1, by rw [Finset.mem_Icc]; omega, by omega⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [Matrix.mulVec_smul, downShiftMatrix_mulVec_reVector_eq hj.1]
          simp only [Nat.add_sub_cancel, smul_smul]
          rw [mul_assoc]
      have hpart1 :
          ∑ j ∈ Finset.Icc s₀ (r + 1),
            (if s₀ + 1 ≤ j then inv * a * dPrev (j - 1) else 0) • reVector L γ j s =
          ∑ j ∈ Finset.Icc (s₀ + 1) (r + 1),
            (inv * a * dPrev (j - 1)) • reVector L γ j s := by
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.le_succ s₀))]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          simp [hj.1]
        · intro j hj hnot
          rw [Finset.mem_Icc] at hj hnot
          have hlt : ¬ (s₀ + 1 ≤ j) := by omega
          simp [hlt]
      have hpart2 :
          ∑ j ∈ Finset.Icc s₀ (r + 1),
            (if j ≤ r then inv * dPrev j else 0) • reVector L γ j s =
          ∑ j ∈ Finset.Icc s₀ r, inv • dPrev j • reVector L γ j s := by
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ r))]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          simp [hj.2, smul_smul]
        · intro j hj hnot
          rw [Finset.mem_Icc] at hj hnot
          have hgt : ¬ (j ≤ r) := by omega
          simp [hgt]
      have hrhs :
          ∑ j ∈ Finset.Icc s₀ (r + 1), dNew j • reVector L γ j s =
            ∑ j ∈ Finset.Icc s₀ (r + 1),
              (if s₀ + 1 ≤ j then inv * a * dPrev (j - 1) else 0) • reVector L γ j s -
            ∑ j ∈ Finset.Icc s₀ (r + 1),
              (if j ≤ r then inv * dPrev j else 0) • reVector L γ j s := by
        simp_rw [dNew, sub_smul, Finset.sum_sub_distrib]
      rw [hrhs, hpart1, hpart2, ← hshift_sum, smul_sub, Finset.smul_sum, Finset.smul_sum,
        Finset.smul_sum]

private lemma reVector_shift_iter {L r₀ q : ℕ} {γ : ℕ → ℝ} (hr₀ : max (q - 1) 1 ≤ r₀) :
    ∀ m : ℕ, reVector L γ (r₀ + m) q =
      ((downShiftMatrix L) ^ m) *ᵥ reVector L γ r₀ q := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hidx : r₀ + (m + 1) = (r₀ + m) + 1 := by omega
    rw [hidx, ← downShiftMatrix_mulVec_reVector_eq (by omega), ih, pow_succ', Matrix.mulVec_mulVec]

private lemma sum_tail_reVector_bij {L s₀ r₀ : ℕ} (hs₀1 : 1 ≤ s₀) (hs₀r₀ : s₀ ≤ r₀)
    (hL : r₀ ≤ L) {E : Type*} [AddCommMonoid E] (f : ℕ → E) :
    ∑ j ∈ Finset.Icc s₀ r₀, f j =
      ∑ i : Fin L, if L + s₀ ≤ i.val + 1 + r₀ then f (i.val + 1 + r₀ - L) else 0 := by
  let S : Finset (Fin L) := Finset.univ.filter fun i ↦ L + s₀ ≤ i.val + 1 + r₀
  have hS :
      ∑ i : Fin L, (if L + s₀ ≤ i.val + 1 + r₀ then f (i.val + 1 + r₀ - L) else 0) =
        ∑ i ∈ S, (if L + s₀ ≤ i.val + 1 + r₀ then f (i.val + 1 + r₀ - L) else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro i _ hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
  rw [hS]
  refine Finset.sum_bij (fun j hj ↦ ⟨L - r₀ + j - 1, by
    rw [Finset.mem_Icc] at hj
    omega⟩) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Icc] at hj₁ hj₂
    have hval : L - r₀ + j₁ - 1 = L - r₀ + j₂ - 1 := congrArg Fin.val heq
    omega
  · intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨i.val + 1 + r₀ - L, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · exact Fin.ext (by dsimp; omega)
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hcond : L + s₀ ≤ (L - r₀ + j - 1) + 1 + r₀ := by omega
    have hidx : (L - r₀ + j - 1) + 1 + r₀ - L = j := by omega
    dsimp only
    simp [hcond, hidx]

/-- Uniform boundedness of the weighted RE basis coefficients
(`\label{lemma_weighted_re_bias_variance}`, Appendix C): whenever $s \le t$, there exists a
constant $C > 0$ independent of both $k$ and the finest level $L$ such that $|a_k| \le C$ for
every $L$ and $k \in \mathrm{Fin}\,L$. -/
theorem weightedRECoeff_bounded (γ : ℕ → ℝ) (s t : ℕ)
    (hst : s ≤ t) (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) :
    ∃ C > 0, ∀ (L : ℕ) (k : Fin L), |weightedRECoeff L γ s t hγ1 hγ k| ≤ C := by
  set s₀ : ℕ := max (s - 1) 1
  set r₀ : ℕ := max (t - 1) 1
  have hs₀1 : 1 ≤ s₀ := le_max_right _ _
  have hs₀r₀ : s₀ ≤ r₀ := by omega
  rcases reVector_in_shifted_span γ s t hst r₀ hs₀r₀ le_rfl with ⟨d, hd⟩
  let Cbig : ℝ := ∑ j ∈ Finset.Icc s₀ r₀, |d j|
  let Csmall : ℝ :=
    ∑ L ∈ Finset.range r₀, ∑ k : Fin L, |weightedRECoeff L γ s t hγ1 hγ k|
  let C : ℝ := 1 + Cbig + Csmall
  have hCbig_nn : 0 ≤ Cbig := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCsmall_nn : 0 ≤ Csmall :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, ?_⟩
  intro L k
  by_cases hL : r₀ ≤ L
  · let a : Fin L → ℝ := weightedRECoeff L γ s t hγ1 hγ
    have hshift :
        reVector L γ L t =
          ∑ j ∈ Finset.Icc s₀ r₀, d j • reVector L γ (L - r₀ + j) s := by
      have hLm : r₀ + (L - r₀) = L := by omega
      calc reVector L γ L t
          = reVector L γ (r₀ + (L - r₀)) t := by rw [hLm]
        _ = ((downShiftMatrix L) ^ (L - r₀)) *ᵥ reVector L γ r₀ t :=
            reVector_shift_iter le_rfl (L - r₀)
        _ = ((downShiftMatrix L) ^ (L - r₀)) *ᵥ
              (∑ j ∈ Finset.Icc s₀ r₀, d j • reVector L γ j s) := by rw [hd L]
        _ = ∑ j ∈ Finset.Icc s₀ r₀,
              d j • (((downShiftMatrix L) ^ (L - r₀)) *ᵥ reVector L γ j s) := by
            rw [Matrix.mulVec_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
        _ = ∑ j ∈ Finset.Icc s₀ r₀, d j • reVector L γ (L - r₀ + j) s := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            rw [← reVector_shift_iter hj.1 (L - r₀), Nat.add_comm j (L - r₀)]
    let b : Fin L → ℝ := fun i ↦
      if L + s₀ ≤ i.val + 1 + r₀ then d (i.val + 1 + r₀ - L) else 0
    have hshift_fin :
        ∑ j ∈ Finset.Icc s₀ r₀, d j • reVector L γ (L - r₀ + j) s =
          ∑ i : Fin L, b i • reVector L γ (i.val + 1) s := by
      rw [sum_tail_reVector_bij hs₀1 hs₀r₀ hL (fun j ↦ d j • reVector L γ (L - r₀ + j) s)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [b]
      split_ifs with hcond
      · have hidx : L - r₀ + (i.val + 1 + r₀ - L) = i.val + 1 := by omega
        rw [hidx]
      · simp
    have hbasis :
        ∑ i : Fin L, b i • reVector L γ (i.val + 1) s =
          ∑ i : Fin L,
            (a i - (if h : i.val + 1 < L then a ⟨i.val + 1, h⟩ else 0)) •
              reVector L γ (i.val + 1) s := by
      have h := reVector_eq_sum_weightedRECoeff L γ s t hγ1 hγ
      rw [hshift, hshift_fin, sum_smul_reDiff_eq_sum_sub_smul] at h
      exact h
    have hdiff_eq :
        ∀ i : Fin L,
          a i - (if h : i.val + 1 < L then a ⟨i.val + 1, h⟩ else 0) = b i := by
      have hzero_sum :
          ∑ i : Fin L,
            ((a i - (if h : i.val + 1 < L then a ⟨i.val + 1, h⟩ else 0)) - b i) •
              reVector L γ (i.val + 1) s = 0 := by
        have hsub :
            ∑ i : Fin L,
              ((a i - (if h : i.val + 1 < L then a ⟨i.val + 1, h⟩ else 0)) - b i) •
                reVector L γ (i.val + 1) s =
            ∑ i : Fin L,
              (a i - (if h : i.val + 1 < L then a ⟨i.val + 1, h⟩ else 0)) •
                reVector L γ (i.val + 1) s -
              ∑ i : Fin L, b i • reVector L γ (i.val + 1) s := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ sub_smul _ _ _
        rw [hsub, ← hbasis, sub_self]
      have hlin :=
        (Fintype.linearIndependent_iff.mp (linearIndependent_reVector (L := L) hγ1 hγ)) _ hzero_sum
      intro i
      linarith [hlin i]
    have ha_eq : ∀ d, ∀ m (hm : m < L), L - 1 - m = d →
        a ⟨m, hm⟩ = ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ m ≤ i.val), b i := by
      intro d
      induction d with
      | zero =>
        intro m hm hd
        have hnot : ¬ (m + 1 < L) := by omega
        have h := hdiff_eq ⟨m, hm⟩
        simp only [hnot, ↓reduceDIte, sub_zero] at h
        have hfilt : Finset.univ.filter (fun i : Fin L ↦ m ≤ i.val) = {⟨m, hm⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton, h]
      | succ d ih =>
        intro m hm hd
        have hlt : m + 1 < L := by omega
        have h := hdiff_eq ⟨m, hm⟩
        simp only [hlt, ↓reduceDIte] at h
        have hnext := ih (m + 1) hlt (by omega)
        have hfilt :
            Finset.univ.filter (fun i : Fin L ↦ m ≤ i.val) =
              insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin L ↦ m + 1 ≤ i.val)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem :
            (⟨m, hm⟩ : Fin L) ∉ Finset.univ.filter (fun i : Fin L ↦ m + 1 ≤ i.val) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem, ← hnext]
        linarith
    have habs_a : |a k| ≤ ∑ i : Fin L, |b i| := by
      rw [ha_eq (L - 1 - k.val) k.val k.isLt rfl]
      calc |∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ k.val ≤ i.val), b i|
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ k.val ≤ i.val), |b i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin L, |b i| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    have hsum_b : ∑ i : Fin L, |b i| = Cbig := by
      dsimp only [Cbig]
      rw [sum_tail_reVector_bij hs₀1 hs₀r₀ hL (fun j ↦ |d j|)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [b]
      split_ifs
      · rfl
      · simp
    have : |a k| ≤ Cbig := hsum_b ▸ habs_a
    linarith
  · have hmem : L ∈ Finset.range r₀ := Finset.mem_range.mpr (by omega)
    have h1 : |weightedRECoeff L γ s t hγ1 hγ k| ≤
        ∑ i : Fin L, |weightedRECoeff L γ s t hγ1 hγ i| :=
      Finset.single_le_sum (f := fun i : Fin L ↦ |weightedRECoeff L γ s t hγ1 hγ i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ i : Fin L, |weightedRECoeff L γ s t hγ1 hγ i| ≤ Csmall :=
      Finset.single_le_sum
        (f := fun n ↦ ∑ i : Fin n, |weightedRECoeff n γ s t hγ1 hγ i|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hmem
    linarith

/-- Weighted Richardson extrapolation estimates: under
`HasPathwiseExpansion` with $1 \le s, t \le q$, the bias `(WRE, M1)` decays at rate $\gamma(t)$,
the weighted difference variance `(WRE, M2)` decays at rate $2 \gamma(s)$ times $a_k^2$, the model
group cost `(WRE, M3)` grows at rate $\gamma_{\mathrm{cost}}$, and when $s \le t$ the weights $a_k$
are bounded uniformly in $k$ and $L$. -/
theorem weightedRE_bias_variance_cost {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q s t : ℕ} {γ : ℕ → ℝ} {γCost : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ q γ γCost)
    (hs1 : 1 ≤ s) (hsq : s ≤ q) (ht1 : 1 ≤ t) (htq : t ≤ q) :
    let hγs : StrictMonoOn γ (Set.Icc 1 s) :=
      hexp.gamma_strictMono.mono (Set.Icc_subset_Icc_right hsq)
    ∃ C > 0,
      (∀ (L k : ℕ), 1 ≤ k → k ≤ L →
        |∑ i : Fin L, reVector L γ k t i * (∫ ω, ZSeq (i.val + 1) ω ∂μ) - ∫ ω, Z ω ∂μ| ≤
          C * (2 : ℝ) ^ (-(k : ℝ) * γ t)) ∧
      (∀ (L : ℕ) (k : Fin L),
        let a := weightedRECoeff L γ s t hexp.gamma_one hγs k
        variance (fun ω ↦ ∑ i : Fin L,
          (a * (reVector L γ (k.val + 1) s i - reVector L γ k.val s i)) *
            ZSeq (i.val + 1) ω) μ ≤
          C * a ^ 2 * (2 : ℝ) ^ (-2 * ((k.val + 1 : ℕ) : ℝ) * γ s)) ∧
      (∀ (L k : ℕ), 1 ≤ k → k ≤ L →
        ∑ i ∈ reModelGroup L s k, cost (i.val + 1) ≤ C * (2 : ℝ) ^ ((k : ℝ) * γCost)) ∧
      (s ≤ t → ∀ (L : ℕ) (k : Fin L), |weightedRECoeff L γ s t hexp.gamma_one hγs k| ≤ C) := by
  intro hγs
  rcases reVector_bias_variance_cost (hexp.of_le ht1 htq) with ⟨Ct, hCt, hbt⟩
  rcases reVector_bias_variance_cost (hexp.of_le hs1 hsq) with ⟨Cs, hCs, hbs⟩
  have hba : ∃ Ca > 0, s ≤ t → ∀ (L : ℕ) (k : Fin L),
      |weightedRECoeff L γ s t hexp.gamma_one hγs k| ≤ Ca := by
    by_cases hst : s ≤ t
    · rcases weightedRECoeff_bounded γ s t hst hexp.gamma_one hγs with ⟨Ca, hCa, hbound⟩
      exact ⟨Ca, hCa, fun _ ↦ hbound⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hst⟩
  rcases hba with ⟨Ca, hCa, hbound_a⟩
  let C : ℝ := max (max Ct Cs) Ca
  have hC_pos : 0 < C := lt_of_lt_of_le hCa (le_max_right _ _)
  have hCt_le : Ct ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCs_le : Cs ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCa_le : Ca ≤ C := le_max_right _ _
  refine ⟨C, hC_pos, ?_, ?_, ?_, ?_⟩
  · intro L k hk1 hkL
    exact le_trans (hbt L k hk1 hkL).1 (mul_le_mul_of_nonneg_right hCt_le (by positivity))
  · intro L k
    dsimp only
    set a := weightedRECoeff L γ s t hexp.gamma_one hγs k
    have hpull :
        (fun ω ↦ ∑ i : Fin L,
          (a * (reVector L γ (k.val + 1) s i - reVector L γ k.val s i)) * ZSeq (i.val + 1) ω) =
        fun ω ↦ a * ∑ i : Fin L,
          (reVector L γ (k.val + 1) s i - reVector L γ k.val s i) * ZSeq (i.val + 1) ω := by
      ext ω
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpull, variance_const_mul]
    have hvar := (hbs L (k.val + 1) (by omega) k.isLt).2.1
    simp only [Nat.add_sub_cancel] at hvar
    calc a ^ 2 * variance (fun ω ↦ ∑ i : Fin L,
            (reVector L γ (k.val + 1) s i - reVector L γ k.val s i) * ZSeq (i.val + 1) ω) μ
        ≤ a ^ 2 * (Cs * (2 : ℝ) ^ (-2 * ((k.val + 1 : ℕ) : ℝ) * γ s)) :=
          mul_le_mul_of_nonneg_left hvar (sq_nonneg a)
      _ = Cs * a ^ 2 * (2 : ℝ) ^ (-2 * ((k.val + 1 : ℕ) : ℝ) * γ s) := by ring
      _ ≤ C * a ^ 2 * (2 : ℝ) ^ (-2 * ((k.val + 1 : ℕ) : ℝ) * γ s) := by
          gcongr
  · intro L k hk1 hkL
    exact le_trans (hbs L k hk1 hkL).2.2 (mul_le_mul_of_nonneg_right hCs_le (by positivity))
  · intro hst L k
    exact le_trans (hbound_a hst L k) hCa_le

/-- Exact equality between the model covariance quadratic form on
$a_k (v^{k + 1, s} - v^{k, s})$ (0-based `k : Fin L`) and the variance of the corresponding
weighted linear combination of $Z_1, \dots, Z_L$. -/
lemma weightedRE_sub_dotProduct_mulVec_eq {Ω : Type*} [MeasurableSpace Ω]
    {ZSeq : ℕ → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hZ : ∀ ℓ ≥ 1, MemLp (ZSeq ℓ) 2 μ) (L : ℕ) (γ : ℕ → ℝ) (s t : ℕ)
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 s)) (k : Fin L) :
    let a := weightedRECoeff L γ s t hγ1 hγ k
    (a • (reVector L γ (k.val + 1) s - reVector L γ k.val s)) ⬝ᵥ
        (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ *ᵥ
          (a • (reVector L γ (k.val + 1) s - reVector L γ k.val s))) =
      variance (fun ω ↦ ∑ i : Fin L,
        (a * (reVector L γ (k.val + 1) s i - reVector L γ k.val s i)) *
          ZSeq (i.val + 1) ω) μ := by
  have hmem : ∀ i : Fin L, MemLp (ZSeq (i.val + 1)) 2 μ := fun i ↦ hZ (i.val + 1) (by omega)
  intro a
  simpa [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
    (variance_linearComb_eq_dotProduct_mulVec hmem
      (a • (reVector L γ (k.val + 1) s - reVector L γ k.val s))).symm

/-- Quadratic-form variance estimate `(WRE, M2)`: under
`HasPathwiseExpansion` with $1 \le s \le q$, there exists a constant $C > 0$ independent of $k$
and $L$ such that $[a_k (v^{k + 1, s} - v^{k, s})]^\top C_L [a_k (v^{k + 1, s} - v^{k, s})]
\le C a_k^2 2^{-2 (k + 1) \gamma(s)}$ for all $L$ and $k \in \mathrm{Fin}\,L$. -/
theorem weightedRE_sub_dotProduct_mulVec_le {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q s t : ℕ} {γ : ℕ → ℝ} {γCost : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ q γ γCost)
    (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    let hγs : StrictMonoOn γ (Set.Icc 1 s) :=
      hexp.gamma_strictMono.mono (Set.Icc_subset_Icc_right hsq)
    ∃ C > 0, ∀ (L : ℕ) (k : Fin L),
      let a := weightedRECoeff L γ s t hexp.gamma_one hγs k
      (a • (reVector L γ (k.val + 1) s - reVector L γ k.val s)) ⬝ᵥ
        (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ *ᵥ
          (a • (reVector L γ (k.val + 1) s - reVector L γ k.val s))) ≤
        C * a ^ 2 * (2 : ℝ) ^ (-2 * ((k.val + 1 : ℕ) : ℝ) * γ s) := by
  intro hγs
  rcases reVector_sub_dotProduct_mulVec_le (hexp.of_le hs1 hsq) with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun L k ↦ ?_⟩
  dsimp only
  set a := weightedRECoeff L γ s t hexp.gamma_one hγs k
  set v := reVector L γ (k.val + 1) s - reVector L γ k.val s
  have hquad :
      (a • v) ⬝ᵥ (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ *ᵥ (a • v)) =
        a ^ 2 * (v ⬝ᵥ (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ *ᵥ v)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [hquad]
  have hk := hbound L (k.val + 1) (by omega) k.isLt
  simp only [Nat.add_sub_cancel] at hk
  calc a ^ 2 * (v ⬝ᵥ (modelCovMatrix (fun i : Fin L ↦ ZSeq (i.val + 1)) μ *ᵥ v))
      ≤ a ^ 2 * (C * (2 : ℝ) ^ (-2 * ((k.val + 1 : ℕ) : ℝ) * γ s)) :=
        mul_le_mul_of_nonneg_left hk (sq_nonneg a)
    _ = C * a ^ 2 * (2 : ℝ) ^ (-2 * ((k.val + 1 : ℕ) : ℝ) * γ s) := by ring

end Papers.arxiv_2012_03658

end
