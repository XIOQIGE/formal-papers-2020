module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raaz Dwivedi, Chandan Singh, Bin Yu, Martin
   J. Wainwright, "Revisiting minimum description length complexity in overparameterized
   models", arXiv:2006.10189 (v4), https://arxiv.org/abs/2006.10189. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_10189.KernelMethod

/-!
# Explicit-Constant MDL Complexity Rates for Smooth and Exponential Kernels

This module formalizes the eigenvalue-decay specialization bounds on kernel `MDL-COMP` from
Raaz Dwivedi, Chandan Singh, Bin Yu, and Martin J. Wainwright, *Revisiting minimum description
length complexity in overparameterized models* (`arXiv:2006.10189v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2006_10189.kernelSNR`, `Papers.arxiv_2006_10189.kernelSmoothConst`,
  `Papers.arxiv_2006_10189.polyKernelPrefactor`,
  `Papers.arxiv_2006_10189.expLinearKernelPrefactor`,
  `Papers.arxiv_2006_10189.stretchedExpKernelPrefactor`: kernel signal-to-noise ratio and
  explicit closed-form prefactors for polynomial, exponential, and stretched-exponential
  eigenvalue decay.
- `Papers.arxiv_2006_10189.kernelMDLComp_le_of_poly_decay`,
  `Papers.arxiv_2006_10189.kernelMDLComp_le_of_unit_diag_poly_decay`: general polynomial
  eigenvalue decay rate `O(C_{\alpha, \mathrm{SNR}} (\log(n \mathrm{SNR}^2) / n)^{2\alpha /
  (1 + 2\alpha)})` for `2 \alpha > 1`.
- `Papers.arxiv_2006_10189.kernelMDLComp_le_of_sobolev_decay`: Sobolev smoothness specialization
  `\alpha = \omega / d` (`\omega > d / 2`) with rate exponent `2 \omega / (2 \omega + d)`.
- `Papers.arxiv_2006_10189.kernelMDLComp_le_of_ntk_decay`: neural tangent kernel and deep random
  feature specialization `\alpha = (d + a) / 2` (`d + a > 1`) with rate exponent
  `(d + a) / (d + a + 1)`.
- `Papers.arxiv_2006_10189.kernelMDLComp_le_of_exp_linear_decay`,
  `Papers.arxiv_2006_10189.kernelMDLComp_le_of_unit_diag_exp_linear_decay`: exponential decay
  `\rho_i \le C_0 n \exp(-(i + 1) / d)` yielding `O(d \log^2(n d \mathrm{SNR}^2) / n)`.
- `Papers.arxiv_2006_10189.kernelMDLComp_le_of_stretched_exp_decay`,
  `Papers.arxiv_2006_10189.kernelMDLComp_le_of_unit_diag_stretched_exp_decay`,
  `Papers.arxiv_2006_10189.kernelMDLComp_le_of_unit_diag_exp_decay_dim_one`:
  stretched-exponential decay `\rho_i \le C_0 n \exp(-(i + 1)^{1 / d})` yielding the sharp rate
  `O((\log(n \mathrm{SNR}^2))^{d + 1} / n)` for all `d \ge 1`.

## Source correspondence

- `main.tex` (`arXiv:2006.10189v4`):
  - Section 4.2: Corollary 1, Eq. `(32)`.
  - Appendix C.6: proof of Corollary 1, Eq. `(73)`.

## Formalization notes

See `Papers/arxiv_2006_10189/README.md` (`## Formalization Notes`) for notes on explicit prefactors
suppressed by `\precsim` and `\asymp` in Corollary 1, and on the distinction between exponential
eigenvalue decay `n \exp(-i / d)` analyzed in Appendix C.6.2 (giving
`O(d \log^2(n d \mathrm{SNR}^2) / n)`) and stretched-exponential decay `n \exp(-i^{1/d})` stated
in Eq. `(32)` (giving the sharp rate `O((\log(n \mathrm{SNR}^2))^{d + 1} / n)` for all `d \ge 1`,
coinciding at `d = 1`).
-/

public section

namespace Papers.arxiv_2006_10189

open Real Set
open scoped BigOperators Matrix

/-! ### 1. Signal-to-Noise Ratio, Smooth-Kernel Constants, and Elementary Sum Estimates -/

section ConstantsAndHelpers

/-- Kernel signal-to-noise ratio `\mathrm{SNR} = \Vert f^\star \Vert_{\mathbb{H}} / \sigma`
with `\sigma = \sqrt{\sigma^2}`. -/
noncomputable def kernelSNR {H : Type*} [SeminormedAddCommGroup H] (fstar : H) (σSq : ℝ) : ℝ :=
  ‖fstar‖ / Real.sqrt σSq

theorem kernelSNR_def {H : Type*} [SeminormedAddCommGroup H] (fstar : H) (σSq : ℝ) :
    kernelSNR fstar σSq = ‖fstar‖ / Real.sqrt σSq := by rfl

@[simp, grind =]
theorem kernelSNR_apply {H : Type*} [SeminormedAddCommGroup H] (fstar : H) (σSq : ℝ) :
    kernelSNR fstar σSq = ‖fstar‖ / Real.sqrt σSq := by rfl

/-- For `0 < σSq`, `(kernelSNR fstar σSq) ^ 2 = ‖fstar‖ ^ 2 / σSq`. -/
theorem kernelSNR_sq {H : Type*} [SeminormedAddCommGroup H] (fstar : H) {σSq : ℝ}
    (hσ : 0 < σSq) :
    (kernelSNR fstar σSq) ^ 2 = ‖fstar‖ ^ 2 / σSq := by
  rw [kernelSNR_apply, div_pow, Real.sq_sqrt hσ.le]

/-- Smooth-kernel scaling factor
`C_{\alpha, \mathrm{SNR}} = \alpha^{2 \alpha / (1 + 2 \alpha)}
\mathrm{SNR}^{2 / (1 + 2 \alpha)}`. -/
noncomputable def kernelSmoothConst (α snr : ℝ) : ℝ :=
  α ^ (2 * α / (1 + 2 * α)) * snr ^ (2 / (1 + 2 * α))

theorem kernelSmoothConst_def (α snr : ℝ) :
    kernelSmoothConst α snr = α ^ (2 * α / (1 + 2 * α)) * snr ^ (2 / (1 + 2 * α)) := by rfl

@[simp, grind =]
theorem kernelSmoothConst_apply (α snr : ℝ) :
    kernelSmoothConst α snr = α ^ (2 * α / (1 + 2 * α)) * snr ^ (2 / (1 + 2 * α)) := by rfl

/-- Explicit prefactor `(C_0 + 2 + (2 \alpha - 1)^{-1}) / 2` for polynomial eigenvalue decay
`\rho_i \le C_0 n (i + 1)^{-2 \alpha}` (`2 \alpha > 1`). -/
noncomputable def polyKernelPrefactor (α C₀ : ℝ) : ℝ :=
  (C₀ + 2 + (2 * α - 1)⁻¹) / 2

theorem polyKernelPrefactor_def (α C₀ : ℝ) :
    polyKernelPrefactor α C₀ = (C₀ + 2 + (2 * α - 1)⁻¹) / 2 := by rfl

@[simp, grind =]
theorem polyKernelPrefactor_apply (α C₀ : ℝ) :
    polyKernelPrefactor α C₀ = (C₀ + 2 + (2 * α - 1)⁻¹) / 2 := by rfl

/-- Explicit prefactor `C_0 / 8 + 1` for exponential eigenvalue decay
`\rho_i \le C_0 n \exp(-(i + 1) / d)`. -/
noncomputable def expLinearKernelPrefactor (C₀ : ℝ) : ℝ :=
  C₀ / 8 + 1

theorem expLinearKernelPrefactor_def (C₀ : ℝ) :
    expLinearKernelPrefactor C₀ = C₀ / 8 + 1 := by rfl

@[simp, grind =]
theorem expLinearKernelPrefactor_apply (C₀ : ℝ) :
    expLinearKernelPrefactor C₀ = C₀ / 8 + 1 := by rfl

/-- Explicit prefactor `C_0 / 8 + \frac{3}{4} 2^d + 2^{d - 1} (2 d)!` for stretched-exponential
eigenvalue decay `\rho_i \le C_0 n \exp(-(i + 1)^{1 / d})`. -/
noncomputable def stretchedExpKernelPrefactor (d : ℕ) (C₀ : ℝ) : ℝ :=
  C₀ / 8 + (3 / 4) * (2 : ℝ) ^ d + (2 : ℝ) ^ d * ((2 * d).factorial : ℝ) / 2

theorem stretchedExpKernelPrefactor_def (d : ℕ) (C₀ : ℝ) :
    stretchedExpKernelPrefactor d C₀ =
      C₀ / 8 + (3 / 4) * (2 : ℝ) ^ d + (2 : ℝ) ^ d * ((2 * d).factorial : ℝ) / 2 := by rfl

@[simp, grind =]
theorem stretchedExpKernelPrefactor_apply (d : ℕ) (C₀ : ℝ) :
    stretchedExpKernelPrefactor d C₀ =
      C₀ / 8 + (3 / 4) * (2 : ℝ) ^ d + (2 : ℝ) ^ d * ((2 * d).factorial : ℝ) / 2 := by rfl

private lemma kernelMDLComp_le_at_lam {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (fstar : H) {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) :
    let hK := RKHS.sampleGramMatrix_posSemidef H pts
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      (lam / (2 * (n : ℝ))) * ((kernelSNR fstar σSq) ^ 2) +
        (2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
          Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1) := by
  intro hK
  have hstep₀ := kernelMDLComp_le_sInf_nthEigenvalue pts fstar hσ
  have hbdd :
      BddBelow
        ((fun l ↦
            (l / (2 * (n : ℝ))) * (‖fstar‖ ^ 2 / σSq) +
              (2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
                Real.log (hK.isHermitian.nthEigenvalue i.val / l + 1)) '' Set.Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    dsimp only
    rw [← kernelMDLUpperObj_eq_nthEigenvalue]
    exact kernelMDLUpperObj_nonneg hK (sq_nonneg _) hσ hl
  rw [kernelSNR_sq fstar hσ]
  exact le_trans hstep₀ (csInf_le hbdd ⟨lam, hlam, rfl⟩)

private lemma two_lt_log_mul_snr_sq {n : ℕ} (hn : 0 < n) {snr : ℝ} (hsnr : Real.exp 1 < snr) :
    2 < Real.log ((n : ℝ) * snr ^ 2) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsq : Real.exp 2 < snr ^ 2 := by
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    exact sq_lt_sq' (by linarith) hsnr
  have hprod : Real.exp 2 < (n : ℝ) * snr ^ 2 := by nlinarith [Real.exp_pos 2]
  have hlog := Real.log_lt_log (Real.exp_pos 2) hprod
  rwa [Real.log_exp] at hlog

private lemma card_filter_add_one_le (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ((Finset.univ.filter fun i : Fin n ↦ (i : ℝ) + 1 ≤ B).card : ℝ) ≤ B := by
  let S := Finset.univ.filter fun i : Fin n ↦ (i : ℝ) + 1 ≤ B
  have hsub : S.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range ⌊B⌋₊ := by
    intro k hk
    rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
    have hiB : ((i.val + 1 : ℕ) : ℝ) ≤ B := by
      push_cast
      exact (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (Nat.le_floor hiB)
  have hcard : S.card ≤ ⌊B⌋₊ := by
    have h := Finset.card_le_card hsub
    simpa using h
  exact le_trans (Nat.cast_le.mpr hcard) (Nat.floor_le hB)

private lemma log_add_one_le_one_add_log_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    Real.log (t + 1) ≤ 1 + Real.log t := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp 1
    linarith
  have hle : t + 1 ≤ Real.exp 1 * t := by nlinarith
  have hpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  calc
    Real.log (t + 1) ≤ Real.log (Real.exp 1 * t) := Real.log_le_log (by positivity) hle
    _ = 1 + Real.log t := by rw [Real.log_mul (Real.exp_pos 1).ne' hpos.ne', Real.log_exp]

private lemma log_add_one_le_self {x : ℝ} (hx : 0 ≤ x) :
    Real.log (x + 1) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < x + 1)
  linarith

private lemma rpow_neg_le_telescoping {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    (x + 1) ^ (-p) ≤ (p - 1)⁻¹ * (x ^ (1 - p) - (x + 1) ^ (1 - p)) := by
  let g : ℝ → ℝ := fun t ↦ -(p - 1)⁻¹ * t ^ (1 - p)
  have hp_ne : p - 1 ≠ 0 := by linarith
  have hderiv : ∀ t ∈ Set.Icc x (x + 1), HasDerivAt g (t ^ (-p)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx ht.1
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl ht_pos.ne')).const_mul (-(p - 1)⁻¹)
    have hval : -(p - 1)⁻¹ * ((1 - p) * t ^ (1 - p - 1)) = t ^ (-p) := by
      have hexp : 1 - p - 1 = -p := by ring
      rw [hexp]
      field_simp
      ring
    rwa [hval] at hd
  have hcont : ContinuousOn g (Set.Icc x (x + 1)) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ t ^ (-p))
    (by linarith : x < x + 1) hcont fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht)
  have hc_pos : 0 < c := lt_trans hx hc_mem.1
  have hmono : (x + 1) ^ (-p) ≤ c ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
  have hslope :
      (g (x + 1) - g x) / (x + 1 - x) = (p - 1)⁻¹ * (x ^ (1 - p) - (x + 1) ^ (1 - p)) := by
    simp only [g]
    ring
  linarith

private lemma sum_Ico_rpow_neg_le_sub (m N : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) :
    ∑ k ∈ Finset.Ico m (m + N), ((k : ℝ) + 1) ^ (-p) ≤
      (p - 1)⁻¹ * ((m : ℝ) ^ (1 - p) - ((m + N : ℕ) : ℝ) ^ (1 - p)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m N)]
      have hpos : (0 : ℝ) < (m + N : ℕ) := Nat.cast_pos.mpr (by omega)
      have hstep := rpow_neg_le_telescoping hp hpos
      have hcast : (((m + N + 1 : ℕ) : ℝ)) = ((m + N : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

private lemma sum_Ico_rpow_neg_le (m N : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) :
    ∑ k ∈ Finset.Ico m (m + N), ((k : ℝ) + 1) ^ (-p) ≤ (p - 1)⁻¹ * (m : ℝ) ^ (1 - p) := by
  have hsub := sum_Ico_rpow_neg_le_sub m N hm hp
  have hnonneg : 0 ≤ (p - 1)⁻¹ * (((m + N : ℕ) : ℝ) ^ (1 - p)) :=
    mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith

private lemma sum_fin_rpow_neg_le (n : ℕ) {p : ℝ} (hp : 1 < p) :
    ∑ i : Fin n, ((i : ℝ) + 1) ^ (-p) ≤ 1 + (p - 1)⁻¹ := by
  classical
  let zeroSet := Finset.univ.filter fun i : Fin n ↦ i.val = 0
  let posSet := Finset.univ.filter fun i : Fin n ↦ ¬ (i.val = 0)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val = 0)]
  have hz : ∑ i ∈ zeroSet, ((i : ℝ) + 1) ^ (-p) ≤ 1 := by
    calc
      ∑ i ∈ zeroSet, ((i : ℝ) + 1) ^ (-p)
        ≤ ∑ _i ∈ zeroSet, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi0 : i.val = 0 := (Finset.mem_filter.mp hi).2
            simp [hi0]
      _ = (zeroSet.card : ℝ) := by simp
      _ ≤ 1 := by
          have hcard : zeroSet.card ≤ 1 := by
            refine Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext ?_
            rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
          exact_mod_cast hcard
  have hpos_sum : ∑ i ∈ posSet, ((i : ℝ) + 1) ^ (-p) ≤ (p - 1)⁻¹ := by
    have hmap_sub : posSet.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Ico 1 (1 + n) := by
      intro k hk
      rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
      simp only [Function.Embedding.coeFn_mk]
      have hi_ne : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hi_ne, Nat.lt_add_left 1 i.isLt⟩
    calc
      ∑ i ∈ posSet, ((i : ℝ) + 1) ^ (-p)
        = ∑ k ∈ posSet.map ⟨Fin.val, Fin.val_injective⟩, ((k : ℝ) + 1) ^ (-p) := by
            rw [Finset.sum_map]; rfl
      _ ≤ ∑ k ∈ Finset.Ico 1 (1 + n), ((k : ℝ) + 1) ^ (-p) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun k _ _ ↦
              Real.rpow_nonneg (by positivity) _
      _ ≤ (p - 1)⁻¹ * ((1 : ℕ) : ℝ) ^ (1 - p) := sum_Ico_rpow_neg_le 1 n le_rfl hp
      _ = (p - 1)⁻¹ := by simp
  linarith

end ConstantsAndHelpers

/-! ### 2. Polynomial, Sobolev, and Neural Tangent Kernel Eigenvalue Decay -/

section PolynomialDecay

private lemma sum_poly_log_le (n : ℕ) {α M : ℝ} (hα : 1 < 2 * α) (hM : 0 < M) :
    ∑ i : Fin n, Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1) ≤
      M * (1 + 2 * α / (2 * α - 1) + 2 * α * max (Real.log M) 0) := by
  classical
  let head := Finset.univ.filter fun i : Fin n ↦ (i : ℝ) + 1 ≤ M
  let tail := Finset.univ.filter fun i : Fin n ↦ ¬ ((i : ℝ) + 1 ≤ M)
  have hsplit :
      ∑ i : Fin n, Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1) =
        (∑ i ∈ head, Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1)) +
          ∑ i ∈ tail, Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hhead :
      ∑ i ∈ head, Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1) ≤
        M * (1 + 2 * α * max (Real.log M) 0) := by
    by_cases hM1 : M < 1
    · have hempty : head = ∅ := by
        ext i
        simp only [head, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        have : (1 : ℝ) ≤ (i : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
        linarith
      rw [hempty, Finset.sum_empty]
      have : 0 ≤ 2 * α * max (Real.log M) 0 := mul_nonneg (by linarith) (le_max_right _ _)
      positivity
    · push Not at hM1
      have hterm : ∀ i ∈ head,
          Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1) ≤ 1 + 2 * α * max (Real.log M) 0 := by
        intro i hi
        have hiM : (i : ℝ) + 1 ≤ M := (Finset.mem_filter.mp hi).2
        have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
        have hdiv1 : 1 ≤ M / ((i : ℝ) + 1) := (one_le_div (by positivity)).mpr hiM
        have hdivM : M / ((i : ℝ) + 1) ≤ M := div_le_self hM.le hi1
        have hrpow1 : 1 ≤ (M / ((i : ℝ) + 1)) ^ (2 * α) := Real.one_le_rpow hdiv1 (by linarith)
        have hrpowM : (M / ((i : ℝ) + 1)) ^ (2 * α) ≤ M ^ (2 * α) :=
          Real.rpow_le_rpow (by positivity) hdivM (by linarith)
        calc
          Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1)
            ≤ 1 + Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α)) :=
              log_add_one_le_one_add_log_of_one_le hrpow1
          _ ≤ 1 + Real.log (M ^ (2 * α)) := by gcongr
          _ = 1 + 2 * α * Real.log M := by rw [Real.log_rpow hM]
          _ ≤ 1 + 2 * α * max (Real.log M) 0 := by
              gcongr
              exact le_max_left _ _
      calc
        ∑ i ∈ head, Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1)
          ≤ ∑ _i ∈ head, (1 + 2 * α * max (Real.log M) 0) := Finset.sum_le_sum hterm
        _ = (head.card : ℝ) * (1 + 2 * α * max (Real.log M) 0) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ M * (1 + 2 * α * max (Real.log M) 0) := by
            refine mul_le_mul_of_nonneg_right (card_filter_add_one_le n hM.le) ?_
            have : 0 ≤ 2 * α * max (Real.log M) 0 :=
              mul_nonneg (by linarith) (le_max_right _ _)
            linarith
  have htail :
      ∑ i ∈ tail, Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1) ≤
        M * (2 * α / (2 * α - 1)) := by
    have hterm_le : ∀ i ∈ tail,
        Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1) ≤
          M ^ (2 * α) * ((i : ℝ) + 1) ^ (-2 * α) := by
      intro i _
      have hpos_i : 0 < (i : ℝ) + 1 := by positivity
      calc
        Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1)
          ≤ (M / ((i : ℝ) + 1)) ^ (2 * α) := log_add_one_le_self (by positivity)
        _ = M ^ (2 * α) / ((i : ℝ) + 1) ^ (2 * α) := Real.div_rpow hM.le hpos_i.le _
        _ = M ^ (2 * α) * ((i : ℝ) + 1) ^ (-2 * α) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hpos_i.le, neg_mul]
    have hsum_step :
        ∑ i ∈ tail, Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1) ≤
          M ^ (2 * α) * ∑ i ∈ tail, ((i : ℝ) + 1) ^ (-2 * α) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    by_cases hM1 : M ≤ 1
    · have hMrpow : M ^ (2 * α) ≤ M := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hM hM1 (by linarith : (1 : ℝ) ≤ 2 * α)
      have huniv_le : ∑ i ∈ tail, ((i : ℝ) + 1) ^ (-2 * α) ≤ 2 * α / (2 * α - 1) := by
        have hsub_univ :
            ∑ i ∈ tail, ((i : ℝ) + 1) ^ (-2 * α) ≤
              ∑ i : Fin n, ((i : ℝ) + 1) ^ (-2 * α) :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ Real.rpow_nonneg (by positivity) _
        have hall : ∑ i : Fin n, ((i : ℝ) + 1) ^ (-2 * α) ≤ 1 + (2 * α - 1)⁻¹ := by
          simpa only [neg_mul] using sum_fin_rpow_neg_le n hα
        have hfrac : 1 + (2 * α - 1)⁻¹ = 2 * α / (2 * α - 1) := by
          have : 2 * α - 1 ≠ 0 := by linarith
          field_simp
          ring
        linarith
      have hsum_nonneg : 0 ≤ ∑ i ∈ tail, ((i : ℝ) + 1) ^ (-2 * α) :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (by positivity) _
      calc
        ∑ i ∈ tail, Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1)
          ≤ M ^ (2 * α) * ∑ i ∈ tail, ((i : ℝ) + 1) ^ (-2 * α) := hsum_step
        _ ≤ M * (2 * α / (2 * α - 1)) :=
            mul_le_mul hMrpow huniv_le hsum_nonneg hM.le
    · push Not at hM1
      let m := ⌊M⌋₊
      have hM_lt_m1 : M < (m : ℝ) + 1 := Nat.lt_floor_add_one M
      let eqSet := tail.filter fun i : Fin n ↦ i.val = m
      let gtSet := tail.filter fun i : Fin n ↦ ¬ (i.val = m)
      have htail_split :
          ∑ i ∈ tail, ((i : ℝ) + 1) ^ (-2 * α) =
            (∑ i ∈ eqSet, ((i : ℝ) + 1) ^ (-2 * α)) +
              ∑ i ∈ gtSet, ((i : ℝ) + 1) ^ (-2 * α) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      have heq_le : M ^ (2 * α) * ∑ i ∈ eqSet, ((i : ℝ) + 1) ^ (-2 * α) ≤ M := by
        have hcard : eqSet.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext ?_
          rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
        have hterm1 : ∀ i ∈ eqSet, M ^ (2 * α) * ((i : ℝ) + 1) ^ (-2 * α) ≤ 1 := by
          intro i hi
          have hiM : M < (i : ℝ) + 1 :=
            not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hpos_i : 0 < (i : ℝ) + 1 := by positivity
          have hdiv_le : M / ((i : ℝ) + 1) ≤ 1 := (div_le_one hpos_i).mpr hiM.le
          calc
            M ^ (2 * α) * ((i : ℝ) + 1) ^ (-2 * α)
              = (M / ((i : ℝ) + 1)) ^ (2 * α) := by
                  rw [Real.div_rpow hM.le hpos_i.le, div_eq_mul_inv,
                    ← Real.rpow_neg hpos_i.le, neg_mul]
            _ ≤ 1 := Real.rpow_le_one (by positivity) hdiv_le (by linarith)
        calc
          M ^ (2 * α) * ∑ i ∈ eqSet, ((i : ℝ) + 1) ^ (-2 * α)
            = ∑ i ∈ eqSet, M ^ (2 * α) * ((i : ℝ) + 1) ^ (-2 * α) := Finset.mul_sum _ _ _
          _ ≤ ∑ _i ∈ eqSet, (1 : ℝ) := Finset.sum_le_sum hterm1
          _ = (eqSet.card : ℝ) := by simp
          _ ≤ 1 := by exact_mod_cast hcard
          _ ≤ M := hM1.le
      have hgt_le :
          M ^ (2 * α) * ∑ i ∈ gtSet, ((i : ℝ) + 1) ^ (-2 * α) ≤ (2 * α - 1)⁻¹ * M := by
        have hmap_sub :
            gtSet.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Ico (m + 1) ((m + 1) + n) := by
          intro k hk
          rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
          simp only [Function.Embedding.coeFn_mk]
          have hi_ne : i.val ≠ m := (Finset.mem_filter.mp hi).2
          have hi_lt : i.val < n := i.isLt
          have hm_le : m ≤ i.val := by
            by_contra hlt
            push Not at hlt
            have hle_m : (i.val + 1 : ℕ) ≤ m := hlt
            have hle_R : (i : ℝ) + 1 ≤ M :=
              le_trans (by exact_mod_cast hle_m) (Nat.floor_le hM.le)
            have hi_tail : M < (i : ℝ) + 1 :=
              not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            linarith
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hsum_gt :
            ∑ i ∈ gtSet, ((i : ℝ) + 1) ^ (-2 * α) ≤ (2 * α - 1)⁻¹ * M ^ (1 - 2 * α) := by
          calc
            ∑ i ∈ gtSet, ((i : ℝ) + 1) ^ (-2 * α)
              = ∑ k ∈ gtSet.map ⟨Fin.val, Fin.val_injective⟩, ((k : ℝ) + 1) ^ (-2 * α) := by
                  rw [Finset.sum_map]; rfl
            _ ≤ ∑ k ∈ Finset.Ico (m + 1) ((m + 1) + n), ((k : ℝ) + 1) ^ (-2 * α) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun k _ _ ↦
                    Real.rpow_nonneg (by positivity) _
            _ ≤ (2 * α - 1)⁻¹ * ((m + 1 : ℕ) : ℝ) ^ (1 - 2 * α) := by
                  simpa only [neg_mul] using sum_Ico_rpow_neg_le (m + 1) n (by omega) hα
            _ ≤ (2 * α - 1)⁻¹ * M ^ (1 - 2 * α) := by
                  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))
                  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
                  rw [hcast]
                  exact Real.rpow_le_rpow_of_nonpos hM hM_lt_m1.le (by linarith)
        calc
          M ^ (2 * α) * ∑ i ∈ gtSet, ((i : ℝ) + 1) ^ (-2 * α)
            ≤ M ^ (2 * α) * ((2 * α - 1)⁻¹ * M ^ (1 - 2 * α)) :=
              mul_le_mul_of_nonneg_left hsum_gt (Real.rpow_nonneg hM.le _)
          _ = (2 * α - 1)⁻¹ * (M ^ (2 * α) * M ^ (1 - 2 * α)) := by ring
          _ = (2 * α - 1)⁻¹ * M := by
              rw [← Real.rpow_add hM, show 2 * α + (1 - 2 * α) = (1 : ℝ) by ring, Real.rpow_one]
      have hfrac : M + (2 * α - 1)⁻¹ * M = M * (2 * α / (2 * α - 1)) := by
        have : 2 * α - 1 ≠ 0 := by linarith
        field_simp
        ring
      calc
        ∑ i ∈ tail, Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1)
          ≤ M ^ (2 * α) * ∑ i ∈ tail, ((i : ℝ) + 1) ^ (-2 * α) := hsum_step
        _ = M ^ (2 * α) * ∑ i ∈ eqSet, ((i : ℝ) + 1) ^ (-2 * α) +
              M ^ (2 * α) * ∑ i ∈ gtSet, ((i : ℝ) + 1) ^ (-2 * α) := by
              rw [htail_split, mul_add]
        _ ≤ M + (2 * α - 1)⁻¹ * M := add_le_add heq_le hgt_le
        _ = M * (2 * α / (2 * α - 1)) := hfrac
  linarith

private lemma poly_balance_rate_eq {n : ℕ} (hn : 0 < n) {α snr L : ℝ} (hα : 1 < 2 * α)
    (hsnr : 0 < snr) (hL : 0 < L) :
    let M := ((n : ℝ) * snr ^ 2 / (α * L)) ^ (1 / (1 + 2 * α))
    (M * (α * L)) / (n : ℝ) =
      kernelSmoothConst α snr * (L / (n : ℝ)) ^ (2 * α / (1 + 2 * α)) := by
  intro M
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := by linarith
  have h12α_pos : 0 < 1 + 2 * α := by linarith
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  have hlhs_nonneg : 0 ≤ (M * (α * L)) / (n : ℝ) := by positivity
  have hrhs_nonneg : 0 ≤ kernelSmoothConst α snr * (L / (n : ℝ)) ^ (2 * α / (1 + 2 * α)) := by
    rw [kernelSmoothConst_apply]
    positivity
  apply Real.rpow_left_injOn h12α_pos.ne' hlhs_nonneg hrhs_nonneg
  have hM_pow : M ^ (1 + 2 * α) = (n : ℝ) * snr ^ 2 / (α * L) := by
    rw [show M = ((n : ℝ) * snr ^ 2 / (α * L)) ^ (1 / (1 + 2 * α)) from rfl,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel h12α_pos.ne', Real.rpow_one]
  have hlhs :
      ((M * (α * L)) / (n : ℝ)) ^ (1 + 2 * α) =
        α ^ (2 * α) * snr ^ 2 * (L / (n : ℝ)) ^ (2 * α) := by
    rw [Real.div_rpow (by positivity) hn_pos.le, Real.mul_rpow hM_pos.le (by positivity),
      hM_pow, show (1 : ℝ) + 2 * α = 1 + 2 * α from rfl,
      Real.rpow_add (by positivity : 0 < α * L) 1 (2 * α), Real.rpow_one,
      Real.rpow_add hn_pos 1 (2 * α), Real.rpow_one, Real.mul_rpow hα_pos.le hL.le,
      Real.div_rpow hL.le hn_pos.le]
    have hαL_ne : α * L ≠ 0 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  have hrhs :
      (kernelSmoothConst α snr * (L / (n : ℝ)) ^ (2 * α / (1 + 2 * α))) ^ (1 + 2 * α) =
        α ^ (2 * α) * snr ^ 2 * (L / (n : ℝ)) ^ (2 * α) := by
    rw [kernelSmoothConst_apply, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hα_pos.le, ← Real.rpow_mul hsnr.le,
      ← Real.rpow_mul (by positivity : 0 ≤ L / (n : ℝ)),
      div_mul_cancel₀ _ h12α_pos.ne', div_mul_cancel₀ _ h12α_pos.ne', Real.rpow_two]
  exact hlhs.trans hrhs.symm

/-- Explicit-constant polynomial eigenvalue decay rate for kernel `MDL-COMP` when `1 < 2 * α` and
`0 < C₀`. -/
theorem kernelMDLComp_le_of_poly_decay {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ} (hn : 0 < n)
    (pts : Fin n → X) (fstar : H) {σSq α C₀ : ℝ} (hσ : 0 < σSq) (hα : 1 < 2 * α)
    (hC₀ : 0 < C₀) (hsnr : Real.exp 1 < kernelSNR fstar σSq)
    (hdecay : ∀ i : Fin n,
      (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
        C₀ * (n : ℝ) * ((i : ℝ) + 1) ^ (-2 * α)) :
    let snr := kernelSNR fstar σSq
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      polyKernelPrefactor α C₀ * kernelSmoothConst α snr *
        (Real.log ((n : ℝ) * snr ^ 2) / (n : ℝ)) ^ (2 * α / (1 + 2 * α)) := by
  intro snr
  set hK := RKHS.sampleGramMatrix_posSemidef H pts
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsnr_pos : 0 < snr := lt_trans (Real.exp_pos 1) hsnr
  set L := Real.log ((n : ℝ) * snr ^ 2)
  have hL2 : 2 < L := two_lt_log_mul_snr_sq hn hsnr
  have hL_pos : 0 < L := by linarith
  have hα_pos : 0 < α := by linarith
  have h12α_pos : 0 < 1 + 2 * α := by linarith
  set M := ((n : ℝ) * snr ^ 2 / (α * L)) ^ (1 / (1 + 2 * α))
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  set lam := C₀ * (n : ℝ) * M ^ (-2 * α)
  have hlam_pos : 0 < lam := by positivity
  have hstep₁ := kernelMDLComp_le_at_lam pts fstar hσ hlam_pos
  have hlog_dom :
      ∑ i : Fin n, Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1) ≤
        ∑ i : Fin n, Real.log ((M / ((i : ℝ) + 1)) ^ (2 * α) + 1) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hρ_nonneg : 0 ≤ hK.isHermitian.nthEigenvalue i.val := hK.nthEigenvalue_nonneg i.val
    have hpos_i : 0 < (i : ℝ) + 1 := by positivity
    have hdiv_le : hK.isHermitian.nthEigenvalue i.val / lam ≤ (M / ((i : ℝ) + 1)) ^ (2 * α) := by
      calc
        hK.isHermitian.nthEigenvalue i.val / lam
          ≤ (C₀ * (n : ℝ) * ((i : ℝ) + 1) ^ (-2 * α)) / (C₀ * (n : ℝ) * M ^ (-2 * α)) :=
              div_le_div_of_nonneg_right (hdecay i) hlam_pos.le
        _ = ((i : ℝ) + 1) ^ (-2 * α) / M ^ (-2 * α) := by
              have hCn : C₀ * (n : ℝ) ≠ 0 := by positivity
              field_simp
        _ = (M / ((i : ℝ) + 1)) ^ (2 * α) := by
              rw [Real.div_rpow hM_pos.le hpos_i.le, neg_mul, Real.rpow_neg hpos_i.le,
                Real.rpow_neg hM_pos.le, inv_div_inv]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlogM_le : max (Real.log M) 0 ≤ L / (1 + 2 * α) := by
    refine max_le ?_ (by positivity)
    have hαL_gt1 : 1 < α * L := by nlinarith
    have hquot_lt : (n : ℝ) * snr ^ 2 / (α * L) < (n : ℝ) * snr ^ 2 :=
      div_lt_self (by positivity) hαL_gt1
    have hlog_lt : Real.log ((n : ℝ) * snr ^ 2 / (α * L)) ≤ L :=
      (Real.log_lt_log (by positivity) hquot_lt).le
    rw [show M = ((n : ℝ) * snr ^ 2 / (α * L)) ^ (1 / (1 + 2 * α)) from rfl,
      Real.log_rpow (by positivity)]
    have : 1 / (1 + 2 * α) * Real.log ((n : ℝ) * snr ^ 2 / (α * L)) ≤ 1 / (1 + 2 * α) * L :=
      mul_le_mul_of_nonneg_left hlog_lt (by positivity)
    linarith [show 1 / (1 + 2 * α) * L = L / (1 + 2 * α) by ring]
  have hfactor_le :
      1 + 2 * α / (2 * α - 1) + 2 * α * max (Real.log M) 0 ≤
        (2 + (2 * α - 1)⁻¹) * (α * L) := by
    have h1 : 1 ≤ α * L := by nlinarith
    have h2 : 2 * α / (2 * α - 1) ≤ (2 * α - 1)⁻¹ * (α * L) := by
      have hnonneg : 0 ≤ α * (2 * α - 1)⁻¹ := mul_nonneg hα_pos.le (inv_nonneg.mpr (by linarith))
      calc
        2 * α / (2 * α - 1) = 2 * (α * (2 * α - 1)⁻¹) := by ring
        _ ≤ L * (α * (2 * α - 1)⁻¹) := mul_le_mul_of_nonneg_right hL2.le hnonneg
        _ = (2 * α - 1)⁻¹ * (α * L) := by ring
    have h3 : 2 * α * max (Real.log M) 0 ≤ α * L := by
      calc
        2 * α * max (Real.log M) 0 ≤ 2 * α * (L / (1 + 2 * α)) :=
            mul_le_mul_of_nonneg_left hlogM_le (by positivity)
        _ = (2 / (1 + 2 * α)) * (α * L) := by ring
        _ ≤ 1 * (α * L) := by
            gcongr
            exact div_le_one_of_le₀ (by linarith) h12α_pos.le
        _ = α * L := one_mul _
    linarith
  set R := kernelSmoothConst α snr * (L / (n : ℝ)) ^ (2 * α / (1 + 2 * α))
  have hR_eq : (M * (α * L)) / (n : ℝ) = R := poly_balance_rate_eq hn hα hsnr_pos hL_pos
  have hsig_eq : (lam / (2 * (n : ℝ))) * (snr ^ 2) = (C₀ / 2) * R := by
    have hM_pow : M * M ^ (2 * α) = (n : ℝ) * snr ^ 2 / (α * L) := by
      calc
        M * M ^ (2 * α) = M ^ (1 + 2 * α) := by
          rw [Real.rpow_add hM_pos 1 (2 * α), Real.rpow_one]
        _ = (n : ℝ) * snr ^ 2 / (α * L) := by
          rw [show M = ((n : ℝ) * snr ^ 2 / (α * L)) ^ (1 / (1 + 2 * α)) from rfl,
            ← Real.rpow_mul (by positivity), one_div_mul_cancel h12α_pos.ne', Real.rpow_one]
    have hM_inv : M ^ (-2 * α) * snr ^ 2 = (M * (α * L)) / (n : ℝ) := by
      rw [neg_mul, Real.rpow_neg hM_pos.le]
      have hM2_ne : M ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
      have hαL_ne : α * L ≠ 0 := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hprod : M * M ^ (2 * α) * (α * L) = (n : ℝ) * snr ^ 2 :=
        ((div_eq_iff hαL_ne).mp hM_pow.symm).symm
      rw [inv_mul_eq_div, div_eq_div_iff hM2_ne hn_ne]
      linear_combination -hprod
    calc
      (lam / (2 * (n : ℝ))) * (snr ^ 2)
        = (C₀ / 2) * (M ^ (-2 * α) * snr ^ 2) := by
            simp only [lam]
            have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
            field_simp
      _ = (C₀ / 2) * R := by rw [hM_inv, hR_eq]
  have hlog_bound :
      (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1) ≤
        ((2 + (2 * α - 1)⁻¹) / 2) * R := by
    have hpoly := sum_poly_log_le n hα hM_pos
    have hcomb :
        ∑ i : Fin n, Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1) ≤
          M * ((2 + (2 * α - 1)⁻¹) * (α * L)) :=
      le_trans hlog_dom (le_trans hpoly (mul_le_mul_of_nonneg_left hfactor_le hM_pos.le))
    calc
      (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1)
        ≤ (2 * (n : ℝ))⁻¹ * (M * ((2 + (2 * α - 1)⁻¹) * (α * L))) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = ((2 + (2 * α - 1)⁻¹) / 2) * ((M * (α * L)) / (n : ℝ)) := by ring
      _ = ((2 + (2 * α - 1)⁻¹) / 2) * R := by rw [hR_eq]
  have htot :
      (C₀ / 2) * R + ((2 + (2 * α - 1)⁻¹) / 2) * R = polyKernelPrefactor α C₀ * R := by
    rw [polyKernelPrefactor_apply]
    ring
  calc
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq
      ≤ (lam / (2 * (n : ℝ))) * (snr ^ 2) +
          (2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
            Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1) := hstep₁
    _ ≤ (C₀ / 2) * R + ((2 + (2 * α - 1)⁻¹) / 2) * R := by
          rw [hsig_eq]; exact add_le_add le_rfl hlog_bound
    _ = polyKernelPrefactor α C₀ * kernelSmoothConst α snr *
          (L / (n : ℝ)) ^ (2 * α / (1 + 2 * α)) := by
          rw [htot, mul_assoc]

/-- Unit-diagonal polynomial eigenvalue decay bound for kernel `MDL-COMP` when
`\mathcal{K}(x, x) = 1` and `1 < 2 * α` (deriving `0 < C₀` automatically from the trace
identity). -/
theorem kernelMDLComp_le_of_unit_diag_poly_decay {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ} (hn : 0 < n)
    (pts : Fin n → X) (fstar : H) {σSq α C₀ : ℝ} (hσ : 0 < σSq)
    (hdiag : ∀ x : X, RKHS.kernel H x x 1 = 1) (hα : 1 < 2 * α)
    (hsnr : Real.exp 1 < kernelSNR fstar σSq)
    (hdecay : ∀ i : Fin n,
      (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
        C₀ * (n : ℝ) * ((i : ℝ) + 1) ^ (-2 * α)) :
    let snr := kernelSNR fstar σSq
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      polyKernelPrefactor α C₀ * kernelSmoothConst α snr *
        (Real.log ((n : ℝ) * snr ^ 2) / (n : ℝ)) ^ (2 * α / (1 + 2 * α)) := by
  have hC₀ : 0 < C₀ := by
    have h1 := one_le_sampleGramMatrix_nthEigenvalue_zero hn pts hdiag
    have h0 := hdecay ⟨0, hn⟩
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    by_contra hle
    push Not at hle
    have : C₀ * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hn_pos.le
    linarith
  exact kernelMDLComp_le_of_poly_decay hn pts fstar hσ hα hC₀ hsnr hdecay

/-- Sobolev-kernel specialization (`\alpha = \omega / d`, `\omega > d / 2`) of the smooth-kernel
`MDL-COMP` bound with rate `(\log(n \mathrm{SNR}^2) / n)^{2 \omega / (2 \omega + d)}`. -/
theorem kernelMDLComp_le_of_sobolev_decay {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ} (hn : 0 < n)
    (pts : Fin n → X) (fstar : H) {σSq d ω C₀ : ℝ} (hσ : 0 < σSq)
    (hdiag : ∀ x : X, RKHS.kernel H x x 1 = 1) (hd : 0 < d) (hω : d / 2 < ω)
    (hsnr : Real.exp 1 < kernelSNR fstar σSq)
    (hdecay : ∀ i : Fin n,
      (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
        C₀ * (n : ℝ) * ((i : ℝ) + 1) ^ (-(2 * ω / d))) :
    let snr := kernelSNR fstar σSq
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      polyKernelPrefactor (ω / d) C₀ * kernelSmoothConst (ω / d) snr *
        (Real.log ((n : ℝ) * snr ^ 2) / (n : ℝ)) ^ ((2 * ω) / (2 * ω + d)) := by
  have hα : 1 < 2 * (ω / d) := by
    rw [show 2 * (ω / d) = (2 * ω) / d by ring, one_lt_div hd]
    linarith
  have hdecay' : ∀ i : Fin n,
      (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
        C₀ * (n : ℝ) * ((i : ℝ) + 1) ^ (-2 * (ω / d)) := by
    intro i
    simpa [show -2 * (ω / d) = -(2 * ω / d) by ring] using hdecay i
  have hexp : 2 * (ω / d) / (1 + 2 * (ω / d)) = (2 * ω) / (2 * ω + d) := by
    rw [← mul_div_mul_right (2 * (ω / d)) (1 + 2 * (ω / d)) hd.ne']
    have h1 : 2 * (ω / d) * d = 2 * ω := by
      rw [mul_assoc, div_mul_cancel₀ _ hd.ne']
    have h2 : (1 + 2 * (ω / d)) * d = 2 * ω + d := by
      rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd.ne', add_comm]
    rw [h1, h2]
  simpa only [hexp] using
    kernelMDLComp_le_of_unit_diag_poly_decay hn pts fstar hσ hdiag hα hsnr hdecay'

/-- Neural tangent kernel and deep random feature specialization (`\alpha = (d + a) / 2`,
`d + a > 1`) of the smooth-kernel `MDL-COMP` bound with rate
`(\log(n \mathrm{SNR}^2) / n)^{(d + a) / (d + a + 1)}`. -/
theorem kernelMDLComp_le_of_ntk_decay {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ} (hn : 0 < n)
    (pts : Fin n → X) (fstar : H) {σSq d a C₀ : ℝ} (hσ : 0 < σSq)
    (hdiag : ∀ x : X, RKHS.kernel H x x 1 = 1) (hda : 1 < d + a)
    (hsnr : Real.exp 1 < kernelSNR fstar σSq)
    (hdecay : ∀ i : Fin n,
      (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
        C₀ * (n : ℝ) * ((i : ℝ) + 1) ^ (-(d + a))) :
    let snr := kernelSNR fstar σSq
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      polyKernelPrefactor ((d + a) / 2) C₀ * kernelSmoothConst ((d + a) / 2) snr *
        (Real.log ((n : ℝ) * snr ^ 2) / (n : ℝ)) ^ ((d + a) / (d + a + 1)) := by
  have hα : 1 < 2 * ((d + a) / 2) := by linarith
  have hdecay' : ∀ i : Fin n,
      (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
        C₀ * (n : ℝ) * ((i : ℝ) + 1) ^ (-2 * ((d + a) / 2)) := by
    intro i
    simpa [show -2 * ((d + a) / 2) = -(d + a) by ring] using hdecay i
  have hexp : 2 * ((d + a) / 2) / (1 + 2 * ((d + a) / 2)) = (d + a) / (d + a + 1) := by
    have : d + a + 1 ≠ 0 := by linarith
    field_simp
    ring
  simpa only [hexp] using
    kernelMDLComp_le_of_unit_diag_poly_decay hn pts fstar hσ hdiag hα hsnr hdecay'

end PolynomialDecay

/-! ### 3. Exponential and Stretched-Exponential Eigenvalue Decay -/

section ExponentialDecay

private lemma sum_range_pow_le_inv_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := by linarith
  have hprod : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) ≤ 1 := by
    have hgeom : (∑ k ∈ Finset.range N, r ^ k) * (r - 1) = r ^ N - 1 := geom_sum_mul r N
    have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
    linarith
  have h := (le_inv_mul_iff₀' h1r).mpr hprod
  rwa [mul_one] at h

/-- Explicit-constant `MDL-COMP` bound `O(d \log^2(n d \mathrm{SNR}^2) / n)` under exponential
eigenvalue decay `\rho_i \le C_0 n \exp(-(i + 1) / d)` (`1 \le d`, `0 < C_0`). -/
theorem kernelMDLComp_le_of_exp_linear_decay {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ} (hn : 0 < n)
    (pts : Fin n → X) (fstar : H) {σSq d C₀ : ℝ} (hσ : 0 < σSq) (hd : 1 ≤ d)
    (hC₀ : 0 < C₀) (hsnr : Real.exp 1 < kernelSNR fstar σSq)
    (hdecay : ∀ i : Fin n,
      (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
        C₀ * (n : ℝ) * Real.exp (-(((i : ℝ) + 1) / d))) :
    let snr := kernelSNR fstar σSq
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      expLinearKernelPrefactor C₀ * d * (Real.log ((n : ℝ) * d * snr ^ 2)) ^ 2 / (n : ℝ) := by
  classical
  intro snr
  set hK := RKHS.sampleGramMatrix_posSemidef H pts
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hsnr_pos : 0 < snr := lt_trans (Real.exp_pos 1) hsnr
  set L := Real.log ((n : ℝ) * d * snr ^ 2)
  have hL2 : 2 < L := by
    have hbase := two_lt_log_mul_snr_sq hn hsnr
    have hle_arg : (n : ℝ) * snr ^ 2 ≤ (n : ℝ) * d * snr ^ 2 := by
      have : (n : ℝ) * snr ^ 2 * 1 ≤ (n : ℝ) * snr ^ 2 * d :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      linarith
    exact lt_of_lt_of_le hbase (Real.log_le_log (by positivity) hle_arg)
  have hL_pos : 0 < L := by linarith
  have hL_sq : 4 ≤ L ^ 2 := by nlinarith
  set lam := C₀ * (n : ℝ) * Real.exp (-L)
  have hlam_pos : 0 < lam := by positivity
  have hstep₁ := kernelMDLComp_le_at_lam pts fstar hσ hlam_pos
  have hsig_le : (lam / (2 * (n : ℝ))) * (snr ^ 2) ≤ (C₀ / 8) * d * L ^ 2 / (n : ℝ) := by
    have hexp_negL : Real.exp (-L) = ((n : ℝ) * d * snr ^ 2)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
    have hsig_eq : (lam / (2 * (n : ℝ))) * (snr ^ 2) = C₀ / (2 * (n : ℝ) * d) := by
      simp only [lam, hexp_negL]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have hsnr_ne : snr ≠ 0 := hsnr_pos.ne'
      field_simp
    have hd_sq : 1 ≤ d ^ 2 := by nlinarith
    have h4 : 4 ≤ d ^ 2 * L ^ 2 := by
      simpa only [one_mul] using mul_le_mul hd_sq hL_sq (by norm_num) (by positivity)
    rw [hsig_eq, div_le_div_iff₀ (by positivity) hn_pos]
    calc
      C₀ * (n : ℝ) = (C₀ * (n : ℝ) / 4) * 4 := by ring
      _ ≤ (C₀ * (n : ℝ) / 4) * (d ^ 2 * L ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = C₀ / 8 * d * L ^ 2 * (2 * (n : ℝ) * d) := by ring
  have hdom :
      ∑ i : Fin n, Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1) ≤
        ∑ i : Fin n, Real.log (Real.exp (L - ((i : ℝ) + 1) / d) + 1) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hρ_nonneg : 0 ≤ hK.isHermitian.nthEigenvalue i.val := hK.nthEigenvalue_nonneg i.val
    have hdiv :
        hK.isHermitian.nthEigenvalue i.val / lam ≤ Real.exp (L - ((i : ℝ) + 1) / d) := by
      calc
        hK.isHermitian.nthEigenvalue i.val / lam
          ≤ (C₀ * (n : ℝ) * Real.exp (-(((i : ℝ) + 1) / d))) / (C₀ * (n : ℝ) * Real.exp (-L)) :=
              div_le_div_of_nonneg_right (hdecay i) hlam_pos.le
        _ = Real.exp (-(((i : ℝ) + 1) / d)) / Real.exp (-L) := by
              have hCn : C₀ * (n : ℝ) ≠ 0 := by positivity
              field_simp
        _ = Real.exp (L - ((i : ℝ) + 1) / d) := by
              rw [← Real.exp_sub]
              congr 1
              ring
    exact Real.log_le_log (by positivity) (by linarith)
  let head := Finset.univ.filter fun i : Fin n ↦ (i : ℝ) + 1 ≤ d * L
  let tail := Finset.univ.filter fun i : Fin n ↦ ¬ ((i : ℝ) + 1 ≤ d * L)
  have hsplit :
      ∑ i : Fin n, Real.log (Real.exp (L - ((i : ℝ) + 1) / d) + 1) =
        (∑ i ∈ head, Real.log (Real.exp (L - ((i : ℝ) + 1) / d) + 1)) +
          ∑ i ∈ tail, Real.log (Real.exp (L - ((i : ℝ) + 1) / d) + 1) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hhead_le :
      ∑ i ∈ head, Real.log (Real.exp (L - ((i : ℝ) + 1) / d) + 1) ≤ (3 / 2) * d * L ^ 2 := by
    have hterm : ∀ i ∈ head, Real.log (Real.exp (L - ((i : ℝ) + 1) / d) + 1) ≤ (3 / 2) * L := by
      intro i _
      have hsub_le : L - ((i : ℝ) + 1) / d ≤ L := by
        have : 0 ≤ ((i : ℝ) + 1) / d := by positivity
        linarith
      have hexp_le : Real.exp (L - ((i : ℝ) + 1) / d) ≤ Real.exp L := Real.exp_le_exp.mpr hsub_le
      have hexp1 : 1 ≤ Real.exp L := Real.one_le_exp hL_pos.le
      calc
        Real.log (Real.exp (L - ((i : ℝ) + 1) / d) + 1)
          ≤ Real.log (Real.exp L + 1) := Real.log_le_log (by positivity) (by linarith)
        _ ≤ 1 + Real.log (Real.exp L) := log_add_one_le_one_add_log_of_one_le hexp1
        _ = 1 + L := by rw [Real.log_exp]
        _ ≤ (3 / 2) * L := by linarith
    calc
      ∑ i ∈ head, Real.log (Real.exp (L - ((i : ℝ) + 1) / d) + 1)
        ≤ ∑ _i ∈ head, ((3 / 2) * L) := Finset.sum_le_sum hterm
      _ = (head.card : ℝ) * ((3 / 2) * L) := by simp
      _ ≤ (d * L) * ((3 / 2) * L) :=
          mul_le_mul_of_nonneg_right (card_filter_add_one_le n (by positivity)) (by positivity)
      _ = (3 / 2) * d * L ^ 2 := by ring
  have htail_le :
      ∑ i ∈ tail, Real.log (Real.exp (L - ((i : ℝ) + 1) / d) + 1) ≤ (1 / 2) * d * L ^ 2 := by
    let m := ⌊d * L⌋₊
    have hdL_lt : d * L < (m : ℝ) + 1 := Nat.lt_floor_add_one (d * L)
    let r := Real.exp (-(1 / d))
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    let shift : Fin n → ℕ := fun i ↦ i.val - m
    have hm_le_of_tail : ∀ i ∈ tail, m ≤ i.val := by
      intro i hi
      have hgt : d * L < (i : ℝ) + 1 := not_le.mp (Finset.mem_filter.mp hi).2
      by_contra hlt
      push Not at hlt
      have hle_m : (i.val + 1 : ℕ) ≤ m := hlt
      have hle_R : (i : ℝ) + 1 ≤ d * L :=
        le_trans (by exact_mod_cast hle_m) (Nat.floor_le (by positivity))
      linarith
    have hinj : Set.InjOn shift tail := by
      intro a ha b hb hab
      dsimp only [shift] at hab
      have hma := hm_le_of_tail a ha
      have hmb := hm_le_of_tail b hb
      exact Fin.ext (by omega)
    have himg_sub : tail.image shift ⊆ Finset.range n := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
    have hterm_tail : ∀ i ∈ tail,
        Real.log (Real.exp (L - ((i : ℝ) + 1) / d) + 1) ≤ r ^ (shift i) := by
      intro i hi
      have hmi : m ≤ i.val := hm_le_of_tail i hi
      have hval_eq : (i : ℝ) = (m : ℝ) + (shift i : ℝ) := by
        have hnat : i.val = m + shift i := (Nat.add_sub_of_le hmi).symm
        exact_mod_cast hnat
      have hexp_arg : L - ((i : ℝ) + 1) / d ≤ -(shift i : ℝ) * (1 / d) := by
        rw [hval_eq]
        have hnum : d * L ≤ (m : ℝ) + 1 := hdL_lt.le
        have : d * L - ((m : ℝ) + (shift i : ℝ) + 1) ≤ -(shift i : ℝ) := by linarith
        have hdiv_step := div_le_div_of_nonneg_right this hd_pos.le
        have hlhs_eq : (d * L - ((m : ℝ) + (shift i : ℝ) + 1)) / d =
            L - ((m : ℝ) + (shift i : ℝ) + 1) / d := by
          have hd_ne : d ≠ 0 := hd_pos.ne'
          field_simp
        linarith [show -(shift i : ℝ) / d = -(shift i : ℝ) * (1 / d) by ring]
      calc
        Real.log (Real.exp (L - ((i : ℝ) + 1) / d) + 1)
          ≤ Real.exp (L - ((i : ℝ) + 1) / d) := log_add_one_le_self (Real.exp_pos _).le
        _ ≤ Real.exp (-(shift i : ℝ) * (1 / d)) := Real.exp_le_exp.mpr hexp_arg
        _ = r ^ (shift i) := by
            simp only [r, ← Real.exp_nat_mul]
            congr 1
            ring
    have hinv_r : (1 - r)⁻¹ ≤ d + 1 := by
      have hexp_ge : 1 / d + 1 ≤ Real.exp (1 / d) := Real.add_one_le_exp (1 / d)
      have hr_le : r ≤ d / (d + 1) := by
        rw [show r = (Real.exp (1 / d))⁻¹ by simp [r, Real.exp_neg]]
        have h1 : (Real.exp (1 / d))⁻¹ ≤ (1 / d + 1)⁻¹ :=
          (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp_ge
        have h2 : (1 / d + 1)⁻¹ = d / (d + 1) := by
          have hd_ne : d ≠ 0 := hd_pos.ne'
          field_simp
          ring
        linarith
      have h1mr : 1 / (d + 1) ≤ 1 - r := by
        have : 1 - d / (d + 1) = 1 / (d + 1) := by
          have : d + 1 ≠ 0 := by positivity
          field_simp
          ring
        linarith
      have hinv := (inv_le_inv₀ (by linarith : 0 < 1 - r) (by positivity)).mpr h1mr
      simpa using hinv
    calc
      ∑ i ∈ tail, Real.log (Real.exp (L - ((i : ℝ) + 1) / d) + 1)
        ≤ ∑ i ∈ tail, r ^ (shift i) := Finset.sum_le_sum hterm_tail
      _ = ∑ k ∈ tail.image shift, r ^ k := (Finset.sum_image hinj).symm
      _ ≤ ∑ k ∈ Finset.range n, r ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun k _ _ ↦ pow_nonneg hr0 k
      _ ≤ (1 - r)⁻¹ := sum_range_pow_le_inv_sub hr0 hr1 n
      _ ≤ d + 1 := hinv_r
      _ ≤ 2 * d := by linarith
      _ = (1 / 2) * d * 4 := by ring
      _ ≤ (1 / 2) * d * L ^ 2 := mul_le_mul_of_nonneg_left hL_sq (by positivity)
  have hlog_sum :
      ∑ i : Fin n, Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1) ≤ 2 * d * L ^ 2 :=
    by linarith
  have hlog_scaled :
      (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1) ≤
        d * L ^ 2 / (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_sum (by positivity : 0 ≤ (2 * (n : ℝ))⁻¹)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hsimpl : (2 * (n : ℝ))⁻¹ * (2 * d * L ^ 2) = d * L ^ 2 / (n : ℝ) := by field_simp
    linarith
  rw [expLinearKernelPrefactor_apply]
  have hcombine :
      (C₀ / 8) * d * L ^ 2 / (n : ℝ) + d * L ^ 2 / (n : ℝ) =
        (C₀ / 8 + 1) * d * L ^ 2 / (n : ℝ) := by ring
  linarith

/-- Unit-diagonal exponential eigenvalue decay bound `\rho_i \le C_0 n \exp(-(i + 1) / d)` for
kernel `MDL-COMP` when `\mathcal{K}(x, x) = 1` and `1 \le d`. -/
theorem kernelMDLComp_le_of_unit_diag_exp_linear_decay {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ} (hn : 0 < n)
    (pts : Fin n → X) (fstar : H) {σSq d C₀ : ℝ} (hσ : 0 < σSq)
    (hdiag : ∀ x : X, RKHS.kernel H x x 1 = 1) (hd : 1 ≤ d)
    (hsnr : Real.exp 1 < kernelSNR fstar σSq)
    (hdecay : ∀ i : Fin n,
      (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
        C₀ * (n : ℝ) * Real.exp (-(((i : ℝ) + 1) / d))) :
    let snr := kernelSNR fstar σSq
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      expLinearKernelPrefactor C₀ * d * (Real.log ((n : ℝ) * d * snr ^ 2)) ^ 2 / (n : ℝ) := by
  have hC₀ : 0 < C₀ := by
    have h1 := one_le_sampleGramMatrix_nthEigenvalue_zero hn pts hdiag
    have h0 := hdecay ⟨0, hn⟩
    simp only [Nat.cast_zero, zero_add] at h0
    have hpos_factor : 0 < (n : ℝ) * Real.exp (-(1 / d)) :=
      mul_pos (Nat.cast_pos.mpr hn) (Real.exp_pos _)
    by_contra hle
    push Not at hle
    have : C₀ * (n : ℝ) * Real.exp (-(1 / d)) ≤ 0 := by
      have : C₀ * ((n : ℝ) * Real.exp (-(1 / d))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hpos_factor.le
      linarith
    linarith
  exact kernelMDLComp_le_of_exp_linear_decay hn pts fstar hσ hd hC₀ hsnr hdecay

/-- Explicit-constant `MDL-COMP` bound `O((\log(n \mathrm{SNR}^2))^{d + 1} / n)` under
stretched-exponential eigenvalue decay `\rho_i \le C_0 n \exp(-(i + 1)^{1 / d})` for all `1 \le d`
and `0 < C_0`. -/
theorem kernelMDLComp_le_of_stretched_exp_decay {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n d : ℕ} (hn : 0 < n)
    (hd : 1 ≤ d) (pts : Fin n → X) (fstar : H) {σSq C₀ : ℝ} (hσ : 0 < σSq) (hC₀ : 0 < C₀)
    (hsnr : Real.exp 1 < kernelSNR fstar σSq)
    (hdecay : ∀ i : Fin n,
      (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
        C₀ * (n : ℝ) * Real.exp (-(((i : ℝ) + 1) ^ (1 / (d : ℝ))))) :
    let snr := kernelSNR fstar σSq
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      stretchedExpKernelPrefactor d C₀ *
        (Real.log ((n : ℝ) * snr ^ 2)) ^ (d + 1) / (n : ℝ) := by
  classical
  intro snr
  set hK := RKHS.sampleGramMatrix_posSemidef H pts
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsnr_pos : 0 < snr := lt_trans (Real.exp_pos 1) hsnr
  set L := Real.log ((n : ℝ) * snr ^ 2)
  have hL2 : 2 < L := two_lt_log_mul_snr_sq hn hsnr
  have hL_pos : 0 < L := by linarith
  set lam := C₀ * (n : ℝ) * Real.exp (-L)
  have hlam_pos : 0 < lam := by positivity
  have hstep₁ := kernelMDLComp_le_at_lam pts fstar hσ hlam_pos
  have h2pow_le : (2 : ℝ) ^ (d + 1) ≤ L ^ (d + 1) :=
    pow_le_pow_left₀ (by positivity) hL2.le (d + 1)
  have h4_le_Lpow : 4 ≤ L ^ (d + 1) := by
    have h4_le_2 : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (d + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢
      exact this
    linarith
  have hsig_le : (lam / (2 * (n : ℝ))) * (snr ^ 2) ≤ (C₀ / 8) * L ^ (d + 1) / (n : ℝ) := by
    have hexp_negL : Real.exp (-L) = ((n : ℝ) * snr ^ 2)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
    have hsig_eq : (lam / (2 * (n : ℝ))) * (snr ^ 2) = C₀ / (2 * (n : ℝ)) := by
      simp only [lam, hexp_negL]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hsnr_ne : snr ≠ 0 := hsnr_pos.ne'
      field_simp
    rw [hsig_eq, div_le_div_iff₀ (by positivity) hn_pos]
    calc
      C₀ * (n : ℝ) = (C₀ * (n : ℝ) / 4) * 4 := by ring
      _ ≤ (C₀ * (n : ℝ) / 4) * L ^ (d + 1) :=
          mul_le_mul_of_nonneg_left h4_le_Lpow (by positivity)
      _ = C₀ / 8 * L ^ (d + 1) * (2 * (n : ℝ)) := by ring
  have hdom :
      ∑ i : Fin n, Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1) ≤
        ∑ i : Fin n, Real.log (Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) + 1) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hρ_nonneg : 0 ≤ hK.isHermitian.nthEigenvalue i.val := hK.nthEigenvalue_nonneg i.val
    have hdiv :
        hK.isHermitian.nthEigenvalue i.val / lam ≤
          Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) := by
      calc
        hK.isHermitian.nthEigenvalue i.val / lam
          ≤ (C₀ * (n : ℝ) * Real.exp (-(((i : ℝ) + 1) ^ (1 / (d : ℝ))))) /
              (C₀ * (n : ℝ) * Real.exp (-L)) :=
              div_le_div_of_nonneg_right (hdecay i) hlam_pos.le
        _ = Real.exp (-(((i : ℝ) + 1) ^ (1 / (d : ℝ)))) / Real.exp (-L) := by
              have hCn : C₀ * (n : ℝ) ≠ 0 := by positivity
              field_simp
        _ = Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) := by
              rw [← Real.exp_sub]
              congr 1
              ring
    exact Real.log_le_log (by positivity) (by linarith)
  let near := Finset.univ.filter fun i : Fin n ↦ (i : ℝ) + 1 ≤ (2 * L) ^ d
  let far := Finset.univ.filter fun i : Fin n ↦ ¬ ((i : ℝ) + 1 ≤ (2 * L) ^ d)
  have hsplit :
      ∑ i : Fin n, Real.log (Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) + 1) =
        (∑ i ∈ near, Real.log (Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) + 1)) +
          ∑ i ∈ far, Real.log (Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) + 1) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hnear_le :
      ∑ i ∈ near, Real.log (Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) + 1) ≤
        ((3 / 2) * (2 : ℝ) ^ d) * L ^ (d + 1) := by
    have hterm : ∀ i ∈ near,
        Real.log (Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) + 1) ≤ (3 / 2) * L := by
      intro i _
      have hrpow_nonneg : 0 ≤ ((i : ℝ) + 1) ^ (1 / (d : ℝ)) :=
        Real.rpow_nonneg (by positivity) _
      have hexp_le : Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) ≤ Real.exp L :=
        Real.exp_le_exp.mpr (by linarith)
      calc
        Real.log (Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) + 1)
          ≤ Real.log (Real.exp L + 1) := Real.log_le_log (by positivity) (by linarith)
        _ ≤ 1 + Real.log (Real.exp L) :=
            log_add_one_le_one_add_log_of_one_le (Real.one_le_exp hL_pos.le)
        _ = 1 + L := by rw [Real.log_exp]
        _ ≤ (3 / 2) * L := by linarith
    calc
      ∑ i ∈ near, Real.log (Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) + 1)
        ≤ ∑ _i ∈ near, ((3 / 2) * L) := Finset.sum_le_sum hterm
      _ = (near.card : ℝ) * ((3 / 2) * L) := by simp
      _ ≤ (2 * L) ^ d * ((3 / 2) * L) :=
          mul_le_mul_of_nonneg_right (card_filter_add_one_le n (by positivity)) (by positivity)
      _ = ((3 / 2) * (2 : ℝ) ^ d) * L ^ (d + 1) := by rw [mul_pow, pow_succ]; ring
  have hfar_le :
      ∑ i ∈ far, Real.log (Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) + 1) ≤
        ((2 : ℝ) ^ d * ((2 * d).factorial : ℝ)) * L ^ (d + 1) := by
    let K_fact := (2 : ℝ) ^ (2 * d) * ((2 * d).factorial : ℝ)
    have hK_fact_pos : 0 < K_fact := by positivity
    have hterm_far : ∀ i ∈ far,
        Real.log (Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) + 1) ≤
          K_fact * ((i : ℝ) + 1) ^ (-2 : ℝ) := by
      intro i hi
      have hgt : (2 * L) ^ d < (i : ℝ) + 1 := not_le.mp (Finset.mem_filter.mp hi).2
      have hpos_i : 0 < (i : ℝ) + 1 := by positivity
      set u := ((i : ℝ) + 1) ^ (1 / (d : ℝ))
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hpos_i _
      have hu_pow : u ^ d = (i : ℝ) + 1 := by
        rw [← Real.rpow_natCast u d, show u = ((i : ℝ) + 1) ^ (1 / (d : ℝ)) from rfl,
          ← Real.rpow_mul hpos_i.le, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      have h2L_lt_u : 2 * L < u := by
        by_contra hle
        push Not at hle
        have : u ^ d ≤ (2 * L) ^ d := pow_le_pow_left₀ hu_pos.le hle d
        linarith
      have hu_half : u / 2 ≤ u - L := by linarith
      have hfact_le :
          ((u / 2) ^ (2 * d)) / ((2 * d).factorial : ℝ) ≤ Real.exp (u - L) :=
        le_trans (Real.pow_div_factorial_le_exp (u / 2) (by positivity) (2 * d))
          (Real.exp_le_exp.mpr hu_half)
      have hu2d : (u / 2) ^ (2 * d) / ((2 * d).factorial : ℝ) =
          ((i : ℝ) + 1) ^ 2 / K_fact := by
        rw [div_pow, show u ^ (2 * d) = (u ^ d) ^ 2 by rw [mul_comm, pow_mul], hu_pow, div_div]
      rw [hu2d] at hfact_le
      have hinv := (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hfact_le
      calc
        Real.log (Real.exp (L - u) + 1)
          ≤ Real.exp (L - u) := log_add_one_le_self (Real.exp_pos _).le
        _ = (Real.exp (u - L))⁻¹ := by
            rw [← Real.exp_neg, show -(u - L) = L - u by ring]
        _ ≤ (((i : ℝ) + 1) ^ 2 / K_fact)⁻¹ := hinv
        _ = K_fact * ((i : ℝ) + 1) ^ (-2 : ℝ) := by
            rw [inv_div, div_eq_mul_inv, Real.rpow_neg hpos_i.le, Real.rpow_two]
    have hsum_inv_sq : ∑ i : Fin n, ((i : ℝ) + 1) ^ (-2 : ℝ) ≤ 2 := by
      calc
        ∑ i : Fin n, ((i : ℝ) + 1) ^ (-2 : ℝ)
          ≤ 1 + ((2 : ℝ) - 1)⁻¹ := sum_fin_rpow_neg_le n (by norm_num : (1 : ℝ) < 2)
        _ = 2 := by norm_num
    have h2_eq : 2 * K_fact = ((2 : ℝ) ^ d * ((2 * d).factorial : ℝ)) * (2 : ℝ) ^ (d + 1) := by
      simp only [K_fact]
      have hpow : (2 : ℝ) * (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ (d + 1) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      calc
        2 * ((2 : ℝ) ^ (2 * d) * ((2 * d).factorial : ℝ))
          = ((2 : ℝ) * (2 : ℝ) ^ (2 * d)) * ((2 * d).factorial : ℝ) := by ring
        _ = ((2 : ℝ) ^ d * (2 : ℝ) ^ (d + 1)) * ((2 * d).factorial : ℝ) := by rw [hpow]
        _ = ((2 : ℝ) ^ d * ((2 * d).factorial : ℝ)) * (2 : ℝ) ^ (d + 1) := by ring
    calc
      ∑ i ∈ far, Real.log (Real.exp (L - ((i : ℝ) + 1) ^ (1 / (d : ℝ))) + 1)
        ≤ ∑ i ∈ far, K_fact * ((i : ℝ) + 1) ^ (-2 : ℝ) := Finset.sum_le_sum hterm_far
      _ ≤ ∑ i : Fin n, K_fact * ((i : ℝ) + 1) ^ (-2 : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ by positivity
      _ = K_fact * ∑ i : Fin n, ((i : ℝ) + 1) ^ (-2 : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ K_fact * 2 := mul_le_mul_of_nonneg_left hsum_inv_sq hK_fact_pos.le
      _ = ((2 : ℝ) ^ d * ((2 * d).factorial : ℝ)) * (2 : ℝ) ^ (d + 1) := by
            rw [mul_comm, h2_eq]
      _ ≤ ((2 : ℝ) ^ d * ((2 * d).factorial : ℝ)) * L ^ (d + 1) :=
            mul_le_mul_of_nonneg_left h2pow_le (by positivity)
  have hlog_sum :
      ∑ i : Fin n, Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1) ≤
        ((3 / 2) * (2 : ℝ) ^ d + (2 : ℝ) ^ d * ((2 * d).factorial : ℝ)) * L ^ (d + 1) := by
    linarith
  have hlog_scaled :
      (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1) ≤
        ((3 / 4) * (2 : ℝ) ^ d + (2 : ℝ) ^ d * ((2 * d).factorial : ℝ) / 2) *
          L ^ (d + 1) / (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_sum (by positivity : 0 ≤ (2 * (n : ℝ))⁻¹)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hsimpl :
        (2 * (n : ℝ))⁻¹ *
            (((3 / 2) * (2 : ℝ) ^ d + (2 : ℝ) ^ d * ((2 * d).factorial : ℝ)) * L ^ (d + 1)) =
          ((3 / 4) * (2 : ℝ) ^ d + (2 : ℝ) ^ d * ((2 * d).factorial : ℝ) / 2) *
            L ^ (d + 1) / (n : ℝ) := by
      field_simp
      ring
    linarith
  rw [stretchedExpKernelPrefactor_apply]
  have hcombine :
      (C₀ / 8) * L ^ (d + 1) / (n : ℝ) +
          ((3 / 4) * (2 : ℝ) ^ d + (2 : ℝ) ^ d * ((2 * d).factorial : ℝ) / 2) *
            L ^ (d + 1) / (n : ℝ) =
        (C₀ / 8 + (3 / 4) * (2 : ℝ) ^ d + (2 : ℝ) ^ d * ((2 * d).factorial : ℝ) / 2) *
          L ^ (d + 1) / (n : ℝ) := by ring
  linarith

/-- Unit-diagonal stretched-exponential eigenvalue decay bound
`\rho_i \le C_0 n \exp(-(i + 1)^{1 / d})` for kernel `MDL-COMP` when `\mathcal{K}(x, x) = 1`
and `1 \le d`, establishing the sharp `O((\log(n \mathrm{SNR}^2))^{d + 1} / n)` rate. -/
theorem kernelMDLComp_le_of_unit_diag_stretched_exp_decay {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n d : ℕ} (hn : 0 < n)
    (hd : 1 ≤ d) (pts : Fin n → X) (fstar : H) {σSq C₀ : ℝ} (hσ : 0 < σSq)
    (hdiag : ∀ x : X, RKHS.kernel H x x 1 = 1) (hsnr : Real.exp 1 < kernelSNR fstar σSq)
    (hdecay : ∀ i : Fin n,
      (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
        C₀ * (n : ℝ) * Real.exp (-(((i : ℝ) + 1) ^ (1 / (d : ℝ))))) :
    let snr := kernelSNR fstar σSq
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      stretchedExpKernelPrefactor d C₀ *
        (Real.log ((n : ℝ) * snr ^ 2)) ^ (d + 1) / (n : ℝ) := by
  have hC₀ : 0 < C₀ := by
    have h1 := one_le_sampleGramMatrix_nthEigenvalue_zero hn pts hdiag
    have h0 := hdecay ⟨0, hn⟩
    simp only [Nat.cast_zero, zero_add, Real.one_rpow] at h0
    have hpos_factor : 0 < (n : ℝ) * Real.exp (-1) :=
      mul_pos (Nat.cast_pos.mpr hn) (Real.exp_pos _)
    by_contra hle
    push Not at hle
    have : C₀ * (n : ℝ) * Real.exp (-1) ≤ 0 := by
      have : C₀ * ((n : ℝ) * Real.exp (-1)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hpos_factor.le
      linarith
    linarith
  exact kernelMDLComp_le_of_stretched_exp_decay hn hd pts fstar hσ hC₀ hsnr hdecay

/-- Univariate (`d = 1`) exponential decay specialization where stretched-exponential and linear
exponential decay coincide with rate `O(\log^2(n \mathrm{SNR}^2) / n)`. -/
theorem kernelMDLComp_le_of_unit_diag_exp_decay_dim_one {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ} (hn : 0 < n)
    (pts : Fin n → X) (fstar : H) {σSq C₀ : ℝ} (hσ : 0 < σSq)
    (hdiag : ∀ x : X, RKHS.kernel H x x 1 = 1) (hsnr : Real.exp 1 < kernelSNR fstar σSq)
    (hdecay : ∀ i : Fin n,
      (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
        C₀ * (n : ℝ) * Real.exp (-((i : ℝ) + 1))) :
    let snr := kernelSNR fstar σSq
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      stretchedExpKernelPrefactor 1 C₀ *
        (Real.log ((n : ℝ) * snr ^ 2)) ^ 2 / (n : ℝ) := by
  have hdecay' : ∀ i : Fin n,
      (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue i.val ≤
        C₀ * (n : ℝ) * Real.exp (-(((i : ℝ) + 1) ^ (1 / ((1 : ℕ) : ℝ)))) := by
    intro i
    simpa using hdecay i
  exact kernelMDLComp_le_of_unit_diag_stretched_exp_decay hn le_rfl pts fstar hσ hdiag hsnr hdecay'

end ExponentialDecay

end Papers.arxiv_2006_10189
