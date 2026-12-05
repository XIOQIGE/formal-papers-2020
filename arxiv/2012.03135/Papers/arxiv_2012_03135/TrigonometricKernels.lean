module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Noumi, Ayako Sano, "An infinite
   family of higher-order difference operators that commute with Ruijsenaars operators of type
   A", arXiv:2012.03135, https://arxiv.org/abs/2012.03135, DOI:
   https://doi.org/10.1007/s11005-021-01435-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03135.KajiharaEuler
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Trigonometric Cauchy Kernel Identities $(DD)$ and $(HH)$

This module formalizes the multiplicative Cauchy kernel $\Pi(z; w)$ and dual Cauchy kernel
$\Psi(z; w)$ in the trigonometric case, proves their multiplicative $q$-shift formulas, derives
the $a_j = p^{-1}$ Kajihara subset-reduction lemmas, and proves the unequal-rank $(DD)$ and
$(HH)$ kernel identities for `trigRuijsenaarsOp` and `trigHigherOp` by specializing Kajihara's
Euler transformation (`kajihara_euler_transformation`). The dual Cauchy kernel identity `(HD)` and
unequal-rank non-vacuity witnesses are proved in
`Papers.arxiv_2012_03135.TrigonometricDualKernel`.

## Main declarations

* `Papers.arxiv_2012_03135.trigCauchyKernel`: multiplicative Cauchy kernel
  $\Pi(z; w) = \prod_{i, k} (t z_i w_k; q)_\infty / (z_i w_k; q)_\infty$.
* `Papers.arxiv_2012_03135.trigDualCauchyKernel`: dual Cauchy kernel
  $\Psi(z; w) = \prod_{i, k} (z_i - w_k)$.
* `Papers.arxiv_2012_03135.trigCauchyKernel_DD_eq`: kernel identity $(DD)$ for $m \ge n$.
* `Papers.arxiv_2012_03135.summable_trigHigherOp_trigCauchyKernel`,
  `Papers.arxiv_2012_03135.trigCauchyKernel_HH_eq`: kernel identity $(HH)$ for $m \ge n$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.03135`, Section 5,
lines 1124--1203):
* Line 1130: multiplicative Cauchy kernel $\Pi(z; w)$.
* Lines 1133--1135: $(DD)$ identity.
* Lines 1140--1142: $(HH)$ identity.
* Lines 1191--1202: specializations of Kajihara's Euler transformation.
-/

public section

namespace Papers.arxiv_2012_03135

open Filter Finset RuijsenaarsMacdonald
open scoped BigOperators Topology

/-! ### 1. Trigonometric Cauchy and dual Cauchy kernels and $q$-shift formulas -/

/-- Multiplicative Cauchy kernel $\Pi(z; w) = \prod_{i, k} (t z_i w_k; q)_\infty /
(z_i w_k; q)_\infty$. -/
noncomputable def trigCauchyKernel (q t : ℂ) {m n : ℕ} (z : Fin m → ℂ) (w : Fin n → ℂ) : ℂ :=
  ∏ i : Fin m, ∏ k : Fin n, TauCeti.qPochhammerInf (t * z i * w k) q /
    TauCeti.qPochhammerInf (z i * w k) q

/-- Definitional formula for `trigCauchyKernel`. -/
theorem trigCauchyKernel_def (q t : ℂ) {m n : ℕ} (z : Fin m → ℂ) (w : Fin n → ℂ) :
    trigCauchyKernel q t z w = ∏ i : Fin m, ∏ k : Fin n,
      TauCeti.qPochhammerInf (t * z i * w k) q / TauCeti.qPochhammerInf (z i * w k) q := by rfl

/-- Pointwise evaluation of `trigCauchyKernel`. -/
@[simp, grind =] theorem trigCauchyKernel_apply (q t : ℂ) {m n : ℕ} (z : Fin m → ℂ)
    (w : Fin n → ℂ) :
    trigCauchyKernel q t z w = ∏ i : Fin m, ∏ k : Fin n,
      TauCeti.qPochhammerInf (t * z i * w k) q / TauCeti.qPochhammerInf (z i * w k) q := by rfl

/-- Symmetry $\Pi(z; w) = \Pi(w; z)$ of the trigonometric Cauchy kernel. -/
theorem trigCauchyKernel_symm (q t : ℂ) {m n : ℕ} (z : Fin m → ℂ) (w : Fin n → ℂ) :
    trigCauchyKernel q t z w = trigCauchyKernel q t w z := by
  simp only [trigCauchyKernel_def]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ by
    rw [mul_comm (w k) (z i), mul_right_comm t (w k) (z i)]

private lemma qPochhammerInf_shift_ratio {q : ℂ} (hq1 : ‖q‖ < 1) {a b : ℂ} {k : ℕ}
    (ha : ∀ s < k, a * q ^ s ≠ 1) (hb : ∀ s : ℕ, b * q ^ s ≠ 1) :
    (TauCeti.qPochhammerInf (a * q ^ k) q / TauCeti.qPochhammerInf (b * q ^ k) q) =
      (TauCeti.qPochhammer b q k / TauCeti.qPochhammer a q k) *
        (TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf b q) := by
  have ha_ne : TauCeti.qPochhammer a q k ≠ 0 :=
    (TauCeti.qPochhammer_ne_zero_iff (a := a) (q := q) (m := k)).mpr fun s hs ↦ ha s hs
  have hb_ne : TauCeti.qPochhammer b q k ≠ 0 :=
    (TauCeti.qPochhammer_ne_zero_iff (a := b) (q := q) (m := k)).mpr fun s _ ↦ hb s
  have hbi : TauCeti.qPochhammerInf b q ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq1 hb
  have hA := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 a k
  have hB := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 b k
  have hB_k : TauCeti.qPochhammerInf (b * q ^ k) q ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hB; exact hbi hB
  field_simp [ha_ne, hb_ne, hbi, hB_k]
  calc TauCeti.qPochhammerInf (a * q ^ k) q * TauCeti.qPochhammer a q k *
        TauCeti.qPochhammerInf b q / TauCeti.qPochhammerInf (q ^ k * b) q
      = (TauCeti.qPochhammer a q k * TauCeti.qPochhammerInf (a * q ^ k) q) *
          (TauCeti.qPochhammerInf b q / TauCeti.qPochhammerInf (b * q ^ k) q) := by
        rw [mul_comm (q ^ k) b]; ring
    _ = TauCeti.qPochhammerInf a q * TauCeti.qPochhammer b q k := by
        rw [← hA, hB, mul_div_cancel_right₀ _ hB_k]
    _ = TauCeti.qPochhammer b q k * TauCeti.qPochhammerInf a q := mul_comm _ _

/-- Shift of the trigonometric Cauchy kernel under `multQShiftPoint` on $z$. -/
theorem trigCauchyKernel_multQShiftPoint_left {m n : ℕ} {q t : ℂ} (hq1 : ‖q‖ < 1)
    (z : MultRegularShiftLocus m q) (w : Fin n → ℂ) (μ : Fin m → ℕ)
    (hzw : ∀ i k, ∀ s : ℕ, z.1 i * w k * q ^ s ≠ 1)
    (htzw : ∀ i k, ∀ s < μ i, t * z.1 i * w k * q ^ s ≠ 1) :
    trigCauchyKernel q t (multQShiftPoint z μ).1 w =
      (∏ i : Fin m, ∏ k : Fin n,
        TauCeti.qPochhammer (z.1 i * w k) q (μ i) /
          TauCeti.qPochhammer (t * z.1 i * w k) q (μ i)) *
        trigCauchyKernel q t z.1 w := by
  simp only [trigCauchyKernel_def, coe_multQShiftPoint_apply]
  have hterm : ∀ i k, TauCeti.qPochhammerInf (t * (q ^ (μ i) * z.1 i) * w k) q /
        TauCeti.qPochhammerInf (q ^ (μ i) * z.1 i * w k) q =
      (TauCeti.qPochhammer (z.1 i * w k) q (μ i) /
        TauCeti.qPochhammer (t * z.1 i * w k) q (μ i)) *
      (TauCeti.qPochhammerInf (t * z.1 i * w k) q /
        TauCeti.qPochhammerInf (z.1 i * w k) q) := fun i k ↦ by
    rw [show t * (q ^ (μ i) * z.1 i) * w k = t * z.1 i * w k * q ^ (μ i) by ring,
      show q ^ (μ i) * z.1 i * w k = z.1 i * w k * q ^ (μ i) by ring]
    exact qPochhammerInf_shift_ratio hq1 (htzw i k) (hzw i k)
  simp_rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ hterm i k,
    Finset.prod_mul_distrib]

/-- Shift of the trigonometric Cauchy kernel under `multQShiftPoint` on $w$. -/
theorem trigCauchyKernel_multQShiftPoint_right {m n : ℕ} {q t : ℂ} (hq1 : ‖q‖ < 1)
    (z : Fin m → ℂ) (w : MultRegularShiftLocus n q) (ν : Fin n → ℕ)
    (hzw : ∀ i k, ∀ s : ℕ, z i * w.1 k * q ^ s ≠ 1)
    (htzw : ∀ i k, ∀ s < ν k, t * z i * w.1 k * q ^ s ≠ 1) :
    trigCauchyKernel q t z (multQShiftPoint w ν).1 =
      (∏ k : Fin n, ∏ i : Fin m,
        TauCeti.qPochhammer (z i * w.1 k) q (ν k) /
          TauCeti.qPochhammer (t * z i * w.1 k) q (ν k)) *
        trigCauchyKernel q t z w.1 := by
  rw [trigCauchyKernel_symm, trigCauchyKernel_multQShiftPoint_left hq1 w z ν
    (fun k i s ↦ by rw [mul_comm (w.1 k) (z i)]; exact hzw i k s)
    (fun k i s hs ↦ by
      rw [mul_assoc t (w.1 k) (z i), mul_comm (w.1 k) (z i), ← mul_assoc]; exact htzw i k s hs),
    trigCauchyKernel_symm]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm (w.1 k) (z i), mul_right_comm t (w.1 k) (z i)]

/-- Trigonometric dual Cauchy kernel $\Psi(z; w) = \prod_{i, k} (z_i - w_k)$. -/
def trigDualCauchyKernel {m n : ℕ} (z : Fin m → ℂ) (w : Fin n → ℂ) : ℂ :=
  ∏ i : Fin m, ∏ k : Fin n, (z i - w k)

/-- Definitional formula for `trigDualCauchyKernel`. -/
theorem trigDualCauchyKernel_def {m n : ℕ} (z : Fin m → ℂ) (w : Fin n → ℂ) :
    trigDualCauchyKernel z w = ∏ i : Fin m, ∏ k : Fin n, (z i - w k) := by rfl

/-- Pointwise evaluation of `trigDualCauchyKernel`. -/
@[simp, grind =] theorem trigDualCauchyKernel_apply {m n : ℕ} (z : Fin m → ℂ) (w : Fin n → ℂ) :
    trigDualCauchyKernel z w = ∏ i : Fin m, ∏ k : Fin n, (z i - w k) := by rfl

private lemma qPochhammer_q_mul_div_mul_one_sub {q a : ℂ} (k : ℕ)
    (ha : ∀ s < k, a * q ^ s ≠ 1) :
    (TauCeti.qPochhammer (q * a) q k / TauCeti.qPochhammer a q k) * (1 - a) = 1 - a * q ^ k := by
  rcases k with _ | r
  · simp
  · have ha' : ∀ s < r + 1, 1 - a * q ^ s ≠ 0 := fun s hs h0 ↦ ha s hs (sub_eq_zero.mp h0).symm
    have h0 : 1 - a ≠ 0 := by simpa using ha' 0 (Nat.zero_lt_succ r)
    have hdiv : TauCeti.qPochhammer (q * a) q (r + 1) / TauCeti.qPochhammer a q (r + 1) =
        (1 - a * q ^ (r + 1)) / (1 - a) := by
      clear ha
      induction r with
      | zero => simp [TauCeti.qPochhammer_one]; ring
      | succ r ih =>
        have hr : 1 - a * q ^ (r + 1) ≠ 0 := ha' (r + 1) (Nat.lt_succ_self _)
        rw [TauCeti.qPochhammer_succ (q * a) q (r + 1), TauCeti.qPochhammer_succ a q (r + 1),
          show q * a * q ^ (r + 1) = a * q ^ (r + 2) by ring,
          ← div_mul_div_comm (TauCeti.qPochhammer (q * a) q (r + 1))
            (TauCeti.qPochhammer a q (r + 1)) (1 - a * q ^ (r + 2)) (1 - a * q ^ (r + 1)),
          ih (fun s hs ↦ ha' s (Nat.lt_succ_of_lt hs))]
        field_simp [h0, hr]
    rw [hdiv, div_mul_cancel₀ _ h0]

/-- Shift of the dual Cauchy kernel under `multQShiftPoint` on $z$. -/
theorem trigDualCauchyKernel_multQShiftPoint_left {m n : ℕ} {q : ℂ}
    (z : MultRegularShiftLocus m q) (w : Fin n → ℂ) (μ : Fin m → ℕ)
    (hw0 : ∀ k, w k ≠ 0) (hzw : ∀ i k, ∀ s < μ i, z.1 i * (w k)⁻¹ * q ^ s ≠ 1) :
    trigDualCauchyKernel (multQShiftPoint z μ).1 w =
      (∏ i : Fin m, ∏ k : Fin n,
        TauCeti.qPochhammer (q * z.1 i * (w k)⁻¹) q (μ i) /
          TauCeti.qPochhammer (z.1 i * (w k)⁻¹) q (μ i)) *
        trigDualCauchyKernel z.1 w := by
  simp only [trigDualCauchyKernel_def, coe_multQShiftPoint_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  have hwk : w k ≠ 0 := hw0 k
  have h := congrArg (· * (-w k)) (qPochhammer_q_mul_div_mul_one_sub (μ i) (hzw i k))
  calc q ^ (μ i) * z.1 i - w k
      = (1 - z.1 i * (w k)⁻¹ * q ^ (μ i)) * (-w k) := by field_simp [hwk]; ring
    _ = TauCeti.qPochhammer (q * z.1 i * (w k)⁻¹) q (μ i) /
          TauCeti.qPochhammer (z.1 i * (w k)⁻¹) q (μ i) * (z.1 i - w k) := by
        rw [← h]; field_simp [hwk]; ring

/-- Shift of the dual Cauchy kernel under `multQShiftPoint` on $w$ by an indicator vector. -/
theorem trigDualCauchyKernel_multQShiftPoint_right_indicator {m n : ℕ} {t : ℂ}
    (z : Fin m → ℂ) (w : MultRegularShiftLocus n t) (K : Finset (Fin n))
    (hzw : ∀ i k, z i ≠ w.1 k) :
    trigDualCauchyKernel z (multQShiftPoint w (indicatorVec K)).1 =
      (∏ k ∈ K, ∏ i : Fin m, (z i - t * w.1 k) / (z i - w.1 k)) *
        trigDualCauchyKernel z w.1 := by
  classical
  simp only [trigDualCauchyKernel_def, coe_multQShiftPoint_apply]
  let g : Fin n → ℂ := fun k ↦ ∏ i : Fin m, (z i - t * w.1 k) / (z i - w.1 k)
  have hite : (∏ k ∈ K, g k) = ∏ k : Fin n, if k ∈ K then g k else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [Finset.prod_comm, Finset.prod_comm (f := fun i k ↦ z i - w.1 k), hite,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ K
  · simp only [hk, ↓reduceIte, indicatorVec_apply_of_mem, pow_one, g, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (div_mul_cancel₀ _ (sub_ne_zero.mpr (hzw i k))).symm
  · simp only [hk, ↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [indicatorVec_apply_of_notMem hk, pow_zero, one_mul]

/-! ### 2. Subset reduction for $a_j = p^{-1}$ specializations -/

/-- Vanishing of $(p^{-1}; p)_k = 0$ whenever $p \ne 0$ and $k \ge 2$. -/
theorem qPochhammer_inv_eq_zero_of_two_le {p : ℂ} (hp0 : p ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.qPochhammer p⁻¹ p k = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 r, TauCeti.qPochhammer_def]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < r + 2)) ?_
  rw [pow_one, inv_mul_cancel₀ hp0, sub_self]

/-- Reduction of a degree-`r` `piAntidiag` sum to `powersetCard r` along `indicatorVec` when
all multi-indices having any coordinate $\ge 2$ vanish. -/
theorem sum_piAntidiag_eq_sum_powersetCard_of_vanish {N r : ℕ}
    (F : (Fin N → ℕ) → ℂ) (hF : ∀ μ : Fin N → ℕ, (∃ i : Fin N, 2 ≤ μ i) → F μ = 0) :
    ∑ μ ∈ (Finset.univ : Finset (Fin N)).piAntidiag r, F μ =
      ∑ I ∈ (Finset.univ : Finset (Fin N)).powersetCard r, F (indicatorVec I) := by
  classical
  have hsub : ((Finset.univ : Finset (Fin N)).powersetCard r).image indicatorVec ⊆
      (Finset.univ : Finset (Fin N)).piAntidiag r := by
    intro μ hμ; rcases Finset.mem_image.mp hμ with ⟨I, hI, rfl⟩
    rw [Finset.mem_piAntidiag]
    exact ⟨by rw [sum_indicatorVec, (Finset.mem_powersetCard.mp hI).2], fun _ _ ↦ Finset.mem_univ _⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    intro I₁ _ I₂ _ h; exact indicatorVec_injective N h
  · intro μ hμ hnot
    refine hF μ ?_
    by_contra hlt2; push Not at hlt2
    apply hnot; refine Finset.mem_image.mpr ⟨Finset.univ.filter fun i ↦ μ i = 1, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hcard : (Finset.univ.filter fun i ↦ μ i = 1).card = ∑ i : Fin N, μ i := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with h
        · exact h.symm
        · have hi := hlt2 i; omega
      rw [hcard, (Finset.mem_piAntidiag.mp hμ).1]
    · ext i; rw [indicatorVec_apply]; split_ifs with h
      · exact ((Finset.mem_filter.mp h).2).symm
      · have hi := hlt2 i; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; omega

/-- Subset factorization of the Vandermonde and $q$-Pochhammer product in `kajiharaTrigTerm`
for $a_j = p^{-1}$ evaluated on `indicatorVec I` with $|I| = r$. -/
theorem kajihara_inv_subset_factor {N r : ℕ} {p : ℂ} (hp0 : p ≠ 0)
    {v : Fin N → ℂ} (hv0 : ∀ i, v i ≠ 0) (hv_inj : ∀ i j, i ≠ j → v i ≠ v j)
    (hpv : ∀ i j, 1 - p * (v i)⁻¹ / (v j)⁻¹ ≠ 0)
    {I : Finset (Fin N)} (hI : I ∈ (Finset.univ : Finset (Fin N)).powersetCard r) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
        (p ^ (indicatorVec I i) * (v i)⁻¹ - p ^ (indicatorVec I j) * (v j)⁻¹) /
          ((v i)⁻¹ - (v j)⁻¹)) *
      (∏ i : Fin N, ∏ j : Fin N,
        TauCeti.qPochhammer (p⁻¹ * (v i)⁻¹ / (v j)⁻¹) p (indicatorVec I i) /
          TauCeti.qPochhammer (p * (v i)⁻¹ / (v j)⁻¹) p (indicatorVec I i)) =
      (-1 : ℂ) ^ r * p ^ r.choose 2 * (p ^ (N * r))⁻¹ *
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (p * v i - v j) / (v i - v j) := by
  classical
  have hcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
  let Ic : Finset (Fin N) := Finset.univ \ I
  have hden : ∀ i j : Fin N, v i - p * v j ≠ 0 := fun i j h0 ↦ hpv i j (by
    have hvi := hv0 i; have hvj := hv0 j
    field_simp [hvi, hvj]; linear_combination h0)
  have hpoch : (∏ i : Fin N, ∏ j : Fin N,
      TauCeti.qPochhammer (p⁻¹ * (v i)⁻¹ / (v j)⁻¹) p (indicatorVec I i) /
        TauCeti.qPochhammer (p * (v i)⁻¹ / (v j)⁻¹) p (indicatorVec I i)) =
      (p ^ (N * r))⁻¹ *
        ((∏ i ∈ I, ∏ j ∈ I, (p * v i - v j) / (v i - p * v j)) *
         (∏ i ∈ I, ∏ j ∈ Ic, (p * v i - v j) / (v i - p * v j))) := by
    have hsplit : ∀ i : Fin N, (∏ j : Fin N,
        TauCeti.qPochhammer (p⁻¹ * (v i)⁻¹ / (v j)⁻¹) p (indicatorVec I i) /
          TauCeti.qPochhammer (p * (v i)⁻¹ / (v j)⁻¹) p (indicatorVec I i)) =
        if i ∈ I then (p⁻¹) ^ N *
          ((∏ j ∈ I, (p * v i - v j) / (v i - p * v j)) *
            ∏ j ∈ Ic, (p * v i - v j) / (v i - p * v j)) else 1 := fun i ↦ by
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceIte, indicatorVec_apply_of_mem, TauCeti.qPochhammer_one]
        have hterm : ∀ j : Fin N,
            (1 - p⁻¹ * (v i)⁻¹ / (v j)⁻¹) / (1 - p * (v i)⁻¹ / (v j)⁻¹) =
              p⁻¹ * ((p * v i - v j) / (v i - p * v j)) := fun j ↦ by
          have hvi := hv0 i; have hvj := hv0 j
          have hd : 1 - p * (v i)⁻¹ / (v j)⁻¹ ≠ 0 := hpv i j
          have hd2 := hden i j
          field_simp [hp0, hvi, hvj, hd, hd2]
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        congr 1
        rw [← Finset.prod_sdiff (Finset.subset_univ I)
          (f := fun j ↦ (p * v i - v j) / (v i - p * v j)), mul_comm (∏ j ∈ Ic, _)]
      · simp only [hi, ↓reduceIte, indicatorVec_apply_of_notMem hi, TauCeti.qPochhammer_zero,
          div_one, Finset.prod_const_one]
    simp_rw [hsplit, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib,
      Finset.prod_const, hcard, ← pow_mul, ← inv_pow]
  have hII_prod : (∏ i ∈ I, ∏ j ∈ I, (p * v i - v j) / (v i - p * v j)) = (-1 : ℂ) ^ r := by
    have hswap : (∏ i ∈ I, ∏ j ∈ I, (p * v i - v j)) =
        (-1 : ℂ) ^ r * ∏ i ∈ I, ∏ j ∈ I, (v i - p * v j) := by
      have hcomm : (∏ i ∈ I, ∏ j ∈ I, (v i - p * v j)) = ∏ i ∈ I, ∏ j ∈ I, (v j - p * v i) :=
        Finset.prod_comm
      rw [hcomm]
      have hneg : ∀ i j : Fin N, (p * v i - v j) = (-1 : ℂ) * (v j - p * v i) := fun _ _ ↦ by ring
      simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      have heven : ((-1 : ℂ) ^ r) ^ r = (-1 : ℂ) ^ r := by
        rw [← pow_mul]; rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hk1 : (k + k) * (k + k) = 2 * (2 * k * k) := by ring
          have hk2 : k + k = 2 * k := by ring
          rw [hk1, hk2, pow_mul, pow_mul]; simp
        · have hk1 : (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 := by ring
          rw [hk1, pow_add, pow_add, pow_mul, pow_mul]; simp
      rw [heven]
    have hden_ne : (∏ i ∈ I, ∏ j ∈ I, (v i - p * v j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden i j
    simp_rw [Finset.prod_div_distrib, hswap, mul_div_cancel_right₀ _ hden_ne]
  have hvand : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
      (p ^ (indicatorVec I i) * (v i)⁻¹ - p ^ (indicatorVec I j) * (v j)⁻¹) /
        ((v i)⁻¹ - (v j)⁻¹)) =
      p ^ r.choose 2 * ∏ i ∈ I, ∏ j ∈ Ic, (v i - p * v j) / (v i - v j) := by
    let F : Fin N → Fin N → ℂ := fun i j ↦
      (p ^ (indicatorVec I i) * (v i)⁻¹ - p ^ (indicatorVec I j) * (v j)⁻¹) /
        ((v i)⁻¹ - (v j)⁻¹)
    have hterm : ∀ i j : Fin N, i < j →
        F i j = (if i ∈ I ∧ j ∈ I then p else 1) *
          (if i ∈ I ∧ j ∉ I then (v i - p * v j) / (v i - v j) else 1) *
          (if i ∉ I ∧ j ∈ I then (v j - p * v i) / (v j - v i) else 1) := fun i j hij ↦ by
      have hvi := hv0 i; have hvj := hv0 j
      have hne : v i - v j ≠ 0 := sub_ne_zero.mpr (hv_inj i j (ne_of_lt hij))
      have hne_ji : v j - v i ≠ 0 := sub_ne_zero.mpr (hv_inj j i (ne_of_gt hij))
      have hne' : (v i)⁻¹ - (v j)⁻¹ ≠ 0 := fun h0 ↦ hne (by
        field_simp [hvi, hvj] at h0; exact sub_eq_zero.mpr (by linear_combination -h0))
      dsimp only [F]
      by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
        simp only [hi, hj, and_self, and_true, and_false, not_true_eq_false, not_false_eq_true,
          ↓reduceIte, indicatorVec_apply_of_mem, indicatorVec_apply_of_notMem, pow_one, pow_zero,
          one_mul, mul_one]
      · rw [← mul_sub, mul_div_assoc, div_self hne', mul_one]
      · field_simp [hvi, hvj, hne, hne']; ring
      · field_simp [hvi, hvj, hne_ji, hne']
      · exact div_self hne'
    have hcongr : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, F i j) =
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, if i ∈ I ∧ j ∈ I then p else 1) *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
          if i ∈ I ∧ j ∉ I then (v i - p * v j) / (v i - v j) else 1) *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
          if i ∉ I ∧ j ∈ I then (v j - p * v i) / (v j - v i) else 1) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦
        hterm i j (Finset.mem_Ioi.mp hj)
    have h1 : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, if i ∈ I ∧ j ∈ I then p else 1) =
        ∏ i ∈ I, ∏ _j ∈ I with i < _j, p := by
      have hrewrite : ∀ i : Fin N, (∏ j ∈ Finset.Ioi i, if i ∈ I ∧ j ∈ I then p else 1) =
          if i ∈ I then ∏ _j ∈ I with i < _j, p else 1 := fun i ↦ by
        by_cases hi : i ∈ I
        · simp only [hi, true_and, ↓reduceIte]; rw [← Finset.prod_filter]
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Ioi]; tauto
        · simp only [hi, false_and, ↓reduceIte, Finset.prod_const_one]
      simp_rw [hrewrite, Finset.prod_ite_mem, Finset.univ_inter]
    have ha : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
          if i ∈ I ∧ j ∉ I then (v i - p * v j) / (v i - v j) else 1) =
        ∏ i ∈ I, ∏ j ∈ Ic, if i < j then (v i - p * v j) / (v i - v j) else 1 := by
      have hrew : ∀ i : Fin N,
          (∏ j ∈ Finset.Ioi i, if i ∈ I ∧ j ∉ I then (v i - p * v j) / (v i - v j) else 1) =
            if i ∈ I then ∏ j ∈ Ic, if i < j then (v i - p * v j) / (v i - v j) else 1
            else 1 := fun i ↦ by
        by_cases hi : i ∈ I
        · simp only [hi, true_and, ↓reduceIte]
          rw [← Finset.prod_filter, ← Finset.prod_filter (s := Ic)]
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_sdiff, Finset.mem_univ,
            true_and, Ic]; tauto
        · simp only [hi, false_and, ↓reduceIte, Finset.prod_const_one]
      simp_rw [hrew, Finset.prod_ite_mem, Finset.univ_inter]
    have hb : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
          if i ∉ I ∧ j ∈ I then (v j - p * v i) / (v j - v i) else 1) =
        ∏ i ∈ I, ∏ j ∈ Ic, if ¬(i < j) then (v i - p * v j) / (v i - v j) else 1 := by
      have hcomm : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
            if i ∉ I ∧ j ∈ I then (v j - p * v i) / (v j - v i) else 1) =
          ∏ j : Fin N, ∏ i : Fin N,
            if i < j ∧ i ∉ I ∧ j ∈ I then (v j - p * v i) / (v j - v i) else 1 := by
        have hstep : ∀ i : Fin N, (∏ j ∈ Finset.Ioi i,
              if i ∉ I ∧ j ∈ I then (v j - p * v i) / (v j - v i) else 1) =
            ∏ j : Fin N, if i < j ∧ i ∉ I ∧ j ∈ I then (v j - p * v i) / (v j - v i) else 1 :=
          fun i ↦ by
            rw [← Finset.prod_filter, ← Finset.prod_filter (s := Finset.univ)]
            congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_univ, true_and]
        simp_rw [hstep]; exact Finset.prod_comm
      rw [hcomm]
      have hrow : ∀ j : Fin N,
          (∏ i : Fin N, if i < j ∧ i ∉ I ∧ j ∈ I then (v j - p * v i) / (v j - v i) else 1) =
            if j ∈ I then ∏ i ∈ Ic, if i < j then (v j - p * v i) / (v j - v i) else 1
            else 1 := fun j ↦ by
        by_cases hj : j ∈ I
        · simp only [hj, and_true, ↓reduceIte]
          rw [← Finset.prod_filter, ← Finset.prod_filter (s := Ic)]
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Ic]; tauto
        · simp only [hj, and_false, ↓reduceIte, Finset.prod_const_one]
      simp_rw [hrow, Finset.prod_ite_mem, Finset.univ_inter]
      refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ ?_
      have hij : j ≠ i := fun heq ↦ (Finset.mem_sdiff.mp hj).2 (heq ▸ hi)
      rcases lt_trichotomy i j with hlt | heq | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · exact absurd heq.symm hij
      · simp [not_lt.mpr hgt.le, hgt]
    have hcard_choose : (∏ i ∈ I, ∏ _j ∈ I with i < _j, p) = p ^ r.choose 2 := by
      have hc : ∑ i ∈ I, (I.filter fun j ↦ i < j).card = I.card.choose 2 := by
        have hA : ∑ i ∈ I, ∑ j ∈ I, (if i < j then (1 : ℕ) else 0) =
            ∑ i ∈ I, (I.filter fun j ↦ i < j).card :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Finset.card_filter]
        have hB : ∑ i ∈ I, ∑ j ∈ I, (if j < i then (1 : ℕ) else 0) =
            ∑ i ∈ I, (I.filter fun j ↦ i < j).card := by rw [Finset.sum_comm, hA]
        have htot : (∑ i ∈ I, ∑ j ∈ I, (if i < j then (1 : ℕ) else 0)) +
            (∑ i ∈ I, ∑ j ∈ I, (if j < i then 1 else 0)) +
            (∑ i ∈ I, ∑ j ∈ I, (if i = j then 1 else 0)) = I.card * I.card := by
          simp_rw [← Finset.sum_add_distrib]
          calc ∑ i ∈ I, ∑ j ∈ I, ((if i < j then (1 : ℕ) else 0) + (if j < i then 1 else 0) +
                (if i = j then 1 else 0))
              = ∑ i ∈ I, ∑ j ∈ I, (1 : ℕ) := Finset.sum_congr rfl fun i _ ↦
                Finset.sum_congr rfl fun j _ ↦ by
                  rcases lt_trichotomy i j with hij | rfl | hji
                  · simp [hij, hij.not_gt, hij.ne]
                  · simp
                  · simp [hji, hji.not_gt, hji.ne']
            _ = I.card * I.card := by simp
        have hC : ∑ i ∈ I, ∑ j ∈ I, (if i = j then (1 : ℕ) else 0) = I.card := by simp
        rw [hA, hB, hC] at htot
        have hch : 2 * I.card.choose 2 = I.card * (I.card - 1) := by
          rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
        rcases Nat.eq_zero_or_pos I.card with h0 | hpos
        · simp [Finset.card_eq_zero.mp h0]
        · have : I.card * (I.card - 1) + I.card = I.card * I.card := by
            nlinarith [Nat.sub_add_cancel hpos]
          omega
      simp_rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum, hc, hcard]
    have hcomb_vand : (∏ i ∈ I, ∏ j ∈ Ic, if i < j then (v i - p * v j) / (v i - v j) else 1) *
          (∏ i ∈ I, ∏ j ∈ Ic, if ¬(i < j) then (v i - p * v j) / (v i - v j) else 1) =
        ∏ i ∈ I, ∏ j ∈ Ic, (v i - p * v j) / (v i - v j) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hcongr, h1, ha, hb, mul_assoc, hcomb_vand, hcard_choose]
  rw [hvand, hpoch, hII_prod]
  have hcombine : ∀ i ∈ I, ∀ j ∈ Ic,
      ((v i - p * v j) / (v i - v j)) * ((p * v i - v j) / (v i - p * v j)) =
      (p * v i - v j) / (v i - v j) := fun i hi j hj ↦ by
    have hij : i ≠ j := fun heq ↦ (Finset.mem_sdiff.mp hj).2 (heq ▸ hi)
    have hne2 : v i - v j ≠ 0 := sub_ne_zero.mpr (hv_inj i j hij)
    have hd := hden i j; field_simp [hne2, hd]
  calc (p ^ r.choose 2 * ∏ i ∈ I, ∏ j ∈ Ic, (v i - p * v j) / (v i - v j)) *
        ((p ^ (N * r))⁻¹ *
          ((-1 : ℂ) ^ r * ∏ i ∈ I, ∏ j ∈ Ic, (p * v i - v j) / (v i - p * v j)))
      = (-1 : ℂ) ^ r * p ^ r.choose 2 * (p ^ (N * r))⁻¹ *
          ((∏ i ∈ I, ∏ j ∈ Ic, (v i - p * v j) / (v i - v j)) *
            (∏ i ∈ I, ∏ j ∈ Ic, (p * v i - v j) / (v i - p * v j))) := by ring
    _ = (-1 : ℂ) ^ r * p ^ r.choose 2 * (p ^ (N * r))⁻¹ *
          ∏ i ∈ I, ∏ j ∈ Ic,
            ((v i - p * v j) / (v i - v j)) * ((p * v i - v j) / (v i - p * v j)) := by
        simp_rw [← Finset.prod_mul_distrib]
    _ = _ := by
        rw [Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ hcombine i hi j hj]

/-- Vanishing of the degree-$l$ Kajihara sum with $a_j = p^{-1}$ whenever $M < l$. -/
theorem kajihara_inv_vanish_two_le {M N : ℕ} {p : ℂ} (hp0 : p ≠ 0) {v : Fin M → ℂ}
    (hv0 : ∀ i, v i ≠ 0) (y : Fin N → ℂ) (b : Fin N → ℂ) (l : ℕ) (hl : M < l) :
    (∑ μ ∈ (Finset.univ : Finset (Fin M)).piAntidiag l,
      kajiharaTrigTerm p v (fun _ ↦ p⁻¹) y b μ) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | _
  · have hemp : (Finset.univ : Finset (Fin 0)).piAntidiag l = ∅ := by
      ext μ; simp only [Finset.mem_piAntidiag, Fin.sum_univ_zero, Finset.notMem_empty,
        iff_false]; rintro ⟨h0, _⟩; omega
    rw [hemp, Finset.sum_empty]
  · refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hsum : ∑ i : Fin M, μ i = l := (Finset.mem_piAntidiag.mp hμ).1
    have hex : ∃ i : Fin M, 2 ≤ μ i := by
      by_contra hlt2; push Not at hlt2
      have hle : ∑ i : Fin M, μ i ≤ M :=
        (Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (hlt2 i)).trans (by simp)
      omega
    rcases hex with ⟨i₀, hi₀⟩
    rw [kajiharaTrigTerm_def, mul_eq_zero, mul_eq_zero]; left; right
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [mul_div_cancel_right₀ _ (hv0 i₀), qPochhammer_inv_eq_zero_of_two_le hp0 hi₀, zero_div]

/-- Nonvanishing of shifted multiplicative ratios $1 - p^{s+1} v_i / v_j \ne 0$ for
$v \in \mathrm{MultRegularShiftLocus}\,N\,p$ when $\|p\| < 1$. -/
theorem multRegularShiftLocus_q_div_ne_zero {N : ℕ} {p : ℂ} (hp1 : ‖p‖ < 1)
    (v : MultRegularShiftLocus N p) (i j : Fin N) (s : ℕ) :
    1 - p * v.1 i / v.1 j * p ^ s ≠ 0 := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · intro h0
    rcases eq_or_ne i j with rfl | hij
    · rw [mul_div_cancel_right₀ _ (MultRegularShiftLocus.coord_ne_zero v i), ← pow_succ'] at h0
      have hp := pow_lt_one₀ (norm_nonneg p) hp1 (Nat.succ_ne_zero s)
      rw [← norm_pow, ← sub_eq_zero.mp h0, norm_one] at hp; exact lt_irrefl _ hp
    · apply (mem_multRegularShiftLocus_iff.mp v.2).2 j i hij.symm ((s : ℤ) + 1)
      rw [zpow_add₀ hp0, zpow_natCast, zpow_one]
      have h1 : p * v.1 i / v.1 j * p ^ s = 1 := (sub_eq_zero.mp h0).symm
      have hvi := MultRegularShiftLocus.coord_ne_zero v i
      have hvj := MultRegularShiftLocus.coord_ne_zero v j
      field_simp [hvi, hvj] at h1 ⊢; linear_combination -h1

/-! ### 3. The $(DD)$ kernel identity -/

private lemma qPochhammer_mul_inv_div_qPochhammer_mul_inv {M N : ℕ} {t : ℂ} (ht0 : t ≠ 0)
    {c : Fin M → ℂ} (hc0 : ∀ i, c i ≠ 0) {d : Fin N → ℂ} (hd0 : ∀ k, d k ≠ 0)
    (htcd : ∀ i k, 1 - t * c i * d k ≠ 0) (I : Finset (Fin M)) :
    (∏ i : Fin M, ∏ k : Fin N,
        TauCeti.qPochhammer ((c i)⁻¹ * (t * d k)⁻¹ / t⁻¹) t (indicatorVec I i) /
          TauCeti.qPochhammer ((c i)⁻¹ * (t * d k)⁻¹) t (indicatorVec I i)) =
      t ^ (N * I.card) *
        ∏ i ∈ I, ∏ k : Fin N, (1 - c i * d k) / (1 - t * c i * d k) := by
  classical
  have hterm : ∀ i : Fin M, (∏ k : Fin N,
      TauCeti.qPochhammer ((c i)⁻¹ * (t * d k)⁻¹ / t⁻¹) t (indicatorVec I i) /
        TauCeti.qPochhammer ((c i)⁻¹ * (t * d k)⁻¹) t (indicatorVec I i)) =
      if i ∈ I then t ^ N * ∏ k : Fin N, (1 - c i * d k) / (1 - t * c i * d k)
      else 1 := fun i ↦ by
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte, indicatorVec_apply_of_mem, TauCeti.qPochhammer_one]
      have hfac : ∀ k : Fin N,
          (1 - (c i)⁻¹ * (t * d k)⁻¹ / t⁻¹) / (1 - (c i)⁻¹ * (t * d k)⁻¹) =
            t * ((1 - c i * d k) / (1 - t * c i * d k)) := fun k ↦ by
        have hci := hc0 i; have hdk := hd0 k; have hd := htcd i k
        have hden : 1 - (c i)⁻¹ * (t * d k)⁻¹ ≠ 0 := fun h0 ↦ hd (by
          field_simp [ht0, hci, hdk] at h0; rw [mul_assoc, sub_eq_zero]; linear_combination -h0)
        rw [mul_div_assoc']; refine (div_eq_div_iff hden hd).mpr ?_
        field_simp [ht0, hci, hdk]; ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    · simp only [hi, ↓reduceIte, indicatorVec_apply_of_notMem hi, TauCeti.qPochhammer_zero,
        div_one, Finset.prod_const_one]
  simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib,
    Finset.prod_const, ← pow_mul]

private lemma differentiableOn_finsetProd {ι : Type*} (s : Finset ι) {U : Set ℂ}
    (g : ι → ℂ → ℂ) (hg : ∀ i ∈ s, DifferentiableOn ℂ (g i) U) :
    DifferentiableOn ℂ (fun x ↦ ∏ i ∈ s, g i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableOn_const 1
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma kajihara_inv_sum_eq {m n : ℕ} {t u : ℂ} (ht0 : t ≠ 0) (ht1 : ‖t‖ < 1)
    {z : Fin m → ℂ} {w : Fin n → ℂ} (hz0 : ∀ i, z i ≠ 0) (hw0 : ∀ k, w k ≠ 0)
    (hz_inj : ∀ i j, i ≠ j → z i ≠ z j) (hw_inj : ∀ k l, k ≠ l → w k ≠ w l)
    (htz : ∀ i j, 1 - t * (z i)⁻¹ / (z j)⁻¹ ≠ 0)
    (htw : ∀ k l, 1 - t * (t * w k)⁻¹ / (t * w l)⁻¹ ≠ 0)
    (htzw : ∀ i k, 1 - t * z i * w k ≠ 0)
    (hz_q : ∀ i j : Fin m, ∀ s : ℕ, 1 - t * (z i)⁻¹ / (z j)⁻¹ * t ^ s ≠ 0)
    (hw_q : ∀ k l : Fin n, ∀ s : ℕ, 1 - t * (t * w k)⁻¹ / (t * w l)⁻¹ * t ^ s ≠ 0)
    (hzw_q : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, 1 - (z i)⁻¹ * (t * w k)⁻¹ * t ^ s ≠ 0)
    (hu1 : ‖u‖ < 1) (hmn : n ≤ m) :
    (∑ r ∈ Finset.range (m + 1),
        (-u) ^ r * t ^ r.choose 2 *
          ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
            (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t * z i - z j) / (z i - z j)) *
              ∏ i ∈ I, ∏ k : Fin n, (1 - z i * w k) / (1 - t * z i * w k)) =
      TauCeti.qPochhammer u t (m - n) *
        ∑ r ∈ Finset.range (n + 1),
          (-(t ^ (m - n) * u)) ^ r * t ^ r.choose 2 *
            ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              (∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (t * w k - w l) / (w k - w l)) *
                ∏ k ∈ K, ∏ i : Fin m, (1 - z i * w k) / (1 - t * z i * w k) := by
  classical
  let zK : Fin m → ℂ := fun i ↦ (z i)⁻¹
  let wK : Fin n → ℂ := fun k ↦ (t * w k)⁻¹
  let aK : Fin m → ℂ := fun _ ↦ t⁻¹
  let bK : Fin n → ℂ := fun _ ↦ t⁻¹
  let uK : ℂ := t ^ (-(n : ℤ)) * u
  have hzK0 : ∀ i, zK i ≠ 0 := fun i ↦ inv_ne_zero (hz0 i)
  have hwK0 : ∀ k, wK k ≠ 0 := fun k ↦ inv_ne_zero (mul_ne_zero ht0 (hw0 k))
  have huα : uK / (∏ j : Fin m, aK j) = t ^ (m - n) * u := by
    dsimp only [uK, aK]
    rw [Finset.prod_const, Finset.card_fin, inv_pow, div_inv_eq_mul, zpow_neg, zpow_natCast]
    have hm : m = (m - n) + n := by omega
    conv_lhs => rw [hm]
    rw [pow_add]
    calc (t ^ n)⁻¹ * u * (t ^ (m - n) * t ^ n) = (t ^ n * (t ^ n)⁻¹) * (t ^ (m - n) * u) := by
          ring
      _ = t ^ (m - n) * u := by rw [mul_inv_cancel₀ (pow_ne_zero n ht0), one_mul]
  have huβ : uK / (∏ l : Fin n, bK l) = u := by
    dsimp only [uK, bK]
    rw [Finset.prod_const, Finset.card_fin, inv_pow, div_inv_eq_mul, zpow_neg, zpow_natCast,
      mul_comm _ u, mul_assoc, inv_mul_cancel₀ (pow_ne_zero n ht0), mul_one]
  have huα_lt : ‖uK / (∏ j : Fin m, aK j)‖ < 1 := by
    rw [huα, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht1.le)).trans_lt hu1
  have huβ_lt : ‖uK / (∏ l : Fin n, bK l)‖ < 1 := by rwa [huβ]
  have hkaj := kajihara_euler_transformation_degree ht0 ht1 hzK0 (fun _ ↦ inv_ne_zero ht0) hwK0
    (fun _ ↦ inv_ne_zero ht0) (fun i j hij h ↦ hz_inj i j hij (inv_injective h)) hz_q
    (fun k l hkl h ↦ hw_inj k l hkl (mul_left_cancel₀ ht0 (inv_injective h))) hw_q hzw_q
    huα_lt huβ_lt
  have hsum_range : ∀ {M N : ℕ} (u_arg : ℂ) (v : Fin M → ℂ) (_ : ∀ i, v i ≠ 0) (y : Fin N → ℂ),
      (∑' l : ℕ, u_arg ^ l *
        ∑ μ ∈ (Finset.univ : Finset (Fin M)).piAntidiag l,
          kajiharaTrigTerm t v (fun _ ↦ t⁻¹) y (fun _ ↦ t⁻¹) μ) =
      ∑ r ∈ Finset.range (M + 1), u_arg ^ r *
        ∑ μ ∈ (Finset.univ : Finset (Fin M)).piAntidiag r,
          kajiharaTrigTerm t v (fun _ ↦ t⁻¹) y (fun _ ↦ t⁻¹) μ := fun u_arg v hv0 y ↦
    tsum_eq_sum fun l hl ↦ by
      rw [Finset.mem_range, not_lt] at hl
      rw [kajihara_inv_vanish_two_le ht0 hv0 y (fun _ ↦ t⁻¹) l hl, mul_zero]
  rw [hsum_range (uK / ∏ j, aK j) zK hzK0 wK, hsum_range (uK / ∏ l, bK l) wK hwK0 zK, huα, huβ]
    at hkaj
  have hL_term : ∀ r ∈ Finset.range (m + 1),
      (t ^ (m - n) * u) ^ r *
        (∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r, kajiharaTrigTerm t zK aK wK bK μ) =
      (-u) ^ r * t ^ r.choose 2 *
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t * z i - z j) / (z i - z j)) *
            ∏ i ∈ I, ∏ k : Fin n, (1 - z i * w k) / (1 - t * z i * w k) := fun r _ ↦ by
    have hvan : ∀ μ : Fin m → ℕ, (∃ i : Fin m, 2 ≤ μ i) → kajiharaTrigTerm t zK aK wK bK μ = 0 := by
      rintro μ ⟨i₀, hi₀⟩
      rw [kajiharaTrigTerm_def, mul_eq_zero, mul_eq_zero]; left; right
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
      dsimp only [aK]
      rw [mul_div_cancel_right₀ _ (hzK0 i₀), qPochhammer_inv_eq_zero_of_two_le ht0 hi₀, zero_div]
    rw [sum_piAntidiag_eq_sum_powersetCard_of_vanish _ hvan, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
    rw [kajiharaTrigTerm_def]
    have h1 := kajihara_inv_subset_factor ht0 hz0 hz_inj htz hI
    have h2 := qPochhammer_mul_inv_div_qPochhammer_mul_inv ht0 hz0 hw0 htzw I
    dsimp only [zK, wK, aK, bK]
    rw [h1, h2, hcard]
    have ht_pow : t ^ (n * r) * t ^ ((m - n) * r) * (t ^ (m * r))⁻¹ = 1 := by
      rw [← pow_add, show n * r + (m - n) * r = m * r by rw [← add_mul, Nat.add_sub_cancel' hmn],
        mul_inv_cancel₀ (pow_ne_zero _ ht0)]
    have hneg : (-1 : ℂ) ^ r * u ^ r = (-u) ^ r := by rw [← mul_pow, neg_one_mul]
    rw [mul_pow, ← pow_mul]
    calc t ^ ((m - n) * r) * u ^ r *
          (((-1) ^ r * t ^ r.choose 2 * (t ^ (m * r))⁻¹ *
              ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t * z i - z j) / (z i - z j)) *
            (t ^ (n * r) * ∏ i ∈ I, ∏ k : Fin n, (1 - z i * w k) / (1 - t * z i * w k)))
        = ((-1 : ℂ) ^ r * u ^ r) * (t ^ (n * r) * t ^ ((m - n) * r) * (t ^ (m * r))⁻¹) *
            t ^ r.choose 2 *
            (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t * z i - z j) / (z i - z j)) *
            ∏ i ∈ I, ∏ k : Fin n, (1 - z i * w k) / (1 - t * z i * w k) := by ring
      _ = _ := by rw [ht_pow, hneg, mul_one]; ring
  have hR_term : ∀ r ∈ Finset.range (n + 1),
      u ^ r *
        (∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag r, kajiharaTrigTerm t wK bK zK aK ν) =
      (-(t ^ (m - n) * u)) ^ r * t ^ r.choose 2 *
        ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (t * w k - w l) / (w k - w l)) *
            ∏ k ∈ K, ∏ i : Fin m, (1 - z i * w k) / (1 - t * z i * w k) := fun r _ ↦ by
    have hvan : ∀ ν : Fin n → ℕ, (∃ k : Fin n, 2 ≤ ν k) → kajiharaTrigTerm t wK bK zK aK ν = 0 := by
      rintro ν ⟨k₀, hk₀⟩
      rw [kajiharaTrigTerm_def, mul_eq_zero, mul_eq_zero]; left; right
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) (Finset.prod_eq_zero (Finset.mem_univ k₀) ?_)
      dsimp only [bK]
      rw [mul_div_cancel_right₀ _ (hwK0 k₀), qPochhammer_inv_eq_zero_of_two_le ht0 hk₀, zero_div]
    rw [sum_piAntidiag_eq_sum_powersetCard_of_vanish _ hvan, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hcard : K.card = r := (Finset.mem_powersetCard.mp hK).2
    rw [kajiharaTrigTerm_def]
    have hwk_div : ∀ k l : Fin n, wK k / wK l = (w k)⁻¹ / (w l)⁻¹ := fun k l ↦ by
      dsimp only [wK]; rw [mul_inv, mul_inv, mul_div_mul_left _ _ (inv_ne_zero ht0)]
    have htw' : ∀ k l : Fin n, 1 - t * (w k)⁻¹ / (w l)⁻¹ ≠ 0 := fun k l ↦ by
      have h := htw k l; rwa [mul_div_assoc, hwk_div, ← mul_div_assoc] at h
    have h1 := kajihara_inv_subset_factor ht0 hw0 hw_inj htw' hK
    have h1_rw : (∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
          (t ^ (indicatorVec K k) * wK k - t ^ (indicatorVec K l) * wK l) / (wK k - wK l)) *
        (∏ k : Fin n, ∏ l : Fin n,
          TauCeti.qPochhammer (t⁻¹ * wK k / wK l) t (indicatorVec K k) /
            TauCeti.qPochhammer (t * wK k / wK l) t (indicatorVec K k)) =
        (-1 : ℂ) ^ r * t ^ r.choose 2 * (t ^ (n * r))⁻¹ *
          ∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (t * w k - w l) / (w k - w l) := by
      have hprod1 : (∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
            (t ^ (indicatorVec K k) * wK k - t ^ (indicatorVec K l) * wK l) / (wK k - wK l)) =
          ∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
            (t ^ (indicatorVec K k) * (w k)⁻¹ - t ^ (indicatorVec K l) * (w l)⁻¹) /
              ((w k)⁻¹ - (w l)⁻¹) :=
        Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun l _ ↦ by
          dsimp only [wK]; rw [mul_inv, mul_inv]; field_simp [ht0, hw0 k, hw0 l]
      have hprod2 : (∏ k : Fin n, ∏ l : Fin n,
            TauCeti.qPochhammer (t⁻¹ * wK k / wK l) t (indicatorVec K k) /
              TauCeti.qPochhammer (t * wK k / wK l) t (indicatorVec K k)) =
          ∏ k : Fin n, ∏ l : Fin n,
            TauCeti.qPochhammer (t⁻¹ * (w k)⁻¹ / (w l)⁻¹) t (indicatorVec K k) /
              TauCeti.qPochhammer (t * (w k)⁻¹ / (w l)⁻¹) t (indicatorVec K k) :=
        Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun l _ ↦ by
          rw [mul_div_assoc, mul_div_assoc, hwk_div, ← mul_div_assoc, ← mul_div_assoc]
      rw [hprod1, hprod2]; exact h1
    have h2 := qPochhammer_mul_inv_div_qPochhammer_mul_inv ht0 hw0 hz0
      (fun k i ↦ by rw [mul_right_comm t (w k) (z i)]; exact htzw i k) K
    have h2_rw : (∏ k : Fin n, ∏ i : Fin m,
          TauCeti.qPochhammer (wK k * zK i / t⁻¹) t (indicatorVec K k) /
            TauCeti.qPochhammer (wK k * zK i) t (indicatorVec K k)) =
        t ^ (m * r) * ∏ k ∈ K, ∏ i : Fin m, (1 - z i * w k) / (1 - t * z i * w k) := by
      have hprod1 : (∏ k : Fin n, ∏ i : Fin m,
            TauCeti.qPochhammer (wK k * zK i / t⁻¹) t (indicatorVec K k) /
              TauCeti.qPochhammer (wK k * zK i) t (indicatorVec K k)) =
          ∏ k : Fin n, ∏ i : Fin m,
            TauCeti.qPochhammer ((w k)⁻¹ * (t * z i)⁻¹ / t⁻¹) t (indicatorVec K k) /
              TauCeti.qPochhammer ((w k)⁻¹ * (t * z i)⁻¹) t (indicatorVec K k) :=
        Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ by
          dsimp only [wK, zK]; rw [mul_inv, mul_inv]; ring_nf
      rw [hprod1, h2, hcard]
      congr 1; refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_comm (w k) (z i), mul_right_comm t (w k) (z i)]
    dsimp only [bK, aK]; rw [h1_rw, h2_rw]
    have ht_pow : (t ^ (n * r))⁻¹ * t ^ (m * r) = (t ^ (m - n)) ^ r := by
      rw [← pow_mul, show m * r = (m - n) * r + n * r by rw [← add_mul, Nat.sub_add_cancel hmn],
        pow_add, mul_comm (t ^ ((m - n) * r)), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ ht0), one_mul]
    have hneg : (-1 : ℂ) ^ r * ((t ^ (m - n)) ^ r * u ^ r) = (-(t ^ (m - n) * u)) ^ r := by
      rw [← mul_pow, ← mul_pow, neg_one_mul]
    calc u ^ r * (((-1) ^ r * t ^ r.choose 2 * (t ^ (n * r))⁻¹ *
            ∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (t * w k - w l) / (w k - w l)) *
          (t ^ (m * r) * ∏ k ∈ K, ∏ i : Fin m, (1 - z i * w k) / (1 - t * z i * w k)))
        = ((-1 : ℂ) ^ r * (((t ^ (n * r))⁻¹ * t ^ (m * r)) * u ^ r)) * t ^ r.choose 2 *
            (∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (t * w k - w l) / (w k - w l)) *
            ∏ k ∈ K, ∏ i : Fin m, (1 - z i * w k) / (1 - t * z i * w k) := by ring
      _ = _ := by rw [ht_pow, hneg]; ring
  rw [Finset.sum_congr rfl hL_term, Finset.sum_congr rfl hR_term] at hkaj
  have hpoch_inf : TauCeti.qPochhammerInf u t =
      TauCeti.qPochhammer u t (m - n) * TauCeti.qPochhammerInf (t ^ (m - n) * u) t := by
    rw [mul_comm (t ^ (m - n)) u]; exact TauCeti.qPochhammerInf_eq_qPochhammer_mul ht1 u (m - n)
  have hden_ne : TauCeti.qPochhammerInf (t ^ (m - n) * u) t ≠ 0 := by
    rw [← huα]; exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one ht1 huα_lt
  rw [hpoch_inf] at hkaj
  exact mul_left_cancel₀ hden_ne (by linear_combination hkaj)

private lemma trigCauchyKernel_DD_poly_eq {m n : ℕ} (hnm : n ≤ m) {z : Fin m → ℂ} {w : Fin n → ℂ}
    (hz0 : ∀ i, z i ≠ 0) (hz_inj : ∀ i j, i ≠ j → z i ≠ z j)
    (hw0 : ∀ k, w k ≠ 0) (hw_inj : ∀ k l, k ≠ l → w k ≠ w l)
    (hzw1 : ∀ i k, z i * w k ≠ 1) {t u : ℂ} (htzw : ∀ i k, 1 - t * z i * w k ≠ 0) :
    (∑ r ∈ Finset.range (m + 1),
        (-u) ^ r * t ^ r.choose 2 *
          ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
            (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t * z i - z j) / (z i - z j)) *
              ∏ i ∈ I, ∏ k : Fin n, (1 - z i * w k) / (1 - t * z i * w k)) =
      TauCeti.qPochhammer u t (m - n) *
        ∑ r ∈ Finset.range (n + 1),
          (-(t ^ (m - n) * u)) ^ r * t ^ r.choose 2 *
            ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              (∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (t * w k - w l) / (w k - w l)) *
                ∏ k ∈ K, ∏ i : Fin m, (1 - z i * w k) / (1 - t * z i * w k) := by
  let S_bad : Finset ℂ := Finset.univ.biUnion fun p : Fin m × Fin n ↦ {(z p.1 * w p.2)⁻¹}
  let U : Set ℂ := (S_bad : Set ℂ)ᶜ
  have hU_open : IsOpen U := (Finset.finite_toSet S_bad).isClosed.isOpen_compl
  have hU_conn : IsPreconnected U :=
    ((Finset.finite_toSet S_bad).countable.isConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  have hU_den : ∀ t' ∈ U, ∀ i : Fin m, ∀ k : Fin n, 1 - t' * z i * w k ≠ 0 := by
    intro t' ht' i k h0; apply ht'
    simp only [S_bad, Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion,
      Finset.mem_coe, Prod.exists, Finset.mem_singleton]
    refine ⟨i, k, Set.mem_univ (i, k), ?_⟩
    have hmul : t' * (z i * w k) = 1 := by linear_combination -h0
    exact eq_inv_of_mul_eq_one_left hmul
  have ht_mem : t ∈ U := fun h ↦ by
    simp only [S_bad, Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion,
      Finset.mem_coe, Prod.exists, Finset.mem_singleton] at h
    rcases h with ⟨i, k, _, hik⟩
    exact htzw i k (by rw [mul_assoc, hik, inv_mul_cancel₀ (mul_ne_zero (hz0 i) (hw0 k)), sub_self])
  let LHS (t' u' : ℂ) : ℂ := ∑ r ∈ Finset.range (m + 1),
    (-u') ^ r * t' ^ r.choose 2 *
      ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t' * z i - z j) / (z i - z j)) *
          ∏ i ∈ I, ∏ k : Fin n, (1 - z i * w k) / (1 - t' * z i * w k)
  let RHS (t' u' : ℂ) : ℂ := TauCeti.qPochhammer u' t' (m - n) *
    ∑ r ∈ Finset.range (n + 1),
      (-(t' ^ (m - n) * u')) ^ r * t' ^ r.choose 2 *
        ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (t' * w k - w l) / (w k - w l)) *
            ∏ k ∈ K, ∏ i : Fin m, (1 - z i * w k) / (1 - t' * z i * w k)
  change LHS t u = RHS t u
  have hdiff_L_t : ∀ u' : ℂ, DifferentiableOn ℂ (fun t' ↦ LHS t' u') U := fun u' ↦
    DifferentiableOn.fun_sum fun r _ ↦
      ((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul
        (DifferentiableOn.fun_sum fun I _ ↦
          (differentiableOn_finsetProd I _ fun i _ ↦ differentiableOn_finsetProd _ _ fun j _ ↦
            (((differentiableOn_id.mul_const (z i)).sub (differentiableOn_const (z j))).div_const
              (z i - z j))).mul
          (differentiableOn_finsetProd I _ fun i _ ↦ differentiableOn_finsetProd _ _ fun k _ ↦
            (differentiableOn_const (1 - z i * w k)).div
              ((differentiableOn_const 1).sub
                ((differentiableOn_id.mul_const (z i)).mul_const (w k)))
              (fun t' ht' ↦ hU_den t' ht' i k)))
  have hdiff_R_t : ∀ u' : ℂ, DifferentiableOn ℂ (fun t' ↦ RHS t' u') U := fun u' ↦ by
    have hqp : DifferentiableOn ℂ (fun t' : ℂ ↦ TauCeti.qPochhammer u' t' (m - n)) U := by
      simp_rw [TauCeti.qPochhammer_def]
      exact differentiableOn_finsetProd _ _ fun s _ ↦
        (differentiableOn_const 1).sub ((differentiableOn_const u').mul (differentiableOn_id.pow s))
    exact hqp.mul (DifferentiableOn.fun_sum fun r _ ↦
      ((((((differentiableOn_id.pow (m - n)).mul_const u').neg).pow r)).mul
        (differentiableOn_id.pow _)).mul
        (DifferentiableOn.fun_sum fun K _ ↦
          (differentiableOn_finsetProd K _ fun k _ ↦ differentiableOn_finsetProd _ _ fun l _ ↦
            (((differentiableOn_id.mul_const (w k)).sub (differentiableOn_const (w l))).div_const
              (w k - w l))).mul
          (differentiableOn_finsetProd K _ fun k _ ↦ differentiableOn_finsetProd _ _ fun i _ ↦
            (differentiableOn_const (1 - z i * w k)).div
              ((differentiableOn_const 1).sub
                ((differentiableOn_id.mul_const (z i)).mul_const (w k)))
              (fun t' ht' ↦ hU_den t' ht' i k))))
  have hdiff_L_u : ∀ t' : ℂ, Differentiable ℂ (fun u' ↦ LHS t' u') := fun t' ↦
    Differentiable.fun_sum fun r _ ↦
      (((differentiable_id.neg.pow r).mul_const (t' ^ r.choose 2)).mul_const _)
  have hdiff_R_u : ∀ t' : ℂ, Differentiable ℂ (fun u' ↦ RHS t' u') := fun t' ↦ by
    have hqp : Differentiable ℂ (fun u' : ℂ ↦ TauCeti.qPochhammer u' t' (m - n)) := by
      simp_rw [TauCeti.qPochhammer_def]
      exact differentiableOn_univ.mp (differentiableOn_finsetProd _ _ fun s _ ↦
        (differentiableOn_const 1).sub (differentiableOn_id.mul_const (t' ^ s)))
    exact hqp.mul (Differentiable.fun_sum fun r _ ↦
      ((((differentiable_const (t' ^ (m - n))).mul differentiable_id).neg.pow r).mul_const
        (t' ^ r.choose 2)).mul_const _)
  let s₁ := ∑ p : Fin m × Fin n, ‖z p.1 * w p.2‖
  let s₂ := ∑ p : Fin m × Fin n, ‖(z p.1 * w p.2)⁻¹‖
  let s₃ := ∑ p : Fin m × Fin m, ‖z p.2 / z p.1‖
  let s₄ := ∑ p : Fin n × Fin n, ‖w p.2 / w p.1‖
  have hs1 : 0 ≤ s₁ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hs2 : 0 ≤ s₂ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hs3 : 0 ≤ s₃ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hs4 : 0 ≤ s₄ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let M : ℝ := 1 + s₁ + s₂ + s₃ + s₄
  have hM1 : 1 ≤ M := by dsimp [M]; linarith
  have hMzw : ∀ i k, ‖z i * w k‖ ≤ M := fun i k ↦
    (Finset.single_le_sum (f := fun p : Fin m × Fin n ↦ ‖z p.1 * w p.2‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (i, k))).trans (by dsimp [M]; linarith)
  have hMzwi : ∀ i k, ‖(z i * w k)⁻¹‖ ≤ M := fun i k ↦
    (Finset.single_le_sum (f := fun p : Fin m × Fin n ↦ ‖(z p.1 * w p.2)⁻¹‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (i, k))).trans (by dsimp [M]; linarith)
  have hMz : ∀ i j, ‖z j / z i‖ ≤ M := fun i j ↦
    (Finset.single_le_sum (f := fun p : Fin m × Fin m ↦ ‖z p.2 / z p.1‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (i, j))).trans (by dsimp [M]; linarith)
  have hMw : ∀ k l, ‖w l / w k‖ ≤ M := fun k l ↦
    (Finset.single_le_sum (f := fun p : Fin n × Fin n ↦ ‖w p.2 / w p.1‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (k, l))).trans (by dsimp [M]; linarith)
  let δ : ℝ := (2 * M)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hδM : δ * M = 1 / 2 := by dsimp [δ]; field_simp [show M ≠ 0 by linarith]
  have hball_U : Metric.ball (0 : ℂ) δ ⊆ U := fun t' ht' hbad ↦ by
    simp only [S_bad, Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion,
      Finset.mem_coe, Prod.exists, Finset.mem_singleton] at hbad
    rcases hbad with ⟨i, k, _, hik⟩
    have h2 : ‖(z i * w k)⁻¹‖ < δ := hik ▸ (by simpa using Metric.mem_ball.mp ht')
    have h3 : ‖(z i * w k)⁻¹‖ * ‖z i * w k‖ = 1 := by
      rw [← norm_mul, inv_mul_cancel₀ (mul_ne_zero (hz0 i) (hw0 k)), norm_one]
    have h4 : ‖(z i * w k)⁻¹‖ * ‖z i * w k‖ < δ * M :=
      (mul_lt_mul_of_pos_right h2 (norm_pos_iff.mpr (mul_ne_zero (hz0 i) (hw0 k)))).trans_le
        (mul_le_mul_of_nonneg_left (hMzw i k) hδ_pos.le)
    linarith
  have ht_eq_ball : ∀ t' ∈ Metric.ball (0 : ℂ) δ, t' ≠ 0 → LHS t' u = RHS t' u := by
    intro t' ht' ht'0
    have ht'_norm : ‖t'‖ < δ := by simpa using Metric.mem_ball.mp ht'
    have ht'1 : ‖t'‖ < 1 := ht'_norm.trans_le (hδ_le_half.trans (by norm_num))
    have hM_mul : ‖t'‖ * M < 1 / 2 := by
      have h1 : ‖t'‖ * M < δ * M := mul_lt_mul_of_pos_right ht'_norm (by positivity); linarith
    have htp : ∀ s : ℕ, ‖t'‖ ^ (s + 1) ≤ ‖t'‖ := fun s ↦ by
      rw [pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht'1.le)
    have htzw' : ∀ i k, 1 - t' * z i * w k ≠ 0 := fun i k h0 ↦ by
      have h1 : ‖t' * z i * w k‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      have h2 : ‖t' * z i * w k‖ ≤ ‖t'‖ * M := by
        rw [mul_assoc, norm_mul]; exact mul_le_mul_of_nonneg_left (hMzw i k) (norm_nonneg _)
      linarith
    have htz_q : ∀ i j : Fin m, ∀ s : ℕ, 1 - t' * (z i)⁻¹ / (z j)⁻¹ * t' ^ s ≠ 0 :=
      fun i j s h0 ↦ by
        have h1 : ‖t' * (z i)⁻¹ / (z j)⁻¹ * t' ^ s‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
        have heq : t' * (z i)⁻¹ / (z j)⁻¹ * t' ^ s = t' ^ (s + 1) * (z j / z i) := by
          have hzi := hz0 i; have hzj := hz0 j; field_simp [hzi, hzj]; ring
        have h2 : ‖t' * (z i)⁻¹ / (z j)⁻¹ * t' ^ s‖ ≤ ‖t'‖ * M := by
          rw [heq, norm_mul, norm_pow]
          exact mul_le_mul (htp s) (hMz i j) (norm_nonneg _) (norm_nonneg _)
        linarith
    have htw_q : ∀ k l : Fin n, ∀ s : ℕ, 1 - t' * (t' * w k)⁻¹ / (t' * w l)⁻¹ * t' ^ s ≠ 0 :=
      fun k l s h0 ↦ by
        have h1 : ‖t' * (t' * w k)⁻¹ / (t' * w l)⁻¹ * t' ^ s‖ = 1 := by
          rw [← sub_eq_zero.mp h0, norm_one]
        have heq : t' * (t' * w k)⁻¹ / (t' * w l)⁻¹ * t' ^ s = t' ^ (s + 1) * (w l / w k) := by
          have hwk := hw0 k; have hwl := hw0 l; field_simp [ht'0, hwk, hwl]; ring
        have h2 : ‖t' * (t' * w k)⁻¹ / (t' * w l)⁻¹ * t' ^ s‖ ≤ ‖t'‖ * M := by
          rw [heq, norm_mul, norm_pow]
          exact mul_le_mul (htp s) (hMw k l) (norm_nonneg _) (norm_nonneg _)
        linarith
    have hzw_q : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, 1 - (z i)⁻¹ * (t' * w k)⁻¹ * t' ^ s ≠ 0 :=
      fun i k s h0 ↦ by
        rcases s with _ | _ | s''
        · have h1 : ‖(z i)⁻¹ * (t' * w k)⁻¹ * t' ^ 0‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
          have heq : (z i)⁻¹ * (t' * w k)⁻¹ * t' ^ 0 = (z i * w k)⁻¹ / t' := by
            rw [pow_zero, mul_one, mul_inv, mul_inv, div_eq_mul_inv]; ring
          rw [heq, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr ht'0)] at h1
          have hlt : 1 ≤ ‖t'‖ * M := by
            calc (1 : ℝ) = ‖(z i * w k)⁻¹‖ * ‖z i * w k‖ := by
                  rw [← norm_mul, inv_mul_cancel₀ (mul_ne_zero (hz0 i) (hw0 k)), norm_one]
              _ = ‖t'‖ * ‖z i * w k‖ := by rw [h1]
              _ ≤ ‖t'‖ * M := mul_le_mul_of_nonneg_left (hMzw i k) (norm_nonneg _)
          linarith
        · apply hzw1 i k
          have heq : (z i)⁻¹ * (t' * w k)⁻¹ * t' ^ 1 = (z i * w k)⁻¹ := by
            rw [pow_one, mul_inv]; field_simp [ht'0, hz0 i, hw0 k]
          rw [heq, sub_eq_zero] at h0; exact inv_injective (by rw [inv_one, ← h0])
        · have h1 : ‖(z i)⁻¹ * (t' * w k)⁻¹ * t' ^ (s'' + 2)‖ = 1 := by
            rw [← sub_eq_zero.mp h0, norm_one]
          have heq : (z i)⁻¹ * (t' * w k)⁻¹ * t' ^ (s'' + 2) = t' ^ (s'' + 1) * (z i * w k)⁻¹ := by
            have hzi := hz0 i; have hwk := hw0 k
            rw [pow_succ', mul_inv]; field_simp [ht'0, hzi, hwk]
          have h2 : ‖(z i)⁻¹ * (t' * w k)⁻¹ * t' ^ (s'' + 2)‖ ≤ ‖t'‖ * M := by
            rw [heq, norm_mul, norm_pow]
            exact mul_le_mul (htp s'') (hMzwi i k) (norm_nonneg _) (norm_nonneg _)
          linarith
    have heq_small : ∀ u' : ℂ, ‖u'‖ < 1 → LHS t' u' = RHS t' u' := fun u' hu' ↦
      kajihara_inv_sum_eq ht'0 ht'1 hz0 hw0 hz_inj hw_inj
        (fun i j ↦ by simpa using htz_q i j 0) (fun k l ↦ by simpa using htw_q k l 0)
        htzw' htz_q htw_q hzw_q hu' hnm
    have han_u : AnalyticOnNhd ℂ (fun u' ↦ LHS t' u' - RHS t' u') Set.univ :=
      ((hdiff_L_u t').sub (hdiff_R_u t')).differentiableOn.analyticOnNhd isOpen_univ
    have hev_u : (fun u' ↦ LHS t' u' - RHS t' u') =ᶠ[nhds 0] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with u' hu'
      exact sub_eq_zero.mpr (heq_small u' (by simpa using Metric.mem_ball.mp hu'))
    exact sub_eq_zero.mp (han_u.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      convex_univ.isPreconnected (Set.mem_univ 0) hev_u (Set.mem_univ u))
  have han_t : AnalyticOnNhd ℂ (fun t' ↦ LHS t' u - RHS t' u) U :=
    ((hdiff_L_t u).sub (hdiff_R_t u)).analyticOnNhd hU_open
  let t₁ : ℂ := ((δ / 2 : ℝ) : ℂ)
  have ht₁0 : t₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have ht₁_ball : t₁ ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg (by positivity)]; linarith
  have hev_t₁ : (fun t' ↦ LHS t' u - RHS t' u) =ᶠ[nhds t₁] 0 := by
    have hmem : Metric.ball (0 : ℂ) δ ∩ {(0 : ℂ)}ᶜ ∈ nhds t₁ :=
      (Metric.isOpen_ball.inter isOpen_compl_singleton).mem_nhds ⟨ht₁_ball, ht₁0⟩
    filter_upwards [hmem] with t' ⟨ht'b, ht'0⟩; exact sub_eq_zero.mpr (ht_eq_ball t' ht'b ht'0)
  exact sub_eq_zero.mp (han_t.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hU_conn (hball_U ht₁_ball) hev_t₁ ht_mem)

/-- **Trigonometric kernel identity `(DD)`** for ranks $m \ge n$:
$$\mathcal{D}^z(u)\,\Pi(z; w) = (u; t)_{m-n}\,\mathcal{D}^w(t^{m-n} u)\,\Pi(z; w).$$ -/
theorem trigCauchyKernel_DD_eq {m n : ℕ} (hnm : n ≤ m) {q t u : ℂ} (hq1 : ‖q‖ < 1)
    (z : MultRegularShiftLocus m q) (w : MultRegularShiftLocus n q)
    (hzw : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, z.1 i * w.1 k * q ^ s ≠ 1)
    (htzw : ∀ i : Fin m, ∀ k : Fin n, 1 - t * z.1 i * w.1 k ≠ 0) :
    (∑ r ∈ Finset.range (m + 1),
        (-u) ^ r * ShiftDiffOp.evalHom (trigRuijsenaarsOp m q t r)
          (fun z' ↦ trigCauchyKernel q t z'.1 w.1) z) =
      TauCeti.qPochhammer u t (m - n) *
        ∑ r ∈ Finset.range (n + 1),
          (-(t ^ (m - n) * u)) ^ r * ShiftDiffOp.evalHom (trigRuijsenaarsOp n q t r)
            (fun w' ↦ trigCauchyKernel q t z.1 w'.1) w := by
  have hz0 : ∀ i, z.1 i ≠ 0 := fun i ↦ MultRegularShiftLocus.coord_ne_zero z i
  have hw0 : ∀ k, w.1 k ≠ 0 := fun k ↦ MultRegularShiftLocus.coord_ne_zero w k
  have hz_inj : ∀ i j, i ≠ j → z.1 i ≠ z.1 j := fun i j hij ↦
    sub_ne_zero.mp (MultRegularShiftLocus.sub_ne_zero z hij)
  have hw_inj : ∀ k l, k ≠ l → w.1 k ≠ w.1 l := fun k l hkl ↦
    sub_ne_zero.mp (MultRegularShiftLocus.sub_ne_zero w hkl)
  have hzw1 : ∀ i k, z.1 i * w.1 k ≠ 1 := fun i k ↦ by simpa using hzw i k 0
  have hL_eval : ∀ r : ℕ, ShiftDiffOp.evalHom (trigRuijsenaarsOp m q t r)
      (fun z' ↦ trigCauchyKernel q t z'.1 w.1) z =
      t ^ r.choose 2 *
        (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t * z.1 i - z.1 j) / (z.1 i - z.1 j)) *
            ∏ i ∈ I, ∏ k : Fin n, (1 - z.1 i * w.1 k) / (1 - t * z.1 i * w.1 k)) *
        trigCauchyKernel q t z.1 w.1 := fun r ↦ by
    rw [evalHom_trigRuijsenaarsOp_apply]
    have hterm : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        trigRuijsenaarsCoeff t q I z *
            trigCauchyKernel q t (multQShiftPoint z (indicatorVec I)).1 w.1 =
          t ^ r.choose 2 *
            ((∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t * z.1 i - z.1 j) / (z.1 i - z.1 j)) *
              ∏ i ∈ I, ∏ k : Fin n, (1 - z.1 i * w.1 k) / (1 - t * z.1 i * w.1 k)) *
            trigCauchyKernel q t z.1 w.1 := fun I hI ↦ by
      have hcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
      have hshift := trigCauchyKernel_multQShiftPoint_left hq1 z w.1 (indicatorVec I) hzw
        fun i k s hs ↦ by
          have hi : s = 0 ∧ i ∈ I := by
            by_cases hm : i ∈ I
            · rw [indicatorVec_apply_of_mem hm] at hs; exact ⟨by omega, hm⟩
            · rw [indicatorVec_apply_of_notMem hm] at hs; omega
          rw [hi.1, pow_zero, mul_one]; exact fun h1 ↦ htzw i k (by rw [h1, sub_self])
      have hpoch_I : (∏ i : Fin m, ∏ k : Fin n,
            TauCeti.qPochhammer (z.1 i * w.1 k) q (indicatorVec I i) /
              TauCeti.qPochhammer (t * z.1 i * w.1 k) q (indicatorVec I i)) =
          ∏ i ∈ I, ∏ k : Fin n, (1 - z.1 i * w.1 k) / (1 - t * z.1 i * w.1 k) := by
        have hstep : ∀ i : Fin m, (∏ k : Fin n,
            TauCeti.qPochhammer (z.1 i * w.1 k) q (indicatorVec I i) /
              TauCeti.qPochhammer (t * z.1 i * w.1 k) q (indicatorVec I i)) =
            if i ∈ I then ∏ k : Fin n, (1 - z.1 i * w.1 k) / (1 - t * z.1 i * w.1 k) else 1 :=
          fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]
        simp_rw [hstep, Finset.prod_ite_mem, Finset.univ_inter]
      rw [trigRuijsenaarsCoeff_apply, hcard, hshift, hpoch_I]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.mul_sum]
  have hR_eval : ∀ r : ℕ, ShiftDiffOp.evalHom (trigRuijsenaarsOp n q t r)
      (fun w' ↦ trigCauchyKernel q t z.1 w'.1) w =
      t ^ r.choose 2 *
        (∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (t * w.1 k - w.1 l) / (w.1 k - w.1 l)) *
            ∏ k ∈ K, ∏ i : Fin m, (1 - z.1 i * w.1 k) / (1 - t * z.1 i * w.1 k)) *
        trigCauchyKernel q t z.1 w.1 := fun r ↦ by
    rw [evalHom_trigRuijsenaarsOp_apply]
    have hterm : ∀ K ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        trigRuijsenaarsCoeff t q K w *
            trigCauchyKernel q t z.1 (multQShiftPoint w (indicatorVec K)).1 =
          t ^ r.choose 2 *
            ((∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (t * w.1 k - w.1 l) / (w.1 k - w.1 l)) *
              ∏ k ∈ K, ∏ i : Fin m, (1 - z.1 i * w.1 k) / (1 - t * z.1 i * w.1 k)) *
            trigCauchyKernel q t z.1 w.1 := fun K hK ↦ by
      have hcard : K.card = r := (Finset.mem_powersetCard.mp hK).2
      have hshift := trigCauchyKernel_multQShiftPoint_right hq1 z.1 w (indicatorVec K) hzw
        fun i k s hs ↦ by
          have hk : s = 0 ∧ k ∈ K := by
            by_cases hm : k ∈ K
            · rw [indicatorVec_apply_of_mem hm] at hs; exact ⟨by omega, hm⟩
            · rw [indicatorVec_apply_of_notMem hm] at hs; omega
          rw [hk.1, pow_zero, mul_one]; exact fun h1 ↦ htzw i k (by rw [h1, sub_self])
      have hpoch_K : (∏ k : Fin n, ∏ i : Fin m,
            TauCeti.qPochhammer (z.1 i * w.1 k) q (indicatorVec K k) /
              TauCeti.qPochhammer (t * z.1 i * w.1 k) q (indicatorVec K k)) =
          ∏ k ∈ K, ∏ i : Fin m, (1 - z.1 i * w.1 k) / (1 - t * z.1 i * w.1 k) := by
        have hstep : ∀ k : Fin n, (∏ i : Fin m,
            TauCeti.qPochhammer (z.1 i * w.1 k) q (indicatorVec K k) /
              TauCeti.qPochhammer (t * z.1 i * w.1 k) q (indicatorVec K k)) =
            if k ∈ K then ∏ i : Fin m, (1 - z.1 i * w.1 k) / (1 - t * z.1 i * w.1 k) else 1 :=
          fun k ↦ by by_cases hk : k ∈ K <;> simp [hk]
        simp_rw [hstep, Finset.prod_ite_mem, Finset.univ_inter]
      rw [trigRuijsenaarsCoeff_apply, hcard, hshift, hpoch_K]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.mul_sum]
  simp_rw [hL_eval, hR_eval, ← mul_assoc, ← Finset.sum_mul]
  have hpoly := trigCauchyKernel_DD_poly_eq hnm hz0 hz_inj hw0 hw_inj hzw1 (u := u) htzw
  rw [← mul_assoc]
  exact congrArg (· * trigCauchyKernel q t z.1 w.1) hpoly

/-! ### 4. The $(HH)$ kernel identity -/

private lemma trigHigherOp_trigCauchyKernel_term_eq {m n : ℕ} {q t : ℂ} (hq1 : ‖q‖ < 1)
    (ht0 : t ≠ 0) (z : MultRegularShiftLocus m q) (w : Fin n → ℂ)
    (hzw : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, z.1 i * w k * q ^ s ≠ 1)
    (htzw : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, t * z.1 i * w k * q ^ s ≠ 1)
    (μ : Fin m → ℕ) :
    trigHigherCoeff q t μ z * trigCauchyKernel q t (multQShiftPoint z μ).1 w =
      kajiharaTrigTerm q z.1 (fun _ ↦ t) (fun k ↦ t * w k) (fun _ ↦ t) μ *
        trigCauchyKernel q t z.1 w := by
  rw [trigCauchyKernel_multQShiftPoint_left hq1 z w μ hzw (fun i k s _ ↦ htzw i k s),
    trigHigherCoeff_apply, kajiharaTrigTerm_def]
  have hprod : (∏ i : Fin m, ∏ k : Fin n,
        TauCeti.qPochhammer (z.1 i * (t * w k) / t) q (μ i) /
          TauCeti.qPochhammer (z.1 i * (t * w k)) q (μ i)) =
      ∏ i : Fin m, ∏ k : Fin n,
        TauCeti.qPochhammer (z.1 i * w k) q (μ i) /
          TauCeti.qPochhammer (t * z.1 i * w k) q (μ i) :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ by
      rw [show z.1 i * (t * w k) / t = z.1 i * w k by field_simp [ht0],
        show z.1 i * (t * w k) = t * z.1 i * w k by ring]
  rw [hprod]; ring

/-- Convergence of the higher-order operator generating series on the trigonometric Cauchy kernel
$\mathcal{H}^z(u)\,\Pi(z; w)$ for $\|q\| < 1$ and $\|u\| < 1$. -/
theorem summable_trigHigherOp_trigCauchyKernel {m n : ℕ} {q t u : ℂ} (hq1 : ‖q‖ < 1)
    (ht0 : t ≠ 0) (hu1 : ‖u‖ < 1) (z : MultRegularShiftLocus m q) (w : Fin n → ℂ)
    (hzw : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, z.1 i * w k * q ^ s ≠ 1)
    (htzw : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, t * z.1 i * w k * q ^ s ≠ 1) :
    Summable fun l : ℕ ↦
      u ^ l * ShiftDiffOp.evalHom (trigHigherOp m q t l)
        (fun z' ↦ trigCauchyKernel q t z'.1 w) z := by
  have hz_q := multRegularShiftLocus_q_div_ne_zero hq1 z
  have hzw_q : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, 1 - z.1 i * (t * w k) * q ^ s ≠ 0 :=
    fun i k s h0 ↦ htzw i k s (by
      rw [show t * z.1 i * w k * q ^ s = z.1 i * (t * w k) * q ^ s by ring]
      exact (sub_eq_zero.mp h0).symm)
  have hs := (summable_degree_kajiharaTrigTerm hq1 hu1 (fun _ ↦ t) (fun _ ↦ t) hz_q hzw_q).mul_right
    (trigCauchyKernel q t z.1 w)
  refine hs.congr fun l ↦ ?_
  rw [evalHom_trigHigherOp_apply, mul_assoc (u ^ l), Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [← trigHigherOp_trigCauchyKernel_term_eq hq1 ht0 z w hzw htzw μ]

/-- **Trigonometric kernel identity `(HH)`** for ranks $m \ge n$:
$$\mathcal{H}^z(u)\,\Pi(z; w) = \frac{(t^{m-n} u; q)_\infty}{(u; q)_\infty}\,
\mathcal{H}^w(t^{m-n} u)\,\Pi(z; w).$$ -/
theorem trigCauchyKernel_HH_eq {m n : ℕ} (hnm : n ≤ m) {q t u : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ht0 : t ≠ 0) (hu1 : ‖u‖ < 1) (hum : ‖t ^ (m - n) * u‖ < 1)
    (z : MultRegularShiftLocus m q) (w : MultRegularShiftLocus n q)
    (hzw : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, z.1 i * w.1 k * q ^ s ≠ 1)
    (htzw : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, t * z.1 i * w.1 k * q ^ s ≠ 1) :
    (∑' l : ℕ, u ^ l * ShiftDiffOp.evalHom (trigHigherOp m q t l)
        (fun z' ↦ trigCauchyKernel q t z'.1 w.1) z) =
      (TauCeti.qPochhammerInf (t ^ (m - n) * u) q / TauCeti.qPochhammerInf u q) *
        ∑' l : ℕ, (t ^ (m - n) * u) ^ l * ShiftDiffOp.evalHom (trigHigherOp n q t l)
          (fun w' ↦ trigCauchyKernel q t z.1 w'.1) w := by
  let zK : Fin m → ℂ := z.1
  let wK : Fin n → ℂ := fun k ↦ t * w.1 k
  let aK : Fin m → ℂ := fun _ ↦ t
  let bK : Fin n → ℂ := fun _ ↦ t
  let uK : ℂ := t ^ m * u
  have hz0 : ∀ i, zK i ≠ 0 := fun i ↦ MultRegularShiftLocus.coord_ne_zero z i
  have hw0 : ∀ k, wK k ≠ 0 := fun k ↦ mul_ne_zero ht0 (MultRegularShiftLocus.coord_ne_zero w k)
  have hz_inj : ∀ i j, i ≠ j → zK i ≠ zK j := fun i j hij ↦
    sub_ne_zero.mp (MultRegularShiftLocus.sub_ne_zero z hij)
  have hw_inj : ∀ k l, k ≠ l → wK k ≠ wK l := fun k l hkl h ↦
    (MultRegularShiftLocus.sub_ne_zero w hkl) (sub_eq_zero.mpr (mul_left_cancel₀ ht0 h))
  have hz_q := multRegularShiftLocus_q_div_ne_zero hq1 z
  have hw_q : ∀ k l : Fin n, ∀ s : ℕ, 1 - q * wK k / wK l * q ^ s ≠ 0 := fun k l s h0 ↦ by
    have hdiv : wK k / wK l = w.1 k / w.1 l := by dsimp only [wK]; rw [mul_div_mul_left _ _ ht0]
    rw [mul_div_assoc, hdiv, ← mul_div_assoc] at h0
    exact multRegularShiftLocus_q_div_ne_zero hq1 w k l s h0
  have hzw_q : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, 1 - zK i * wK k * q ^ s ≠ 0 := fun i k s h0 ↦ by
    apply htzw i k s
    rw [show t * z.1 i * w.1 k * q ^ s = zK i * wK k * q ^ s by dsimp only [zK, wK]; ring]
    exact (sub_eq_zero.mp h0).symm
  have huα : uK / ∏ j : Fin m, aK j = u := by
    dsimp only [uK, aK]
    rw [Finset.prod_const, Finset.card_fin, mul_div_cancel_left₀ _ (pow_ne_zero m ht0)]
  have huβ : uK / ∏ l : Fin n, bK l = t ^ (m - n) * u := by
    dsimp only [uK, bK]
    rw [Finset.prod_const, Finset.card_fin]
    have hpow : t ^ m = t ^ (m - n) * t ^ n := by rw [← pow_add, Nat.sub_add_cancel hnm]
    rw [hpow, mul_assoc, mul_comm (t ^ n) u, ← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero n ht0)]
  have huα_lt : ‖uK / ∏ j : Fin m, aK j‖ < 1 := by rwa [huα]
  have huβ_lt : ‖uK / ∏ l : Fin n, bK l‖ < 1 := by rwa [huβ]
  have hkaj := kajihara_euler_transformation_degree hq0 hq1 hz0 (fun _ ↦ ht0) hw0 (fun _ ↦ ht0)
    hz_inj hz_q hw_inj hw_q hzw_q huα_lt huβ_lt
  rw [huα, huβ] at hkaj
  have hL_eq : (∑' l : ℕ, u ^ l * ShiftDiffOp.evalHom (trigHigherOp m q t l)
        (fun z' ↦ trigCauchyKernel q t z'.1 w.1) z) =
      (∑' l : ℕ, u ^ l * ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l,
        kajiharaTrigTerm q zK aK wK bK μ) * trigCauchyKernel q t z.1 w.1 := by
    rw [← tsum_mul_right]; refine tsum_congr fun l ↦ ?_
    rw [evalHom_trigHigherOp_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [trigHigherOp_trigCauchyKernel_term_eq hq1 ht0 z w.1 hzw htzw μ]; ring
  have hR_eq : (∑' l : ℕ, (t ^ (m - n) * u) ^ l * ShiftDiffOp.evalHom (trigHigherOp n q t l)
        (fun w' ↦ trigCauchyKernel q t z.1 w'.1) w) =
      (∑' l : ℕ, (t ^ (m - n) * u) ^ l * ∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag l,
        kajiharaTrigTerm q wK bK zK aK ν) * trigCauchyKernel q t z.1 w.1 := by
    rw [← tsum_mul_right]; refine tsum_congr fun l ↦ ?_
    rw [evalHom_trigHigherOp_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hsym : trigHigherCoeff q t ν w * trigCauchyKernel q t z.1 (multQShiftPoint w ν).1 =
        kajiharaTrigTerm q wK bK zK aK ν * trigCauchyKernel q t z.1 w.1 := by
      have hzw_sym : ∀ k : Fin n, ∀ i : Fin m, ∀ s : ℕ, w.1 k * z.1 i * q ^ s ≠ 1 :=
        fun k i s ↦ by rw [mul_comm (w.1 k) (z.1 i)]; exact hzw i k s
      have htzw_sym : ∀ k : Fin n, ∀ i : Fin m, ∀ s : ℕ, t * w.1 k * z.1 i * q ^ s ≠ 1 :=
        fun k i s ↦ by rw [mul_right_comm t (w.1 k) (z.1 i)]; exact htzw i k s
      have hsub := trigHigherOp_trigCauchyKernel_term_eq hq1 ht0 w z.1 hzw_sym htzw_sym ν
      rw [trigCauchyKernel_symm q t _ z.1, trigCauchyKernel_symm q t w.1 z.1] at hsub
      convert hsub using 2
      rw [kajiharaTrigTerm_def, kajiharaTrigTerm_def]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun l _ ↦ ?_
        dsimp only [wK]; field_simp [ht0]
      · refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun l _ ↦ ?_
        dsimp only [wK, bK]
        rw [show t * (t * w.1 k) / (t * w.1 l) = t * w.1 k / w.1 l by
            rw [mul_div_assoc t, mul_div_mul_left _ _ ht0, ← mul_div_assoc],
          show q * (t * w.1 k) / (t * w.1 l) = q * w.1 k / w.1 l by
            rw [mul_div_assoc q, mul_div_mul_left _ _ ht0, ← mul_div_assoc]]
      · refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [wK, zK, aK]; ring_nf
    rw [hsym]; ring
  rw [hL_eq, hR_eq]
  have hL_ne : TauCeti.qPochhammerInf u q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hu1
  have hdiv := congrArg (· / TauCeti.qPochhammerInf u q) hkaj
  rw [mul_div_cancel_left₀ _ hL_ne] at hdiv
  have hmul := congrArg (· * trigCauchyKernel q t z.1 w.1) hdiv
  rw [hmul]; field_simp [hL_ne]; ring

end Papers.arxiv_2012_03135
