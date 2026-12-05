module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Hideki Fukushima-Kimura, Satoshi
   Handa, Katsuhiro Kamakura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai, "Mixing time
   and simulated annealing for the stochastic cellular automata", arXiv:2007.11287 (v5),
   https://arxiv.org/abs/2007.11287. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_11287.Defs
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Diagonal Minimum and Ground-State Characterization of the Extended Hamiltonian

This module proves that under the pinning-parameter condition `SatisfiesPinningCondition`,
the bipartite extended Hamiltonian $\tilde H(\sigma, \tau)$ attains its global minimum on the
diagonal $\sigma = \tau$, with diagonal minimizer set equal to `groundStates J h`, and
characterizes all off-diagonal minimizing pairs $(\sigma, \tau)$.

## Main declarations

* `Papers.arxiv_2007_11287.spinMid`, `Papers.arxiv_2007_11287.spinHalfDiff`,
  `Papers.arxiv_2007_11287.midConfig`: midpoint, half-difference, and randomized midpoint
  interpolation between two spin configurations $\sigma, \tau$.
* `Papers.arxiv_2007_11287.avg_isingHamiltonian_midConfig`,
  `Papers.arxiv_2007_11287.extendedHamiltonian_eq_avg_midConfig_add`: quadratic midpoint /
  half-difference decomposition of $\tilde H(\sigma, \tau)$.
* `Papers.arxiv_2007_11287.quadForm_neg_eq_zero_of_isEmpty`,
  `Papers.arxiv_2007_11287.quadForm_neg_le_sSup_spectrum`: empty-domain vanishing and
  Rayleigh-quotient spectral upper bound for $-J$ on symmetric coupling matrices.
* `Papers.arxiv_2007_11287.half_quadForm_neg_le_pinning_sq`: pinning-parameter quadratic
  domination inequality.
* `Papers.arxiv_2007_11287.minExtendedHamiltonian`,
  `Papers.arxiv_2007_11287.minExtendedHamiltonian_eq_diag`,
  `Papers.arxiv_2007_11287.diag_argmin_extendedHamiltonian_eq_groundStates`,
  `Papers.arxiv_2007_11287.extendedHamiltonian_eq_min_iff`: diagonal minimum identity and
  exact characterization of global minimizers of $\tilde H$.

## Source correspondence

`sca.tex` (`arXiv:2007.11287v5`):
* Eqs. (1.13)–(1.16): diagonal minimum
  identity $\min_{\sigma, \tau} \tilde H(\sigma, \tau) = \min_\sigma \tilde H(\sigma, \sigma)$,
  ground-state diagonal argmin equality $\arg\min_\sigma \tilde H(\sigma, \sigma) = \mathrm{GS}$,
  and exact characterization of all global minimizers (including decoupled zero-field zero-pinning
  sites; see `README.md#formalization-notes`).
-/

public section

open scoped BigOperators Matrix InnerProductSpace
open Finset ProbabilityTheory

namespace Papers.arxiv_2007_11287

section MidpointDecomposition

variable {V : Type*}

/-- Midpoint spin variable $z_x = (\sigma_x + \tau_x) / 2$. -/
noncomputable def spinMid (σ τ : V → Bool) (x : V) : ℝ :=
  (isingSpin (σ x) + isingSpin (τ x)) / 2

lemma spinMid_def (σ τ : V → Bool) (x : V) :
    spinMid σ τ x = (isingSpin (σ x) + isingSpin (τ x)) / 2 := by
  unfold spinMid; rfl

@[simp]
lemma spinMid_apply (σ τ : V → Bool) (x : V) :
    spinMid σ τ x = (isingSpin (σ x) + isingSpin (τ x)) / 2 := by
  unfold spinMid; rfl

/-- Half-difference spin variable $w_x = (\sigma_x - \tau_x) / 2$. -/
noncomputable def spinHalfDiff (σ τ : V → Bool) (x : V) : ℝ :=
  (isingSpin (σ x) - isingSpin (τ x)) / 2

lemma spinHalfDiff_def (σ τ : V → Bool) (x : V) :
    spinHalfDiff σ τ x = (isingSpin (σ x) - isingSpin (τ x)) / 2 := by
  unfold spinHalfDiff; rfl

@[simp]
lemma spinHalfDiff_apply (σ τ : V → Bool) (x : V) :
    spinHalfDiff σ τ x = (isingSpin (σ x) - isingSpin (τ x)) / 2 := by
  unfold spinHalfDiff; rfl

lemma isingSpin_eq_spinMid_add_spinHalfDiff (σ τ : V → Bool) (x : V) :
    isingSpin (σ x) = spinMid σ τ x + spinHalfDiff σ τ x := by
  simp only [spinMid_apply, spinHalfDiff_apply]
  ring

lemma isingSpin_eq_spinMid_sub_spinHalfDiff (σ τ : V → Bool) (x : V) :
    isingSpin (τ x) = spinMid σ τ x - spinHalfDiff σ τ x := by
  simp only [spinMid_apply, spinHalfDiff_apply]
  ring

lemma spinMid_mul_spinHalfDiff (σ τ : V → Bool) (x : V) :
    spinMid σ τ x * spinHalfDiff σ τ x = 0 := by
  simp only [spinMid_apply, spinHalfDiff_apply]
  calc ((isingSpin (σ x) + isingSpin (τ x)) / 2) *
        ((isingSpin (σ x) - isingSpin (τ x)) / 2)
      = (isingSpin (σ x) ^ 2 - isingSpin (τ x) ^ 2) / 4 := by ring
    _ = (1 - 1) / 4 := by rw [isingSpin_sq, isingSpin_sq]
    _ = 0 := by norm_num

lemma spinMid_sq_add_spinHalfDiff_sq (σ τ : V → Bool) (x : V) :
    spinMid σ τ x ^ 2 + spinHalfDiff σ τ x ^ 2 = 1 := by
  simp only [spinMid_apply, spinHalfDiff_apply]
  calc ((isingSpin (σ x) + isingSpin (τ x)) / 2) ^ 2 +
        ((isingSpin (σ x) - isingSpin (τ x)) / 2) ^ 2
      = (isingSpin (σ x) ^ 2 + isingSpin (τ x) ^ 2) / 2 := by ring
    _ = (1 + 1) / 2 := by rw [isingSpin_sq, isingSpin_sq]
    _ = 1 := by norm_num

lemma spinHalfDiff_mem_trichotomy (σ τ : V → Bool) (x : V) :
    spinHalfDiff σ τ x = 0 ∨ spinHalfDiff σ τ x = 1 ∨ spinHalfDiff σ τ x = -1 := by
  simp only [spinHalfDiff_apply]
  cases σ x <;> cases τ x <;> simp [isingSpin_true, isingSpin_false]; norm_num

lemma spinHalfDiff_eq_zero_iff (σ τ : V → Bool) (x : V) :
    spinHalfDiff σ τ x = 0 ↔ σ x = τ x := by
  simp only [spinHalfDiff_apply]
  cases σ x <;> cases τ x <;> simp [isingSpin_true, isingSpin_false]; norm_num

lemma spinHalfDiff_sq_of_ne (σ τ : V → Bool) {x : V} (hx : σ x ≠ τ x) :
    spinHalfDiff σ τ x ^ 2 = 1 := by
  rcases spinHalfDiff_mem_trichotomy σ τ x with h0 | h1 | hm1
  · exact absurd ((spinHalfDiff_eq_zero_iff σ τ x).mp h0) hx
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

lemma abs_spinHalfDiff_eq_sq (σ τ : V → Bool) (x : V) :
    |spinHalfDiff σ τ x| = spinHalfDiff σ τ x ^ 2 := by
  rcases spinHalfDiff_mem_trichotomy σ τ x with h0 | h1 | hm1
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

lemma abs_spinHalfDiff_le_one (σ τ : V → Bool) (x : V) :
    |spinHalfDiff σ τ x| ≤ 1 := by
  rcases spinHalfDiff_mem_trichotomy σ τ x with h0 | h1 | hm1
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

lemma abs_spinHalfDiff_mul_le_sq (σ τ : V → Bool) (x y : V) :
    |spinHalfDiff σ τ x| * |spinHalfDiff σ τ y| ≤ spinHalfDiff σ τ x ^ 2 := by
  calc |spinHalfDiff σ τ x| * |spinHalfDiff σ τ y|
      ≤ |spinHalfDiff σ τ x| * 1 :=
        mul_le_mul_of_nonneg_left (abs_spinHalfDiff_le_one σ τ y) (abs_nonneg _)
    _ = |spinHalfDiff σ τ x| := mul_one _
    _ = spinHalfDiff σ τ x ^ 2 := abs_spinHalfDiff_eq_sq σ τ x

/-- Midpoint interpolation configuration agreeing with `σ` where `σ x = τ x` and taking
`η x` where `σ x ≠ τ x`. -/
def midConfig (σ τ η : V → Bool) (x : V) : Bool :=
  if σ x = τ x then σ x else η x

lemma midConfig_def (σ τ η : V → Bool) (x : V) :
    midConfig σ τ η x = if σ x = τ x then σ x else η x := by
  unfold midConfig; rfl

@[simp]
lemma midConfig_apply (σ τ η : V → Bool) (x : V) :
    midConfig σ τ η x = if σ x = τ x then σ x else η x := by
  unfold midConfig; rfl

lemma midConfig_left (σ τ : V → Bool) : midConfig σ τ σ = σ := by
  ext x
  simp

lemma midConfig_right (σ τ : V → Bool) : midConfig σ τ τ = τ := by
  ext x
  simp only [midConfig_apply]
  split_ifs with h
  · exact h
  · rfl

lemma midConfig_isingFlipSite [DecidableEq V] (σ τ η : V → Bool) {x : V} (hx : σ x ≠ τ x) :
    midConfig σ τ (isingFlipSite η x) = isingFlipSite (midConfig σ τ η) x := by
  ext v
  by_cases hv : v = x
  · subst hv
    simp [midConfig_apply, hx, isingFlipSite_same]
  · simp [midConfig_apply, isingFlipSite_ne _ hv]

private lemma isingSpin_midConfig_eq (σ τ η : V → Bool) (x : V) :
    isingSpin (midConfig σ τ η x) =
      spinMid σ τ x + (if σ x = τ x then (0 : ℝ) else 1) * isingSpin (η x) := by
  simp only [midConfig_apply, spinMid_apply]
  cases σ x <;> cases τ x <;> simp [isingSpin_true, isingSpin_false]

private def flipSiteFn [DecidableEq V] (x : V) (η : V → Bool) : V → Bool :=
  isingFlipSite η x

private lemma flipSiteFn_involutive [DecidableEq V] (x : V) :
    Function.Involutive (flipSiteFn x) :=
  fun η ↦ isingFlipSite_isingFlipSite η x

private lemma sum_isingSpin_eq_zero [Fintype V] [DecidableEq V] (x : V) :
    ∑ η : V → Bool, isingSpin (η x) = 0 := by
  let e : (V → Bool) ≃ (V → Bool) :=
    Equiv.ofBijective (flipSiteFn x) (flipSiteFn_involutive x).bijective
  have hsum : ∑ η : V → Bool, isingSpin (η x) = -(∑ η : V → Bool, isingSpin (η x)) := by
    calc ∑ η : V → Bool, isingSpin (η x)
        = ∑ η : V → Bool, isingSpin (e η x) := (Equiv.sum_comp e _).symm
      _ = ∑ η : V → Bool, -isingSpin (η x) := by
          refine sum_congr rfl fun η _ ↦ ?_
          simp [e, flipSiteFn, isingFlipSite_same, isingSpin_not]
      _ = -(∑ η : V → Bool, isingSpin (η x)) :=
          sum_neg_distrib (f := fun (η : V → Bool) ↦ isingSpin (η x))
  linarith

private lemma sum_isingSpin_mul_eq_zero [Fintype V] [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    ∑ η : V → Bool, isingSpin (η x) * isingSpin (η y) = 0 := by
  let e : (V → Bool) ≃ (V → Bool) :=
    Equiv.ofBijective (flipSiteFn x) (flipSiteFn_involutive x).bijective
  have hsum : ∑ η : V → Bool, isingSpin (η x) * isingSpin (η y) =
      -(∑ η : V → Bool, isingSpin (η x) * isingSpin (η y)) := by
    calc ∑ η : V → Bool, isingSpin (η x) * isingSpin (η y)
        = ∑ η : V → Bool, isingSpin (e η x) * isingSpin (e η y) := (Equiv.sum_comp e _).symm
      _ = ∑ η : V → Bool, -(isingSpin (η x) * isingSpin (η y)) := by
          refine sum_congr rfl fun η _ ↦ ?_
          simp [e, flipSiteFn, isingFlipSite_same, isingFlipSite_ne _ hxy.symm, isingSpin_not]
      _ = -(∑ η : V → Bool, isingSpin (η x) * isingSpin (η y)) :=
          sum_neg_distrib (f := fun (η : V → Bool) ↦ isingSpin (η x) * isingSpin (η y))
  linarith

private lemma card_configSpace [Fintype V] [DecidableEq V] :
    (univ : Finset (V → Bool)).card = 2 ^ Fintype.card V := by
  rw [card_univ, Fintype.card_fun, Fintype.card_bool]

private lemma sum_isingSpin_midConfig [Fintype V] [DecidableEq V] (σ τ : V → Bool) (x : V) :
    ∑ η : V → Bool, isingSpin (midConfig σ τ η x) =
      (2 : ℝ) ^ Fintype.card V * spinMid σ τ x := by
  simp_rw [isingSpin_midConfig_eq, sum_add_distrib, ← mul_sum, sum_const, card_configSpace,
    nsmul_eq_mul, sum_isingSpin_eq_zero]
  push_cast
  ring

private lemma sum_isingSpin_midConfig_mul [Fintype V] [DecidableEq V] (σ τ : V → Bool)
    {x y : V} (hxy : x ≠ y) :
    ∑ η : V → Bool, isingSpin (midConfig σ τ η x) * isingSpin (midConfig σ τ η y) =
      (2 : ℝ) ^ Fintype.card V * (spinMid σ τ x * spinMid σ τ y) := by
  have hexpand (η : V → Bool) :
      isingSpin (midConfig σ τ η x) * isingSpin (midConfig σ τ η y) =
        spinMid σ τ x * spinMid σ τ y +
          spinMid σ τ x * (if σ y = τ y then (0 : ℝ) else 1) * isingSpin (η y) +
          (if σ x = τ x then (0 : ℝ) else 1) * spinMid σ τ y * isingSpin (η x) +
          (if σ x = τ x then (0 : ℝ) else 1) * (if σ y = τ y then (0 : ℝ) else 1) *
            (isingSpin (η x) * isingSpin (η y)) := by
    rw [isingSpin_midConfig_eq, isingSpin_midConfig_eq]
    ring
  simp_rw [hexpand, sum_add_distrib, ← mul_sum, sum_const, card_configSpace, nsmul_eq_mul,
    sum_isingSpin_eq_zero, sum_isingSpin_mul_eq_zero hxy]
  push_cast
  ring

/-- Uniform average of `isingHamiltonian J h (midConfig σ τ η)` over `η : V → Bool`. -/
theorem avg_isingHamiltonian_midConfig [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}
    (hdiag : ∀ x, J x x = 0) (h : V → ℝ) (σ τ : V → Bool) :
    (1 / (2 : ℝ) ^ Fintype.card V) * ∑ η : V → Bool, isingHamiltonian J h (midConfig σ τ η) =
      -(1 / 2 : ℝ) * ∑ x : V, ∑ y : V, J x y * spinMid σ τ x * spinMid σ τ y -
        ∑ x : V, h x * spinMid σ τ x := by
  have hpow : ((2 : ℝ) ^ Fintype.card V) ≠ 0 := by positivity
  simp_rw [isingHamiltonian_def, sum_sub_distrib, ← mul_sum]
  have hquad : ∑ η : V → Bool, ∑ x : V, ∑ y : V,
      J x y * isingSpin (midConfig σ τ η x) * isingSpin (midConfig σ τ η y) =
      (2 : ℝ) ^ Fintype.card V * ∑ x : V, ∑ y : V, J x y * spinMid σ τ x * spinMid σ τ y := by
    rw [sum_comm]
    simp_rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      rw [hdiag]
      simp only [zero_mul, sum_const_zero, mul_zero]
    · have hassoc : ∑ η : V → Bool,
          J x y * isingSpin (midConfig σ τ η x) * isingSpin (midConfig σ τ η y) =
          J x y * ∑ η : V → Bool,
            isingSpin (midConfig σ τ η x) * isingSpin (midConfig σ τ η y) := by
        rw [mul_sum]
        refine sum_congr rfl fun η _ ↦ by ring
      rw [hassoc, sum_isingSpin_midConfig_mul σ τ hxy]
      ring
  have hlin : ∑ η : V → Bool, ∑ x : V, h x * isingSpin (midConfig σ τ η x) =
      (2 : ℝ) ^ Fintype.card V * ∑ x : V, h x * spinMid σ τ x := by
    rw [sum_comm]
    simp_rw [← mul_sum, sum_isingSpin_midConfig]
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ by ring
  rw [hquad, hlin]
  field_simp [hpow]

/-- Quadratic midpoint and half-difference decomposition of `extendedHamiltonian J h q σ τ`. -/
theorem extendedHamiltonian_eq_avg_midConfig_add [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ x, J x x = 0) (h q : V → ℝ) (σ τ : V → Bool) :
    extendedHamiltonian J h q σ τ =
      (1 / (2 : ℝ) ^ Fintype.card V) * ∑ η : V → Bool, isingHamiltonian J h (midConfig σ τ η) -
        (1 / 2 : ℝ) * ∑ x : V, q x +
        (∑ x : V, q x * spinHalfDiff σ τ x ^ 2 -
          (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (-J x y) * spinHalfDiff σ τ x * spinHalfDiff σ τ y) := by
  rw [avg_isingHamiltonian_midConfig hdiag h σ τ, extendedHamiltonian_def]
  have hcouple : ∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (τ y) =
      (∑ x : V, ∑ y : V, J x y * spinMid σ τ x * spinMid σ τ y) +
        ∑ x : V, ∑ y : V, (-J x y) * spinHalfDiff σ τ x * spinHalfDiff σ τ y := by
    have hpt (x y : V) :
        J x y * isingSpin (σ x) * isingSpin (τ y) =
          J x y * spinMid σ τ x * spinMid σ τ y +
            (-J x y) * spinHalfDiff σ τ x * spinHalfDiff σ τ y +
            (J x y * spinHalfDiff σ τ x * spinMid σ τ y -
              J x y * spinMid σ τ x * spinHalfDiff σ τ y) := by
      rw [isingSpin_eq_spinMid_add_spinHalfDiff σ τ x,
        isingSpin_eq_spinMid_sub_spinHalfDiff σ τ y]
      ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib]
    have hcross : ∑ x : V, ∑ y : V, J x y * spinHalfDiff σ τ x * spinMid σ τ y =
        ∑ x : V, ∑ y : V, J x y * spinMid σ τ x * spinHalfDiff σ τ y := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      have hsym : J y x = J x y := congrFun (congrFun hJ x) y
      rw [hsym]
      ring
    rw [hcross]
    ring
  have hfield : ∑ x : V, h x * (isingSpin (σ x) + isingSpin (τ x)) =
      2 * ∑ x : V, h x * spinMid σ τ x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [isingSpin_eq_spinMid_add_spinHalfDiff σ τ x,
      isingSpin_eq_spinMid_sub_spinHalfDiff σ τ x]
    ring
  have hpin : ∑ x : V, q x * isingSpin (σ x) * isingSpin (τ x) =
      (∑ x : V, q x) - 2 * ∑ x : V, q x * spinHalfDiff σ τ x ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    have hsq : spinMid σ τ x ^ 2 = 1 - spinHalfDiff σ τ x ^ 2 := by
      linarith [spinMid_sq_add_spinHalfDiff_sq σ τ x]
    calc q x * isingSpin (σ x) * isingSpin (τ x)
        = q x * (spinMid σ τ x + spinHalfDiff σ τ x) *
            (spinMid σ τ x - spinHalfDiff σ τ x) := by
          rw [isingSpin_eq_spinMid_add_spinHalfDiff σ τ x,
            isingSpin_eq_spinMid_sub_spinHalfDiff σ τ x]
      _ = q x * (spinMid σ τ x ^ 2 - spinHalfDiff σ τ x ^ 2) := by ring
      _ = q x * ((1 - spinHalfDiff σ τ x ^ 2) - spinHalfDiff σ τ x ^ 2) := by rw [hsq]
      _ = q x - 2 * (q x * spinHalfDiff σ τ x ^ 2) := by ring
  rw [hcouple, hfield, hpin]
  ring

end MidpointDecomposition

section SpectralAndPinningBounds

variable {V : Type*} [Fintype V]

/-- Quadratic form of `-J` vanishes when the vertex set `V` is empty. -/
theorem quadForm_neg_eq_zero_of_isEmpty [IsEmpty V] (J : Matrix V V ℝ) (w : V → ℝ) :
    ∑ x : V, ∑ y : V, (-J x y) * w x * w y = 0 := by
  simp

/-- Rayleigh-quotient spectral bound for `-J` when `J` is symmetric. -/
theorem quadForm_neg_le_sSup_spectrum [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (w : V → ℝ) :
    ∑ x : V, ∑ y : V, (-J x y) * w x * w y ≤ sSup (spectrum ℝ (-J)) * ∑ x : V, w x ^ 2 := by
  have hHerm : (-J).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hJ.neg
  let b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V) := hHerm.eigenvectorBasis
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 w
  have hquad_inner : ∑ x : V, ∑ y : V, (-J x y) * w x * w y =
      ⟪u, Matrix.toEuclideanLin (-J) u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, sum_mul]
    refine sum_congr rfl fun y _ ↦ ?_
    dsimp [u]
    ring
  have hsymLin : (Matrix.toEuclideanLin (-J)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  have heigLin (i : V) : Matrix.toEuclideanLin (-J) (b i) = hHerm.eigenvalues i • b i := by
    apply WithLp.ofLp_injective
    rw [Matrix.toLpLin_apply, hHerm.mulVec_eigenvectorBasis i]
    rfl
  have hexpand : ⟪u, Matrix.toEuclideanLin (-J) u⟫_ℝ =
      ∑ i : V, hHerm.eigenvalues i * ⟪b i, u⟫_ℝ ^ 2 := by
    rw [← b.sum_inner_mul_inner u (Matrix.toEuclideanLin (-J) u)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← hsymLin (b i) u, heigLin i, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm u (b i)]
    ring
  have hbdd : BddAbove (spectrum ℝ (-J)) := by
    rw [hHerm.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).bddAbove
  have hsum_le : ∑ i : V, hHerm.eigenvalues i * ⟪b i, u⟫_ℝ ^ 2 ≤
      sSup (spectrum ℝ (-J)) * ∑ i : V, ⟪b i, u⟫_ℝ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (le_csSup hbdd (hHerm.eigenvalues_mem_spectrum_real i)) (sq_nonneg _)
  have hparseval : ∑ i : V, ⟪b i, u⟫_ℝ ^ 2 = ∑ x : V, w x ^ 2 := by
    have h1 := b.sum_sq_norm_inner_right u
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [h1, EuclideanSpace.real_norm_sq_eq]
  rw [hquad_inner, hexpand]
  exact hsum_le.trans_eq (by rw [hparseval])

/-- Largest eigenvalue of `-J` is nonnegative when `V` is nonempty and `J` has zero diagonal. -/
lemma sSup_spectrum_neg_nonneg [DecidableEq V] [Nonempty V] {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (hdiag : ∀ x, J x x = 0) :
    0 ≤ sSup (spectrum ℝ (-J)) := by
  have hHerm : (-J).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hJ.neg
  have htr : ∑ i : V, hHerm.eigenvalues i = 0 := by
    have htr' := hHerm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr'
    rw [← htr', Matrix.trace]
    simp [hdiag]
  by_contra hlt
  push Not at hlt
  have hbdd : BddAbove (spectrum ℝ (-J)) := by
    rw [hHerm.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).bddAbove
  have hall_neg : ∀ i : V, hHerm.eigenvalues i < 0 := fun i ↦
    lt_of_le_of_lt (le_csSup hbdd (hHerm.eigenvalues_mem_spectrum_real i)) hlt
  have hneg_sum : ∑ i : V, (-hHerm.eigenvalues i) = 0 := by
    rw [sum_neg_distrib (f := fun i ↦ hHerm.eigenvalues i), htr, neg_zero]
  have hall_eq := (sum_eq_zero_iff_of_nonneg fun i _ ↦
    neg_nonneg.mpr (hall_neg i).le).mp hneg_sum
  have hv0 : hHerm.eigenvalues (Classical.arbitrary V) = 0 :=
    neg_eq_zero.mp (hall_eq (Classical.arbitrary V) (mem_univ _))
  linarith [hall_neg (Classical.arbitrary V)]

/-- Pinning parameters satisfying `SatisfiesPinningCondition` are everywhere nonnegative. -/
theorem nonneg_of_satisfiesPinningCondition [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (hdiag : ∀ x, J x x = 0) {C : Finset V} {q : V → ℝ}
    (hq : SatisfiesPinningCondition J C q) (x : V) :
    0 ≤ q x := by
  have hx := satisfiesPinningCondition_iff.mp hq x
  split_ifs at hx with hxC
  · have hsub : ∑ y ∈ C, |J x y| ≤ ∑ y : V, |J x y| :=
      sum_le_univ_sum_of_nonneg fun y ↦ abs_nonneg _
    have hnonneg : 0 ≤ ∑ y : V, |J x y| := sum_nonneg fun y _ ↦ abs_nonneg _
    linarith
  · have : Nonempty V := ⟨x⟩
    linarith [sSup_spectrum_neg_nonneg hJ hdiag]

private lemma half_quadForm_neg_le_pinning_of_bound [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.IsSymm) {C : Finset V} {q : V → ℝ} (hq : SatisfiesPinningCondition J C q)
    (w : V → ℝ) (hw : ∀ x y : V, |w x| * |w y| ≤ w x ^ 2) :
    (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (-J x y) * w x * w y ≤ ∑ x : V, q x * w x ^ 2 := by
  have hsplit_inner (f : V → ℝ) : ∑ y : V, f y = (∑ y ∈ C, f y) + ∑ y ∈ Cᶜ, f y :=
    (sum_add_sum_compl C f).symm
  have hsplit_outer (f : V → ℝ) : ∑ x : V, f x = (∑ x ∈ C, f x) + ∑ x ∈ Cᶜ, f x :=
    (sum_add_sum_compl C f).symm
  have hquad_split : ∑ x : V, ∑ y : V, (-J x y) * w x * w y =
      (∑ x ∈ C, ∑ y ∈ C, (-J x y) * w x * w y) +
        (∑ x ∈ C, ∑ y ∈ Cᶜ, (-J x y) * w x * w y) +
        (∑ x ∈ Cᶜ, ∑ y ∈ C, (-J x y) * w x * w y) +
        (∑ x ∈ Cᶜ, ∑ y ∈ Cᶜ, (-J x y) * w x * w y) := by
    rw [hsplit_outer]
    simp_rw [hsplit_inner, sum_add_distrib]
    ring
  have hcross : ∑ x ∈ Cᶜ, ∑ y ∈ C, (-J x y) * w x * w y =
      ∑ x ∈ C, ∑ y ∈ Cᶜ, (-J x y) * w x * w y := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    have hsym : J y x = J x y := congrFun (congrFun hJ x) y
    rw [hsym]
    ring
  have hCC : ∑ x ∈ C, ∑ y ∈ C, (-J x y) * w x * w y ≤
      ∑ x ∈ C, (∑ y ∈ C, |J x y|) * w x ^ 2 := by
    refine sum_le_sum fun x _ ↦ ?_
    rw [sum_mul]
    refine sum_le_sum fun y _ ↦ ?_
    calc (-J x y) * w x * w y ≤ |(-J x y) * w x * w y| := le_abs_self _
      _ = |J x y| * (|w x| * |w y|) := by rw [abs_mul, abs_mul, abs_neg, mul_assoc]
      _ ≤ |J x y| * w x ^ 2 := mul_le_mul_of_nonneg_left (hw x y) (abs_nonneg _)
  have hCCc : ∑ x ∈ C, ∑ y ∈ Cᶜ, (-J x y) * w x * w y ≤
      ∑ x ∈ C, (∑ y ∈ Cᶜ, |J x y|) * w x ^ 2 := by
    refine sum_le_sum fun x _ ↦ ?_
    rw [sum_mul]
    refine sum_le_sum fun y _ ↦ ?_
    calc (-J x y) * w x * w y ≤ |(-J x y) * w x * w y| := le_abs_self _
      _ = |J x y| * (|w x| * |w y|) := by rw [abs_mul, abs_mul, abs_neg, mul_assoc]
      _ ≤ |J x y| * w x ^ 2 := mul_le_mul_of_nonneg_left (hw x y) (abs_nonneg _)
  let wCc : V → ℝ := fun x ↦ if x ∈ Cᶜ then w x else 0
  have hCcCc_eq : ∑ x ∈ Cᶜ, ∑ y ∈ Cᶜ, (-J x y) * w x * w y =
      ∑ x : V, ∑ y : V, (-J x y) * wCc x * wCc y := by
    rw [hsplit_outer]
    have hzero1 : ∑ x ∈ C, ∑ y : V, (-J x y) * wCc x * wCc y = 0 := by
      refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y _ ↦ ?_
      simp [wCc, hx]
    rw [hzero1, zero_add]
    refine sum_congr rfl fun x hx ↦ ?_
    have hx' : x ∉ C := mem_compl.mp hx
    rw [hsplit_inner]
    have hzero2 : ∑ y ∈ C, (-J x y) * wCc x * wCc y = 0 := by
      refine sum_eq_zero fun y hy ↦ ?_
      simp [wCc, hy]
    rw [hzero2, zero_add]
    refine sum_congr rfl fun y hy ↦ ?_
    have hy' : y ∉ C := mem_compl.mp hy
    simp [wCc, hx', hy']
  have hCcCc_sum_sq : ∑ x : V, wCc x ^ 2 = ∑ x ∈ Cᶜ, w x ^ 2 := by
    rw [hsplit_outer]
    have hzero : ∑ x ∈ C, wCc x ^ 2 = 0 :=
      sum_eq_zero fun x hx ↦ by simp [wCc, hx]
    rw [hzero, zero_add]
    refine sum_congr rfl fun x hx ↦ ?_
    have hx' : x ∉ C := mem_compl.mp hx
    simp [wCc, hx']
  have hCcCc : ∑ x ∈ Cᶜ, ∑ y ∈ Cᶜ, (-J x y) * w x * w y ≤
      sSup (spectrum ℝ (-J)) * ∑ x ∈ Cᶜ, w x ^ 2 := by
    rw [hCcCc_eq, ← hCcCc_sum_sq]
    exact quadForm_neg_le_sSup_spectrum hJ wCc
  have hC_bound : (1 / 2 : ℝ) * ((∑ x ∈ C, (∑ y ∈ C, |J x y|) * w x ^ 2) +
      2 * ∑ x ∈ C, (∑ y ∈ Cᶜ, |J x y|) * w x ^ 2) ≤ ∑ x ∈ C, q x * w x ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    have hqx := satisfiesPinningCondition_iff.mp hq x
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot] at hqx
    have hrow_split : ∑ y : V, |J x y| = (∑ y ∈ C, |J x y|) + ∑ y ∈ Cᶜ, |J x y| :=
      (sum_add_sum_compl C (fun y ↦ |J x y|)).symm
    have hcoeff : (1 / 2 : ℝ) * ((∑ y ∈ C, |J x y|) * w x ^ 2 +
        2 * ((∑ y ∈ Cᶜ, |J x y|) * w x ^ 2)) =
        ((∑ y : V, |J x y|) - (1 / 2 : ℝ) * ∑ y ∈ C, |J x y|) * w x ^ 2 := by
      rw [hrow_split]
      ring
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_right hqx (sq_nonneg _)
  have hCc_bound : (1 / 2 : ℝ) * (sSup (spectrum ℝ (-J)) * ∑ x ∈ Cᶜ, w x ^ 2) ≤
      ∑ x ∈ Cᶜ, q x * w x ^ 2 := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    have hqx := satisfiesPinningCondition_iff.mp hq x
    have hnotC : x ∉ C := mem_compl.mp hx
    rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnotC] at hqx
    have hcoeff : (1 / 2 : ℝ) * (sSup (spectrum ℝ (-J)) * w x ^ 2) =
        (sSup (spectrum ℝ (-J)) / 2) * w x ^ 2 := by ring
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_right hqx (sq_nonneg _)
  rw [hsplit_outer (fun x ↦ q x * w x ^ 2)]
  linarith [hquad_split, hcross, hCC, hCCc, hCcCc, hC_bound, hCc_bound]

/-- Pinning inequality `(1 / 2) * ∑ x, ∑ y, (-J x y) * w x * w y ≤ ∑ x, q x * w x ^ 2` for the
half-difference vector `w = spinHalfDiff σ τ`. -/
theorem half_quadForm_neg_le_pinning_sq [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.IsSymm)
    {C : Finset V} {q : V → ℝ} (hq : SatisfiesPinningCondition J C q) (σ τ : V → Bool) :
    (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
      (-J x y) * spinHalfDiff σ τ x * spinHalfDiff σ τ y ≤
      ∑ x : V, q x * spinHalfDiff σ τ x ^ 2 :=
  half_quadForm_neg_le_pinning_of_bound hJ hq (spinHalfDiff σ τ)
    (abs_spinHalfDiff_mul_le_sq σ τ)

end SpectralAndPinningBounds

section DiagonalMinimumAndGroundStates

variable {V : Type*} [Fintype V]

/-- Global minimum $\min_{\sigma, \tau \in \Omega} \tilde H(\sigma, \tau)$ of the extended
Hamiltonian. -/
noncomputable def minExtendedHamiltonian (J : Matrix V V ℝ) (h q : V → ℝ) : ℝ := by
  classical
  exact (univ : Finset ((V → Bool) × (V → Bool))).inf'
    ⟨(fun _ ↦ false, fun _ ↦ false), mem_univ _⟩
    (fun p : (V → Bool) × (V → Bool) ↦ extendedHamiltonian J h q p.1 p.2)

lemma minExtendedHamiltonian_le (J : Matrix V V ℝ) (h q : V → ℝ) (σ τ : V → Bool) :
    minExtendedHamiltonian J h q ≤ extendedHamiltonian J h q σ τ := by
  classical
  unfold minExtendedHamiltonian
  exact inf'_le (fun p : (V → Bool) × (V → Bool) ↦ extendedHamiltonian J h q p.1 p.2)
    (mem_univ (σ, τ))

lemma le_minExtendedHamiltonian_iff {J : Matrix V V ℝ} {h q : V → ℝ} {c : ℝ} :
    c ≤ minExtendedHamiltonian J h q ↔ ∀ σ τ : V → Bool, c ≤ extendedHamiltonian J h q σ τ := by
  refine ⟨fun H σ τ ↦ H.trans (minExtendedHamiltonian_le J h q σ τ), fun H ↦ ?_⟩
  classical
  unfold minExtendedHamiltonian
  exact (le_inf'_iff _ _).mpr fun p _ ↦ H p.1 p.2

/-- Lower bound $\tilde H(\sigma, \tau) \ge \min_\eta H(\eta) - \frac{1}{2} \sum_x q_x$ under
`SatisfiesPinningCondition`. -/
theorem minHamiltonian_sub_le_extendedHamiltonian [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ x, J x x = 0) {C : Finset V} {q : V → ℝ}
    (hq : SatisfiesPinningCondition J C q) (h : V → ℝ) (σ τ : V → Bool) :
    minHamiltonian J h - (1 / 2 : ℝ) * ∑ x : V, q x ≤ extendedHamiltonian J h q σ τ := by
  have hpow : ((2 : ℝ) ^ Fintype.card V) ≠ 0 := by positivity
  have havg : minHamiltonian J h ≤
      (1 / (2 : ℝ) ^ Fintype.card V) * ∑ η : V → Bool, isingHamiltonian J h (midConfig σ τ η) := by
    have hsum : (2 : ℝ) ^ Fintype.card V * minHamiltonian J h ≤
        ∑ η : V → Bool, isingHamiltonian J h (midConfig σ τ η) := by
      calc (2 : ℝ) ^ Fintype.card V * minHamiltonian J h
          = ∑ _η : V → Bool, minHamiltonian J h := by
            rw [sum_const, card_configSpace, nsmul_eq_mul]; push_cast; rfl
        _ ≤ ∑ η : V → Bool, isingHamiltonian J h (midConfig σ τ η) :=
            sum_le_sum fun η _ ↦ minHamiltonian_le J h (midConfig σ τ η)
    calc minHamiltonian J h
        = (1 / (2 : ℝ) ^ Fintype.card V) * ((2 : ℝ) ^ Fintype.card V * minHamiltonian J h) := by
          field_simp [hpow]
      _ ≤ (1 / (2 : ℝ) ^ Fintype.card V) *
            ∑ η : V → Bool, isingHamiltonian J h (midConfig σ τ η) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have hpin := half_quadForm_neg_le_pinning_sq hJ hq σ τ
  rw [extendedHamiltonian_eq_avg_midConfig_add hJ hdiag h q σ τ]
  linarith

/-- Global minimum of $\tilde H$ equals $\min_\sigma H(\sigma) - \frac{1}{2} \sum_x q_x$. -/
theorem minExtendedHamiltonian_eq_sub [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (hdiag : ∀ x, J x x = 0) {C : Finset V} {q : V → ℝ}
    (hq : SatisfiesPinningCondition J C q) (h : V → ℝ) :
    minExtendedHamiltonian J h q = minHamiltonian J h - (1 / 2 : ℝ) * ∑ x : V, q x := by
  apply le_antisymm
  · obtain ⟨σ₀, hσ₀⟩ := groundStates_nonempty J h
    have hmin : isingHamiltonian J h σ₀ = minHamiltonian J h := mem_groundStates_iff.mp hσ₀
    calc minExtendedHamiltonian J h q
        ≤ extendedHamiltonian J h q σ₀ σ₀ := minExtendedHamiltonian_le J h q σ₀ σ₀
      _ = isingHamiltonian J h σ₀ - (1 / 2 : ℝ) * ∑ x : V, q x :=
          extendedHamiltonian_diag J h q σ₀
      _ = minHamiltonian J h - (1 / 2 : ℝ) * ∑ x : V, q x := by rw [hmin]
  · exact le_minExtendedHamiltonian_iff.mpr fun σ τ ↦
      minHamiltonian_sub_le_extendedHamiltonian hJ hdiag hq h σ τ

/-- Diagonal minimum identity (Eq. 1.14):
$\min_{\sigma, \tau \in \Omega} \tilde H(\sigma, \tau) =
\min_{\sigma \in \Omega} \tilde H(\sigma, \sigma)$. -/
theorem minExtendedHamiltonian_eq_diag [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (hdiag : ∀ x, J x x = 0) {C : Finset V} {q : V → ℝ}
    (hq : SatisfiesPinningCondition J C q) (h : V → ℝ) :
    minExtendedHamiltonian J h q =
      univ.inf' ⟨fun _ ↦ false, mem_univ _⟩ (fun σ ↦ extendedHamiltonian J h q σ σ) := by
  apply le_antisymm
  · exact (le_inf'_iff _ _).mpr fun σ _ ↦ minExtendedHamiltonian_le J h q σ σ
  · rw [minExtendedHamiltonian_eq_sub hJ hdiag hq h]
    obtain ⟨σ₀, hσ₀⟩ := groundStates_nonempty J h
    have hmin : isingHamiltonian J h σ₀ = minHamiltonian J h := mem_groundStates_iff.mp hσ₀
    calc univ.inf' ⟨fun _ ↦ false, mem_univ _⟩ (fun σ ↦ extendedHamiltonian J h q σ σ)
        ≤ extendedHamiltonian J h q σ₀ σ₀ := inf'_le _ (mem_univ σ₀)
      _ = minHamiltonian J h - (1 / 2 : ℝ) * ∑ x : V, q x := by
          rw [extendedHamiltonian_diag, hmin]

/-- Diagonal argmin characterization (Eq. 1.16, diagonal slice):
$\arg\min_{\sigma \in \Omega} \tilde H(\sigma, \sigma) = \mathrm{GS}$. -/
theorem diag_argmin_extendedHamiltonian_eq_groundStates [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ x, J x x = 0) {C : Finset V} {q : V → ℝ}
    (hq : SatisfiesPinningCondition J C q) (h : V → ℝ) :
    {σ : V → Bool | extendedHamiltonian J h q σ σ = minExtendedHamiltonian J h q} =
      (groundStates J h : Set (V → Bool)) := by
  ext σ
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_groundStates_iff,
    extendedHamiltonian_diag, minExtendedHamiltonian_eq_sub hJ hdiag hq h, sub_left_inj]

/-- Complete characterization of global minimizers $(\sigma, \tau)$ of $\tilde H(\sigma, \tau)$. -/
theorem extendedHamiltonian_eq_min_iff [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (hdiag : ∀ x, J x x = 0) {C : Finset V} {q : V → ℝ}
    (hq : SatisfiesPinningCondition J C q) (h : V → ℝ) (σ τ : V → Bool) :
    extendedHamiltonian J h q σ τ = minExtendedHamiltonian J h q ↔
      σ ∈ groundStates J h ∧ τ ∈ groundStates J h ∧
        ∀ x, σ x ≠ τ x → q x = 0 ∧ h x = 0 ∧ ∀ y, J x y = 0 := by
  rw [minExtendedHamiltonian_eq_sub hJ hdiag hq h]
  constructor
  · intro heq
    have hpow_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ Fintype.card V := by positivity
    let A : ℝ := (1 / (2 : ℝ) ^ Fintype.card V) *
      ∑ η : V → Bool, (isingHamiltonian J h (midConfig σ τ η) - minHamiltonian J h)
    let B : ℝ := ∑ x : V, q x * spinHalfDiff σ τ x ^ 2 -
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (-J x y) * spinHalfDiff σ τ x * spinHalfDiff σ τ y
    have hB_def : B = ∑ x : V, q x * spinHalfDiff σ τ x ^ 2 -
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (-J x y) * spinHalfDiff σ τ x * spinHalfDiff σ τ y := rfl
    have hA_nonneg : 0 ≤ A :=
      mul_nonneg hpow_pos.le (sum_nonneg fun η _ ↦ sub_nonneg.mpr (minHamiltonian_le J h _))
    have hB_nonneg : 0 ≤ B := sub_nonneg.mpr (half_quadForm_neg_le_pinning_sq hJ hq σ τ)
    have hAB : A + B = 0 := by
      have hdecomp := extendedHamiltonian_eq_avg_midConfig_add hJ hdiag h q σ τ
      have hsum_mid : (1 / (2 : ℝ) ^ Fintype.card V) *
          ∑ η : V → Bool, isingHamiltonian J h (midConfig σ τ η) =
          A + minHamiltonian J h := by
        simp only [A, sum_sub_distrib, sum_const, card_configSpace, nsmul_eq_mul]
        push_cast
        have hpow : ((2 : ℝ) ^ Fintype.card V) ≠ 0 := by positivity
        field_simp [hpow]
        ring
      linarith
    have hA_zero : A = 0 := by linarith
    have hB_zero : B = 0 := by linarith
    have hmid_gs : ∀ η : V → Bool, midConfig σ τ η ∈ groundStates J h := by
      have hsum_zero : ∑ η : V → Bool,
          (isingHamiltonian J h (midConfig σ τ η) - minHamiltonian J h) = 0 :=
        (mul_eq_zero.mp hA_zero).resolve_left hpow_pos.ne'
      have hall := (sum_eq_zero_iff_of_nonneg fun η _ ↦
        sub_nonneg.mpr (minHamiltonian_le J h (midConfig σ τ η))).mp hsum_zero
      intro η
      exact mem_groundStates_iff.mpr (sub_eq_zero.mp (hall η (mem_univ η)))
    have hσ_gs : σ ∈ groundStates J h := by
      simpa [midConfig_left] using hmid_gs σ
    have hτ_gs : τ ∈ groundStates J h := by
      simpa [midConfig_right] using hmid_gs τ
    refine ⟨hσ_gs, hτ_gs, fun x hx ↦ ?_⟩
    have hcav_zero : ∀ η : V → Bool, cavityField J h (midConfig σ τ η) x = 0 := by
      intro η
      have h1 : isingHamiltonian J h (midConfig σ τ (isingFlipSite η x)) = minHamiltonian J h :=
        mem_groundStates_iff.mp (hmid_gs (isingFlipSite η x))
      have h2 : isingHamiltonian J h (midConfig σ τ η) = minHamiltonian J h :=
        mem_groundStates_iff.mp (hmid_gs η)
      rw [midConfig_isingFlipSite σ τ η hx] at h1
      have hdiff := isingHamiltonian_isingFlipSite_sub hJ hdiag h (midConfig σ τ η) x
      rw [h1, h2, sub_self] at hdiff
      have hspin_ne : isingSpin (midConfig σ τ η x) ≠ 0 := by
        cases midConfig σ τ η x <;> simp [isingSpin_true, isingSpin_false]
      have hmul2 : 2 * cavityField J h (midConfig σ τ η) x = 0 :=
        (mul_eq_zero.mp hdiff.symm).resolve_right hspin_ne
      exact (mul_eq_zero.mp hmul2).resolve_left (by norm_num)
    have hJ_disagree : ∀ y : V, σ y ≠ τ y → J x y = 0 := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; exact hdiag y
      · let η₀ : V → Bool := fun _ ↦ false
        have h1 := hcav_zero (isingFlipSite η₀ y)
        have h2 := hcav_zero η₀
        rw [midConfig_isingFlipSite σ τ η₀ hy,
          cavityField_isingFlipSite_of_ne hJ h (midConfig σ τ η₀) (Ne.symm hyx)] at h1
        have hspin_ne : isingSpin (midConfig σ τ η₀ y) ≠ 0 := by
          cases midConfig σ τ η₀ y <;> simp [isingSpin_true, isingSpin_false]
        have hJyx : J y x = 0 := by
          have hmul : -2 * J y x * isingSpin (midConfig σ τ η₀ y) = 0 := by linarith
          have hmul2 : -2 * J y x = 0 :=
            (mul_eq_zero.mp hmul).resolve_right hspin_ne
          exact (mul_eq_zero.mp hmul2).resolve_left (by norm_num)
        exact (congrFun (congrFun hJ x) y).symm.trans hJyx
    let w' : V → ℝ := fun u ↦ if u = x then 0 else spinHalfDiff σ τ u
    have hw'_bound : ∀ u y : V, |w' u| * |w' y| ≤ w' u ^ 2 := by
      intro u y
      dsimp only [w']
      split_ifs
      · simp
      · simp
      · simp [sq_nonneg]
      · exact abs_spinHalfDiff_mul_le_sq σ τ u y
    have hquad_eq : ∑ u : V, ∑ y : V, (-J u y) * spinHalfDiff σ τ u * spinHalfDiff σ τ y =
        ∑ u : V, ∑ y : V, (-J u y) * w' u * w' y := by
      refine sum_congr rfl fun u _ ↦ sum_congr rfl fun y _ ↦ ?_
      dsimp only [w']
      by_cases hux : u = x
      · subst hux
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot]
        by_cases hσy : σ y = τ y
        · have hwy : spinHalfDiff σ τ y = 0 := (spinHalfDiff_eq_zero_iff σ τ y).mpr hσy
          rw [hwy]; ring
        · rw [hJ_disagree y hσy]; ring
      · by_cases hyx : y = x
        · subst hyx
          rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hux,
            ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot]
          by_cases hσu : σ u = τ u
          · have hwu : spinHalfDiff σ τ u = 0 := (spinHalfDiff_eq_zero_iff σ τ u).mpr hσu
            rw [hwu]; ring
          · have hJuy : J u y = 0 :=
              (congrFun (congrFun hJ y) u).trans (hJ_disagree u hσu)
            rw [hJuy]; ring
        · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hux,
            ite_eq_right_iff.mpr fun heq ↦ absurd heq hyx]
    have hpin' := half_quadForm_neg_le_pinning_of_bound hJ hq w' hw'_bound
    have hsum_w' : ∑ u : V, q u * w' u ^ 2 =
        (∑ u : V, q u * spinHalfDiff σ τ u ^ 2) - q x * spinHalfDiff σ τ x ^ 2 := by
      rw [← sum_add_sum_compl {x}, ← sum_add_sum_compl {x}
        (f := fun u ↦ q u * spinHalfDiff σ τ u ^ 2)]
      simp only [sum_singleton, w', ite_true, sq, mul_zero]
      have hrest : ∑ u ∈ ({x} : Finset V)ᶜ, q u * ((if u = x then 0 else spinHalfDiff σ τ u) *
          (if u = x then 0 else spinHalfDiff σ τ u)) =
          ∑ u ∈ ({x} : Finset V)ᶜ, q u * (spinHalfDiff σ τ u * spinHalfDiff σ τ u) := by
        refine sum_congr rfl fun u hu ↦ ?_
        have hux : u ≠ x := notMem_singleton.mp (mem_compl.mp hu)
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hux]
      rw [hrest]
      ring
    have hqx_le : q x * spinHalfDiff σ τ x ^ 2 ≤ 0 := by
      have hB' : ∑ u : V, q u * spinHalfDiff σ τ u ^ 2 =
          (1 / 2 : ℝ) * ∑ u : V, ∑ y : V, (-J u y) * w' u * w' y := by
        rw [← hquad_eq]
        linarith [hB_zero, hB_def]
      linarith
    have hqx_nonneg : 0 ≤ q x := nonneg_of_satisfiesPinningCondition hJ hdiag hq x
    have hwx_sq : spinHalfDiff σ τ x ^ 2 = 1 := spinHalfDiff_sq_of_ne σ τ hx
    rw [hwx_sq, mul_one] at hqx_le
    have hqx_zero : q x = 0 := le_antisymm hqx_le hqx_nonneg
    have hJ_all : ∀ y : V, J x y = 0 := by
      have hcond := satisfiesPinningCondition_iff.mp hq x
      rw [hqx_zero] at hcond
      split_ifs at hcond with hxC
      · have hsub : ∑ y ∈ C, |J x y| ≤ ∑ y : V, |J x y| :=
          sum_le_univ_sum_of_nonneg fun y ↦ abs_nonneg _
        have hnonneg_C : 0 ≤ ∑ y ∈ C, |J x y| := sum_nonneg fun y _ ↦ abs_nonneg _
        have hsum_abs_zero : ∑ y : V, |J x y| = 0 := by linarith
        have hall_abs := (sum_eq_zero_iff_of_nonneg fun y _ ↦ abs_nonneg (J x y)).mp hsum_abs_zero
        intro y
        exact abs_eq_zero.mp (hall_abs y (mem_univ y))
      · have : Nonempty V := ⟨x⟩
        have hsup_nonneg := sSup_spectrum_neg_nonneg hJ hdiag
        have hsup_zero : sSup (spectrum ℝ (-J)) = 0 := by linarith
        have hHerm : (-J).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hJ.neg
        have hbdd : BddAbove (spectrum ℝ (-J)) := by
          rw [hHerm.spectrum_real_eq_range_eigenvalues]
          exact (Set.finite_range _).bddAbove
        have heig_le : ∀ i : V, hHerm.eigenvalues i ≤ 0 := fun i ↦
          hsup_zero ▸ le_csSup hbdd (hHerm.eigenvalues_mem_spectrum_real i)
        have htr : ∑ i : V, hHerm.eigenvalues i = 0 := by
          have htr' := hHerm.trace_eq_sum_eigenvalues
          simp only [RCLike.ofReal_real_eq_id, id_eq] at htr'
          rw [← htr', Matrix.trace]
          simp [hdiag]
        have heig_zero : hHerm.eigenvalues = 0 := by
          ext i
          have hneg_sum : ∑ j : V, (-hHerm.eigenvalues j) = 0 := by
            rw [sum_neg_distrib (f := fun j ↦ hHerm.eigenvalues j), htr, neg_zero]
          have hall_eq := (sum_eq_zero_iff_of_nonneg fun j _ ↦
            neg_nonneg.mpr (heig_le j)).mp hneg_sum
          exact neg_eq_zero.mp (hall_eq i (mem_univ i))
        have hnegJ_zero : -J = 0 := hHerm.eigenvalues_eq_zero_iff.mp heig_zero
        intro y
        have := congrFun (congrFun hnegJ_zero x) y
        simpa using this
    have hhx_zero : h x = 0 := by
      have hc := hcav_zero σ
      simp only [cavityField_apply, hJ_all, zero_mul, sum_const_zero, zero_add] at hc
      exact hc
    exact ⟨hqx_zero, hhx_zero, hJ_all⟩
  · rintro ⟨hσ_gs, _, hzero⟩
    have hdiag_eq : extendedHamiltonian J h q σ σ =
        minHamiltonian J h - (1 / 2 : ℝ) * ∑ x : V, q x := by
      rw [extendedHamiltonian_diag, mem_groundStates_iff.mp hσ_gs]
    rw [← hdiag_eq]
    simp only [extendedHamiltonian_def]
    have h1 : ∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (τ y) =
        ∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (σ y) := by
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      by_cases hy : σ y = τ y
      · rw [hy]
      · have hJyx : J y x = 0 := (hzero y hy).2.2 x
        have hJxy : J x y = 0 := (congrFun (congrFun hJ x) y).symm.trans hJyx
        simp [hJxy]
    have h2 : ∑ x : V, h x * (isingSpin (σ x) + isingSpin (τ x)) =
        ∑ x : V, h x * (isingSpin (σ x) + isingSpin (σ x)) := by
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : σ x = τ x
      · rw [hx]
      · simp [(hzero x hx).2.1]
    have h3 : ∑ x : V, q x * isingSpin (σ x) * isingSpin (τ x) =
        ∑ x : V, q x * isingSpin (σ x) * isingSpin (σ x) := by
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : σ x = τ x
      · rw [hx]
      · simp [(hzero x hx).1]
    rw [h1, h2, h3]

/-- Every ground state $\sigma \in \mathrm{GS}$ has the exact same number of minimizing partners
$\tau$, equal to $2^{|\{x \in V : q_x = 0,\; h_x = 0,\; \forall y, J_{x,y} = 0\}|}$. -/
theorem card_extendedHamiltonian_minimizers_of_mem_groundStates [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ x, J x x = 0) {C : Finset V} {q : V → ℝ}
    (hq : SatisfiesPinningCondition J C q) (h : V → ℝ) {σ : V → Bool}
    (hσ : σ ∈ groundStates J h) :
    (univ.filter fun τ : V → Bool ↦
      extendedHamiltonian J h q σ τ = minExtendedHamiltonian J h q).card =
      2 ^ (by classical exact
        (univ.filter fun x : V ↦ q x = 0 ∧ h x = 0 ∧ ∀ y : V, J x y = 0).card) := by
  classical
  let F : Finset V := univ.filter fun x : V ↦ q x = 0 ∧ h x = 0 ∧ ∀ y : V, J x y = 0
  let S : Finset (V → Bool) :=
    univ.filter fun τ : V → Bool ↦ extendedHamiltonian J h q σ τ = minExtendedHamiltonian J h q
  have hmemS (τ : V → Bool) : τ ∈ S ↔ ∀ x : V, x ∉ F → τ x = σ x := by
    simp only [S, F, mem_filter, mem_univ, true_and,
      extendedHamiltonian_eq_min_iff hJ hdiag hq h σ τ]
    constructor
    · rintro ⟨_, _, hzero⟩ x hxF
      by_contra hne
      exact hxF (hzero x (Ne.symm hne))
    · intro hagree
      have hzero : ∀ x : V, σ x ≠ τ x → q x = 0 ∧ h x = 0 ∧ ∀ y : V, J x y = 0 := by
        intro x hne
        by_contra hxF
        exact hne (hagree x hxF).symm
      have hH_eq : isingHamiltonian J h τ = isingHamiltonian J h σ := by
        simp only [isingHamiltonian_def]
        have h1 : ∑ x : V, ∑ y : V, J x y * isingSpin (τ x) * isingSpin (τ y) =
            ∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (σ y) := by
          refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
          by_cases hx : σ x = τ x
          · by_cases hy : σ y = τ y
            · rw [hx, hy]
            · have hJyx : J y x = 0 := (hzero y hy).2.2 x
              have hJxy : J x y = 0 := (congrFun (congrFun hJ x) y).symm.trans hJyx
              simp [hJxy]
          · simp [(hzero x hx).2.2 y]
        have h2 : ∑ x : V, h x * isingSpin (τ x) = ∑ x : V, h x * isingSpin (σ x) := by
          refine sum_congr rfl fun x _ ↦ ?_
          by_cases hx : σ x = τ x
          · rw [hx]
          · simp [(hzero x hx).2.1]
        rw [h1, h2]
      have hτ_gs : τ ∈ groundStates J h :=
        mem_groundStates_iff.mpr (hH_eq.trans (mem_groundStates_iff.mp hσ))
      exact ⟨hσ, hτ_gs, hzero⟩
  let φ : (F → Bool) → (V → Bool) := fun α x ↦ if hx : x ∈ F then α ⟨x, hx⟩ else σ x
  have hcard : (univ : Finset (F → Bool)).card = S.card := by
    refine Finset.card_bij (fun α _ ↦ φ α) (fun α _ ↦ ?_) (fun α₁ _ α₂ _ h12 ↦ ?_) (fun τ hτ ↦ ?_)
    · rw [hmemS]
      intro x hxF
      simp [φ, hxF]
    · ext ⟨x, hxF⟩
      have := congrFun h12 x
      simpa [φ, hxF] using this
    · refine ⟨fun ⟨x, _⟩ ↦ τ x, mem_univ _, ?_⟩
      ext x
      by_cases hxF : x ∈ F
      · simp [φ, hxF]
      · have hagree := (hmemS τ).mp hτ x hxF
        simp [φ, hxF, hagree]
  rw [← hcard, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

end DiagonalMinimumAndGroundStates

end Papers.arxiv_2007_11287
