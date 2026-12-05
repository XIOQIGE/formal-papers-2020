module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, Jeffrey Larson,
   Stefan Wild, "Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian
   Optimization", arXiv:2006.08037 (v1), https://arxiv.org/abs/2006.08037. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import PaperLib.Statistics.Bayesian.UniversalKriging
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Spatiotemporal Gaussian Process Kernels, Posterior Conditioning, and Rank-One Updates

This module formalizes the spatiotemporal Gaussian process (GP) surrogate model and sequential
rank-one precision update underlying the recursive two-step lookahead expected payoff (`r2LEY`)
method of Renganathan, Larson, and Wild (`arXiv:2006.08037v1`, Sections 1, 2, and 4.2):

1. **Product composite kernel and time-forgetting kernel (Sections 1 & Related Work)**:
   * `productKernel`: spatiotemporal product kernel
     $k((\mathbf{x}, t), (\mathbf{x}', t')) = k_{\mathbf{x}}(\mathbf{x}, \mathbf{x}')
     k_t(t, t')$, with symmetry and Gram-matrix positive (semi)definiteness via
     `Matrix.PosSemidef.hadamard` and `Matrix.PosDef.hadamard`.
   * `forgettingKernel`: time-forgetting exponential kernel
     $k_t(t_1, t_2) = (1 - \varepsilon)^{|t_1 - t_2| / 2}$ for $\varepsilon \in (0, 1)$,
     together with unit diagonal, symmetry, strict positivity, unit upper bound, Markov
     multiplicative law for $t_1 \le t_2 \le t_3$, and strict positive definiteness of its
     Gram matrix on any strictly monotone schedule $t_0 < t_1 < \dots < t_{n-1}$ via an
     explicit lower-triangular Cholesky factorization.
2. **Gaussian process posterior conditioning (Sections 1 & 2)**:
   * `priorGram`, `noisyCovMatrix` (bridging to `ProbabilityTheory.nuggetMatrix`),
     `crossCovVec`, `gpPosteriorMean` (bridging to `ProbabilityTheory.simpleKrigingMean`),
     `gpPosteriorCov`, `gpPosteriorVar` (bridging to `ProbabilityTheory.simpleKrigingVar`),
     and `gpObsVar`.
   * Positive definiteness of `noisyCovMatrix` under positive semidefinite prior Gram with
     $\sigma_\varepsilon^2 > 0$ or positive definite prior Gram with $\sigma_\varepsilon^2 \ge 0$,
     exact noise-free interpolation (`gpPosteriorMean_eq_of_zero_noise`), Schur-complement
     nonnegativity of posterior variance (`gpPosteriorVar_nonneg`), and strict positivity of
     predictive observation variance (`gpObsVar_pos` and `gpObsVar_pos_of_posDef`).
3. **One-step augmentation and recursive Schur-complement updates (Sections 2 & 4.2)**:
   * Positive definiteness preservation under `Fin.snoc` point augmentation
     (`posDef_noisyCovMatrix_snoc`).
   * The $\mathcal{O}((n + 1)^2)$ rank-one inverse update for $\mathbf{K}_{n+1}^{-1}$ from
     $\mathbf{K}_n^{-1}$ (`noisyCovMatrix_snoc_inv_mulVec`, block-entry formulas, and
     `noisyCovMatrix_snoc_inv_apply`).
   * Exact recursive posterior mean update (`gpPosteriorMean_snoc_eq`), explicit affine
     dependence of $\mu_{n+1}(\mathbf{x}_q, T)$ on the simulated observation $y_{n+1}$
     (`gpPosteriorMean_snoc_affine`), and recursive posterior covariance and variance updates
     (`gpPosteriorCov_snoc_eq`, `gpPosteriorVar_snoc_eq`).

## Main declarations

* `Papers.arxiv_2006_08037.productKernel`, `Papers.arxiv_2006_08037.forgettingKernel`,
  `Papers.arxiv_2006_08037.posDef_forgettingKernel_gram`.
* `Papers.arxiv_2006_08037.priorGram`, `Papers.arxiv_2006_08037.noisyCovMatrix`,
  `Papers.arxiv_2006_08037.crossCovVec`, `Papers.arxiv_2006_08037.gpPosteriorMean`,
  `Papers.arxiv_2006_08037.gpPosteriorCov`, `Papers.arxiv_2006_08037.gpPosteriorVar`,
  `Papers.arxiv_2006_08037.gpObsVar`.
* `Papers.arxiv_2006_08037.posDef_noisyCovMatrix_snoc`,
  `Papers.arxiv_2006_08037.noisyCovMatrix_snoc_inv_mulVec`,
  `Papers.arxiv_2006_08037.noisyCovMatrix_snoc_inv_apply`,
  `Papers.arxiv_2006_08037.gpPosteriorMean_snoc_eq`,
  `Papers.arxiv_2006_08037.gpPosteriorMean_snoc_affine`.

## Source correspondence

* Section 1 and Related Work (`neurips_2020.tex`): product composite kernel and time-forgetting
  kernel $k_t(t_i, t_j) = (1 - \varepsilon)^{|t_i - t_j| / 2}$.
* Section 2 (`neurips_2020.tex`): zero-mean Gaussian process posterior conditioning
  $\mu_n(\mathbf{x}, t)$, $\sigma_n^2(\mathbf{x}, t)$, and observation variance
  $\sigma_n^2(\mathbf{x}, t) + \sigma_\varepsilon^2$.
* Section 4.2 (`neurips_2020.tex`): rank-one update of $\mathbf{K}_{n+1}^{-1}$ from
  $\mathbf{K}_n^{-1}$ and resulting recursive update of $\mu_{n+1}(\mathbf{x}_q, T)$.

## Formalization notes

None in the definitions and matrix-update identities formalized in this module; all statements are
proved under standard Lean axioms.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2006_08037

/-! ### Spatiotemporal product kernel and time-forgetting kernel -/

section Kernels

/-- Spatiotemporal product composite kernel
$k((\mathbf{x}, t), (\mathbf{x}', t')) = k_{\mathbf{x}}(\mathbf{x}, \mathbf{x}')\,
k_t(t, t')$. -/
def productKernel {X T : Type*} (kx : X → X → ℝ) (kt : T → T → ℝ) (p q : X × T) : ℝ :=
  kx p.1 q.1 * kt p.2 q.2

/-- Unfolding equation for `productKernel`. -/
lemma productKernel_def {X T : Type*} (kx : X → X → ℝ) (kt : T → T → ℝ) (p q : X × T) :
    productKernel kx kt p q = kx p.1 q.1 * kt p.2 q.2 := rfl

/-- Entrywise evaluation of `productKernel`. -/
@[simp, grind =]
lemma productKernel_apply {X T : Type*} (kx : X → X → ℝ) (kt : T → T → ℝ) (p q : X × T) :
    productKernel kx kt p q = kx p.1 q.1 * kt p.2 q.2 := rfl

/-- If both spatial and temporal factor kernels are symmetric, then `productKernel` is
symmetric. -/
theorem productKernel_symm {X T : Type*} {kx : X → X → ℝ} {kt : T → T → ℝ}
    (hkx : ∀ x₁ x₂, kx x₁ x₂ = kx x₂ x₁) (hkt : ∀ t₁ t₂, kt t₁ t₂ = kt t₂ t₁)
    (p q : X × T) :
    productKernel kx kt p q = productKernel kx kt q p := by
  rw [productKernel_def, productKernel_def, hkx p.1 q.1, hkt p.2 q.2]

/-- Time-forgetting kernel $k_t(t_1, t_2) = (1 - \varepsilon)^{|t_1 - t_2| / 2}$ with forgetting
factor $\varepsilon \in (0, 1)$. -/
noncomputable def forgettingKernel (ε : ℝ) (t₁ t₂ : ℝ) : ℝ :=
  (1 - ε) ^ (|t₁ - t₂| / 2)

/-- Unfolding equation for `forgettingKernel`. -/
lemma forgettingKernel_def (ε t₁ t₂ : ℝ) :
    forgettingKernel ε t₁ t₂ = (1 - ε) ^ (|t₁ - t₂| / 2) := rfl

/-- Evaluation of `forgettingKernel`. -/
@[simp, grind =]
lemma forgettingKernel_apply (ε t₁ t₂ : ℝ) :
    forgettingKernel ε t₁ t₂ = (1 - ε) ^ (|t₁ - t₂| / 2) := rfl

/-- Diagonal normalization of `forgettingKernel`: $k_t(t, t) = 1$. -/
theorem forgettingKernel_self (ε t : ℝ) :
    forgettingKernel ε t t = 1 := by
  simp [forgettingKernel_apply]

/-- Symmetry of `forgettingKernel`: $k_t(t_1, t_2) = k_t(t_2, t_1)$. -/
theorem forgettingKernel_symm (ε t₁ t₂ : ℝ) :
    forgettingKernel ε t₁ t₂ = forgettingKernel ε t₂ t₁ := by
  simp only [forgettingKernel_apply, abs_sub_comm]

/-- Strict positivity of `forgettingKernel` whenever $\varepsilon < 1$. -/
theorem forgettingKernel_pos {ε : ℝ} (hε : ε < 1) (t₁ t₂ : ℝ) :
    0 < forgettingKernel ε t₁ t₂ := by
  rw [forgettingKernel_apply]
  exact Real.rpow_pos_of_pos (sub_pos.mpr hε) _

/-- Unit upper bound for `forgettingKernel` whenever $0 \le \varepsilon \le 1$. -/
theorem forgettingKernel_le_one {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (t₁ t₂ : ℝ) :
    forgettingKernel ε t₁ t₂ ≤ 1 := by
  rw [forgettingKernel_apply]
  exact Real.rpow_le_one (sub_nonneg.mpr hε₁) (sub_le_self 1 hε₀) (by positivity)

/-- Markov multiplicative property of `forgettingKernel` along ordered times $t_1 \le t_2 \le t_3$:
$k_t(t_1, t_3) = k_t(t_1, t_2)\, k_t(t_2, t_3)$. -/
theorem forgettingKernel_mul_of_le {ε : ℝ} (hε : ε ≤ 1) {t₁ t₂ t₃ : ℝ}
    (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) :
    forgettingKernel ε t₁ t₃ = forgettingKernel ε t₁ t₂ * forgettingKernel ε t₂ t₃ := by
  have h₁₃ : t₁ ≤ t₃ := h₁₂.trans h₂₃
  have habs₁₃ : |t₁ - t₃| / 2 = (t₂ - t₁) / 2 + (t₃ - t₂) / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₁₃)]
    ring
  have habs₁₂ : |t₁ - t₂| / 2 = (t₂ - t₁) / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₁₂)]
  have habs₂₃ : |t₂ - t₃| / 2 = (t₃ - t₂) / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₂₃)]
  rw [forgettingKernel_apply, forgettingKernel_apply, forgettingKernel_apply,
    habs₁₃, habs₁₂, habs₂₃]
  rcases eq_or_lt_of_le hε with rfl | hlt
  · simp only [sub_self]
    rcases eq_or_lt_of_le h₁₂ with rfl | h₁₂' <;>
      rcases eq_or_lt_of_le h₂₃ with rfl | h₂₃'
    · simp
    · have h2 : (t₃ - t₁) / 2 ≠ 0 := by linarith
      simp [Real.zero_rpow h2]
    · have h1 : (t₂ - t₁) / 2 ≠ 0 := by linarith
      simp [Real.zero_rpow h1]
    · have h1 : (t₂ - t₁) / 2 ≠ 0 := by linarith
      have h2 : (t₃ - t₂) / 2 ≠ 0 := by linarith
      have h12 : (t₂ - t₁) / 2 + (t₃ - t₂) / 2 ≠ 0 := by linarith
      simp [Real.zero_rpow h1, Real.zero_rpow h2, Real.zero_rpow h12]
  · exact Real.rpow_add (sub_pos.mpr hlt) _ _

/-- Strict positive definiteness of the `forgettingKernel` Gram matrix for $\varepsilon \in (0, 1)$
and any strictly monotone schedule $t : \mathrm{Fin}\, n \to \mathbb{R}$, proved via an explicit
lower-triangular Cholesky factorization $G = L L^\top$. -/
theorem posDef_forgettingKernel_gram {n : ℕ} {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {t : Fin n → ℝ} (ht : StrictMono t) :
    (Matrix.of fun i j ↦ forgettingKernel ε (t i) (t j)).PosDef := by
  rcases hε with ⟨hε₀, hε₁⟩
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε₁
  have h1ε_lt : 1 - ε < 1 := sub_lt_self 1 hε₀
  set r : ℝ := (1 - ε) ^ (1 / 2 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos h1ε_pos _
  let w : Fin n → ℝ := fun j ↦
    if h : j.val = 0 then 1
    else √(1 - (1 - ε) ^ (t j - t ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩))
  have hw_pos : ∀ j : Fin n, 0 < w j := by
    intro j
    by_cases hj : j.val = 0
    · simp [w, hj]
    · simp only [w, dite_eq_right hj]
      have hlt_idx : (⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin n) < j :=
        Fin.mk_lt_mk.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos)
      have hpow_lt : (1 - ε) ^ (t j -
          t ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) < 1 :=
        Real.rpow_lt_one h1ε_pos.le h1ε_lt (sub_pos.mpr (ht hlt_idx))
      exact Real.sqrt_pos.mpr (sub_pos.mpr hpow_lt)
  let L : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if j ≤ i then r ^ (t i - t j) * w j else 0
  have hLLt_le : ∀ {i k : Fin n}, i ≤ k → (L * Lᵀ) i k = r ^ (t k - t i) := by
    intro i k hik
    have htele : ∀ (p : ℕ) (hp : p < n),
        ∑ m ∈ Finset.range (p + 1),
          (if hm : m < n then r ^ (t i - t ⟨m, hm⟩) * r ^ (t k - t ⟨m, hm⟩) *
            w ⟨m, hm⟩ ^ 2 else 0) =
        r ^ (t i - t ⟨p, hp⟩) * r ^ (t k - t ⟨p, hp⟩) := by
      intro p
      induction p with
      | zero =>
        intro hp
        rw [Finset.range_one, Finset.sum_singleton, dite_eq_left hp]
        have hw0 : w ⟨0, hp⟩ = 1 := dite_eq_left rfl
        rw [hw0, one_pow, mul_one]
      | succ p ih =>
        intro hp1
        have hp : p < n := Nat.lt_of_succ_lt hp1
        rw [Finset.sum_range_succ, ih hp, dite_eq_left hp1]
        set j₀ : Fin n := ⟨p, hp⟩
        set j₁ : Fin n := ⟨p + 1, hp1⟩
        have hlt_idx : j₀ < j₁ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self p)
        have hΔ_nonneg : 0 ≤ t j₁ - t j₀ := sub_nonneg.mpr (ht hlt_idx).le
        have hpow_le : (1 - ε) ^ (t j₁ - t j₀) ≤ 1 :=
          Real.rpow_le_one h1ε_pos.le h1ε_lt.le hΔ_nonneg
        have hw1_sq : w j₁ ^ 2 = 1 - (1 - ε) ^ (t j₁ - t j₀) := by
          have hw1 : w j₁ = √(1 - (1 - ε) ^ (t j₁ - t j₀)) :=
            dite_eq_right (Nat.succ_ne_zero p)
          rw [hw1, Real.sq_sqrt (sub_nonneg.mpr hpow_le)]
        have hr_sq : (1 - ε) ^ (t j₁ - t j₀) = r ^ (2 * (t j₁ - t j₀)) := by
          dsimp [r]
          rw [← Real.rpow_mul h1ε_pos.le]
          congr 1
          ring
        have hprod : r ^ (t i - t j₁) * r ^ (t k - t j₁) * r ^ (2 * (t j₁ - t j₀)) =
            r ^ (t i - t j₀) * r ^ (t k - t j₀) := by
          rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
          congr 1
          ring
        rw [hw1_sq, hr_sq, mul_sub, mul_one, hprod]
        ring
    have hsplit : n = (i.val + 1) + (n - (i.val + 1)) :=
      (Nat.add_sub_of_le (Nat.succ_le_of_lt i.isLt)).symm
    have hsum_eq : (L * Lᵀ) i k =
        ∑ m ∈ Finset.range (i.val + 1),
          (if hm : m < n then r ^ (t i - t ⟨m, hm⟩) * r ^ (t k - t ⟨m, hm⟩) *
            w ⟨m, hm⟩ ^ 2 else 0) := by
      rw [Matrix.mul_apply, Finset.sum_fin_eq_sum_range]
      conv_lhs =>
        arg 1
        rw [hsplit]
      rw [Finset.sum_range_add]
      have hzero : ∑ d ∈ Finset.range (n - (i.val + 1)),
          (if hm : (i.val + 1) + d < n then
            L i ⟨(i.val + 1) + d, hm⟩ * Lᵀ ⟨(i.val + 1) + d, hm⟩ k else 0) = 0 := by
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        split_ifs with hm
        · have hnotle : ¬ ((⟨(i.val + 1) + d, hm⟩ : Fin n) ≤ i) :=
            not_le.mpr (Fin.mk_lt_mk.mpr (by omega))
          simp [L, hnotle]
        · rfl
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun m hm_mem ↦ ?_
      have hm_lt_succ : m < i.val + 1 := Finset.mem_range.mp hm_mem
      have hm : m < n := Nat.lt_of_lt_of_le hm_lt_succ (Nat.succ_le_of_lt i.isLt)
      have hmi : (⟨m, hm⟩ : Fin n) ≤ i := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hm_lt_succ)
      have hmk : (⟨m, hm⟩ : Fin n) ≤ k := hmi.trans hik
      simp only [dite_eq_left hm, L, Matrix.of_apply, Matrix.transpose_apply,
        ite_eq_left hmi, ite_eq_left hmk]
      ring
    rw [hsum_eq, htele i.val i.isLt]
    simp [sub_self]
  have hG : Matrix.of (fun i j ↦ forgettingKernel ε (t i) (t j)) = L * Lᵀ := by
    ext i j
    simp only [Matrix.of_apply, forgettingKernel_apply]
    rcases le_total i j with hij | hji
    · rw [hLLt_le hij, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ht.monotone hij))]
      dsimp [r]
      rw [← Real.rpow_mul h1ε_pos.le]
      congr 1
      ring
    · have hsymm : (L * Lᵀ) i j = (L * Lᵀ) j i := by
        have ht_eq : (L * Lᵀ)ᵀ = L * Lᵀ := by simp [Matrix.transpose_mul]
        exact congrFun (congrFun ht_eq j) i
      rw [hsymm, hLLt_le hji, abs_of_nonneg (sub_nonneg.mpr (ht.monotone hji))]
      dsimp [r]
      rw [← Real.rpow_mul h1ε_pos.le]
      congr 1
      ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp [abs_sub_comm]
  · rw [star_trivial, hG, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    have hnonneg : ∀ j : Fin n, 0 ≤ (Lᵀ *ᵥ c) j * (Lᵀ *ᵥ c) j := fun j ↦ mul_self_nonneg _
    have hS : (Finset.univ.filter fun j : Fin n ↦ c j ≠ 0).Nonempty := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    set j₀ := (Finset.univ.filter fun j : Fin n ↦ c j ≠ 0).max' hS
    have hj₀_mem : j₀ ∈ Finset.univ.filter fun j : Fin n ↦ c j ≠ 0 :=
      Finset.max'_mem _ hS
    have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_val : (Lᵀ *ᵥ c) j₀ = w j₀ * c j₀ := by
      rw [Matrix.mulVec, dotProduct]
      refine (Finset.sum_eq_single j₀ (fun i _ hij ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
      · rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
        · have hnotle : ¬ (j₀ ≤ i) := not_le.mpr hij_lt
          simp [L, hnotle]
        · have hci : c i = 0 := by
            by_contra hne
            have hi_mem : i ∈ Finset.univ.filter fun j : Fin n ↦ c j ≠ 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
            exact (not_lt_of_ge (Finset.le_max' _ i hi_mem)) hij_gt
          simp [hci]
      · simp [L]
    have hpos_j₀ : 0 < (Lᵀ *ᵥ c) j₀ * (Lᵀ *ᵥ c) j₀ := by
      rw [hj₀_val]
      exact mul_self_pos.mpr (mul_ne_zero (hw_pos j₀).ne' hj₀_ne)
    exact Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨j₀, Finset.mem_univ j₀, hpos_j₀⟩

end Kernels

/-! ### Gaussian process prior Gram matrix, nugget regularization, and posterior moments -/

section GaussianProcessPosterior

/-- Prior covariance Gram matrix $K_{i, j} = k((\mathbf{x}_i, t_i), (\mathbf{x}_j, t_j))$. -/
def priorGram {X T : Type*} (k : (X × T) → (X × T) → ℝ) {n : ℕ}
    (pts : Fin n → X × T) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ k (pts i) (pts j)

/-- Unfolding equation for `priorGram`. -/
lemma priorGram_def {X T : Type*} (k : (X × T) → (X × T) → ℝ) {n : ℕ}
    (pts : Fin n → X × T) :
    priorGram k pts = Matrix.of fun i j ↦ k (pts i) (pts j) := rfl

/-- Entrywise evaluation of `priorGram`. -/
@[simp, grind =]
lemma priorGram_apply {X T : Type*} (k : (X × T) → (X × T) → ℝ) {n : ℕ}
    (pts : Fin n → X × T) (i j : Fin n) :
    priorGram k pts i j = k (pts i) (pts j) := rfl

/-- Symmetry of `priorGram` when the kernel `k` is symmetric. -/
theorem isSymm_priorGram {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    (hk : ∀ p q, k p q = k q p) {n : ℕ} (pts : Fin n → X × T) :
    (priorGram k pts).IsSymm := by
  ext i j
  simp [hk]

/-- Positive semidefiniteness of `priorGram (productKernel kx kt) pts` via the Schur product
theorem `Matrix.PosSemidef.hadamard`. -/
theorem posSemidef_priorGram_productKernel {X T : Type*}
    {kx : X → X → ℝ} {kt : T → T → ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hkx : (Matrix.of fun i j ↦ kx (pts i).1 (pts j).1).PosSemidef)
    (hkt : (Matrix.of fun i j ↦ kt (pts i).2 (pts j).2).PosSemidef) :
    (priorGram (productKernel kx kt) pts).PosSemidef := by
  have hgram : priorGram (productKernel kx kt) pts =
      (Matrix.of fun i j ↦ kx (pts i).1 (pts j).1) ⊙
        (Matrix.of fun i j ↦ kt (pts i).2 (pts j).2) := by
    ext i j
    simp [productKernel_apply]
  rw [hgram]
  exact hkx.hadamard hkt

/-- Positive definiteness of `priorGram (productKernel kx kt) pts` via the Schur product
theorem `Matrix.PosDef.hadamard`. -/
theorem posDef_priorGram_productKernel {X T : Type*}
    {kx : X → X → ℝ} {kt : T → T → ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hkx : (Matrix.of fun i j ↦ kx (pts i).1 (pts j).1).PosDef)
    (hkt : (Matrix.of fun i j ↦ kt (pts i).2 (pts j).2).PosDef) :
    (priorGram (productKernel kx kt) pts).PosDef := by
  have hgram : priorGram (productKernel kx kt) pts =
      (Matrix.of fun i j ↦ kx (pts i).1 (pts j).1) ⊙
        (Matrix.of fun i j ↦ kt (pts i).2 (pts j).2) := by
    ext i j
    simp [productKernel_apply]
  rw [hgram]
  exact hkx.hadamard hkt

/-- Positive definiteness of the spatiotemporal `productKernel` Gram matrix when the spatial
Gram matrix is positive definite, $\varepsilon \in (0, 1)$, and the observation schedule is
strictly monotone. -/
theorem posDef_priorGram_productKernel_forgetting {X : Type*}
    {kx : X → X → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {n : ℕ} {pts : Fin n → X × ℝ}
    (hkx : (Matrix.of fun i j ↦ kx (pts i).1 (pts j).1).PosDef)
    (ht : StrictMono fun i ↦ (pts i).2) :
    (priorGram (productKernel kx (forgettingKernel ε)) pts).PosDef :=
  posDef_priorGram_productKernel hkx (posDef_forgettingKernel_gram hε ht)

/-- Nugget-regularized noisy observation covariance matrix
$\mathbf{K}_n = \mathrm{priorGram}\, k\, \mathrm{pts} + \sigma_\varepsilon^2 I_n$, defined via
`ProbabilityTheory.nuggetMatrix`. -/
def noisyCovMatrix {X T : Type*} (k : (X × T) → (X × T) → ℝ) (noiseVar : ℝ) {n : ℕ}
    (pts : Fin n → X × T) : Matrix (Fin n) (Fin n) ℝ :=
  ProbabilityTheory.nuggetMatrix (priorGram k pts) noiseVar

/-- Unfolding equation for `noisyCovMatrix`. -/
lemma noisyCovMatrix_def {X T : Type*} (k : (X × T) → (X × T) → ℝ) (noiseVar : ℝ) {n : ℕ}
    (pts : Fin n → X × T) :
    noisyCovMatrix k noiseVar pts =
      ProbabilityTheory.nuggetMatrix (priorGram k pts) noiseVar := rfl

/-- Entrywise evaluation of `noisyCovMatrix`. -/
@[simp, grind =]
lemma noisyCovMatrix_apply {X T : Type*} (k : (X × T) → (X × T) → ℝ) (noiseVar : ℝ) {n : ℕ}
    (pts : Fin n → X × T) (i j : Fin n) :
    noisyCovMatrix k noiseVar pts i j =
      k (pts i) (pts j) + noiseVar * (1 : Matrix (Fin n) (Fin n) ℝ) i j := rfl

/-- Diagonal entry of `noisyCovMatrix`: $(\mathbf{K}_n)_{i, i} = k(p_i, p_i) +
\sigma_\varepsilon^2$. -/
lemma noisyCovMatrix_diag {X T : Type*} (k : (X × T) → (X × T) → ℝ) (noiseVar : ℝ) {n : ℕ}
    (pts : Fin n → X × T) (i : Fin n) :
    noisyCovMatrix k noiseVar pts i i = k (pts i) (pts i) + noiseVar := by
  rw [noisyCovMatrix_def, ProbabilityTheory.nuggetMatrix_diag, priorGram_apply]

/-- Off-diagonal entry of `noisyCovMatrix`: $(\mathbf{K}_n)_{i, j} = k(p_i, p_j)$ for
$i \neq j$. -/
lemma noisyCovMatrix_off_diag {X T : Type*} (k : (X × T) → (X × T) → ℝ) (noiseVar : ℝ) {n : ℕ}
    (pts : Fin n → X × T) {i j : Fin n} (hij : i ≠ j) :
    noisyCovMatrix k noiseVar pts i j = k (pts i) (pts j) := by
  rw [noisyCovMatrix_def, ProbabilityTheory.nuggetMatrix_off_diag _ _ hij, priorGram_apply]

/-- At zero noise variance $\sigma_\varepsilon^2 = 0$, `noisyCovMatrix` reduces to
`priorGram`. -/
@[simp, grind =]
theorem noisyCovMatrix_zero {X T : Type*} (k : (X × T) → (X × T) → ℝ) {n : ℕ}
    (pts : Fin n → X × T) :
    noisyCovMatrix k 0 pts = priorGram k pts :=
  ProbabilityTheory.nuggetMatrix_zero (priorGram k pts)

/-- Symmetry of `noisyCovMatrix` when `k` is symmetric. -/
theorem isSymm_noisyCovMatrix {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    (hk : ∀ p q, k p q = k q p) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) :
    (noisyCovMatrix k noiseVar pts).IsSymm :=
  ProbabilityTheory.isSymm_nuggetMatrix (isSymm_priorGram hk pts) noiseVar

/-- Positive definiteness of `noisyCovMatrix` when `priorGram k pts` is positive semidefinite
and `0 < noiseVar`. -/
theorem posDef_noisyCovMatrix_of_posSemidef {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    {n : ℕ} {pts : Fin n → X × T} (hK : (priorGram k pts).PosSemidef)
    {noiseVar : ℝ} (hnoise : 0 < noiseVar) :
    (noisyCovMatrix k noiseVar pts).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef hK hnoise

/-- Positive definiteness of `noisyCovMatrix` when `priorGram k pts` is positive definite and
`0 ≤ noiseVar`. -/
theorem posDef_noisyCovMatrix_of_posDef {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    {n : ℕ} {pts : Fin n → X × T} (hK : (priorGram k pts).PosDef)
    {noiseVar : ℝ} (hnoise : 0 ≤ noiseVar) :
    (noisyCovMatrix k noiseVar pts).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posDef hK hnoise

/-- Cross-covariance vector $\mathbf{k}_n(\mathbf{x}, t) \in \mathbb{R}^n$ with entries
$k((\mathbf{x}, t), (\mathbf{x}_i, t_i))$. -/
def crossCovVec {X T : Type*} (k : (X × T) → (X × T) → ℝ) {n : ℕ}
    (pts : Fin n → X × T) (x : X) (t : T) : Fin n → ℝ :=
  fun i ↦ k (x, t) (pts i)

/-- Unfolding equation for `crossCovVec`. -/
lemma crossCovVec_def {X T : Type*} (k : (X × T) → (X × T) → ℝ) {n : ℕ}
    (pts : Fin n → X × T) (x : X) (t : T) :
    crossCovVec k pts x t = fun i ↦ k (x, t) (pts i) := rfl

/-- Entrywise evaluation of `crossCovVec`. -/
@[simp, grind =]
lemma crossCovVec_apply {X T : Type*} (k : (X × T) → (X × T) → ℝ) {n : ℕ}
    (pts : Fin n → X × T) (x : X) (t : T) (i : Fin n) :
    crossCovVec k pts x t i = k (x, t) (pts i) := rfl

/-- Zero-mean Gaussian process posterior predictive mean
$\mu_n(\mathbf{x}, t) = \mathbf{y}_n^\top \mathbf{K}_n^{-1} \mathbf{k}_n(\mathbf{x}, t)$,
defined via `ProbabilityTheory.simpleKrigingMean` at prior mean $0$. -/
noncomputable def gpPosteriorMean {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ) (x : X) (t : T) : ℝ :=
  ProbabilityTheory.simpleKrigingMean
    (noisyCovMatrix k noiseVar pts) (crossCovVec k pts x t) obs 0

/-- Unfolding equation for `gpPosteriorMean`. -/
lemma gpPosteriorMean_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ) (x : X) (t : T) :
    gpPosteriorMean k noiseVar pts obs x t =
      ProbabilityTheory.simpleKrigingMean
        (noisyCovMatrix k noiseVar pts) (crossCovVec k pts x t) obs 0 := rfl

/-- Evaluation of `gpPosteriorMean` as $\mathbf{y}_n^\top \mathbf{K}_n^{-1}
\mathbf{k}_n(\mathbf{x}, t)$. -/
@[simp, grind =]
lemma gpPosteriorMean_apply {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ) (x : X) (t : T) :
    gpPosteriorMean k noiseVar pts obs x t =
      dotProduct obs ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts x t) := by
  simp [gpPosteriorMean_def, ProbabilityTheory.simpleKrigingMean_def]

private lemma dotProduct_mulVec_comm {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (x y : n → ℝ) :
    dotProduct x (A *ᵥ y) = dotProduct y (A *ᵥ x) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]

/-- Symmetric evaluation of `gpPosteriorMean` as $\mathbf{k}_n(\mathbf{x}, t)^\top
\mathbf{K}_n^{-1} \mathbf{y}_n$. -/
theorem gpPosteriorMean_eq_dotProduct_inv_mulVec {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p) (noiseVar : ℝ) {n : ℕ}
    (pts : Fin n → X × T) (obs : Fin n → ℝ) (x : X) (t : T) :
    gpPosteriorMean k noiseVar pts obs x t =
      dotProduct (crossCovVec k pts x t) ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ obs) := by
  rw [gpPosteriorMean_apply, dotProduct_mulVec_comm
    (isSymm_noisyCovMatrix hk noiseVar pts).inv]

/-- Zero-mean Gaussian process posterior predictive covariance
$\mathrm{cov}_n(p_1, p_2) = k(p_1, p_2) -
\mathbf{k}_n(p_1)^\top \mathbf{K}_n^{-1} \mathbf{k}_n(p_2)$. -/
noncomputable def gpPosteriorCov {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (p₁ p₂ : X × T) : ℝ :=
  k p₁ p₂ - dotProduct (crossCovVec k pts p₁.1 p₁.2)
    ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts p₂.1 p₂.2)

/-- Unfolding equation for `gpPosteriorCov`. -/
lemma gpPosteriorCov_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (p₁ p₂ : X × T) :
    gpPosteriorCov k noiseVar pts p₁ p₂ =
      k p₁ p₂ - dotProduct (crossCovVec k pts p₁.1 p₁.2)
        ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts p₂.1 p₂.2) := rfl

/-- Evaluation of `gpPosteriorCov`. -/
@[simp, grind =]
lemma gpPosteriorCov_apply {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (p₁ p₂ : X × T) :
    gpPosteriorCov k noiseVar pts p₁ p₂ =
      k p₁ p₂ - dotProduct (crossCovVec k pts p₁.1 p₁.2)
        ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts p₂.1 p₂.2) := rfl

/-- Zero-mean Gaussian process posterior predictive variance
$\sigma_n^2(\mathbf{x}, t) = \mathrm{cov}_n((\mathbf{x}, t), (\mathbf{x}, t))$. -/
noncomputable def gpPosteriorVar {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (x : X) (t : T) : ℝ :=
  gpPosteriorCov k noiseVar pts (x, t) (x, t)

/-- Unfolding equation for `gpPosteriorVar`. -/
lemma gpPosteriorVar_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (x : X) (t : T) :
    gpPosteriorVar k noiseVar pts x t = gpPosteriorCov k noiseVar pts (x, t) (x, t) := rfl

/-- Evaluation of `gpPosteriorVar`. -/
@[simp, grind =]
lemma gpPosteriorVar_apply {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (x : X) (t : T) :
    gpPosteriorVar k noiseVar pts x t =
      k (x, t) (x, t) - dotProduct (crossCovVec k pts x t)
        ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts x t) := rfl

/-- Predictive observation variance
$\sigma_{n, \mathrm{obs}}^2(\mathbf{x}, t) = \sigma_n^2(\mathbf{x}, t) + \sigma_\varepsilon^2$
of a noisy oracle evaluation $y_{n+1} \sim \mathcal{N}(\mu_n(\mathbf{x}, t),
\sigma_n^2(\mathbf{x}, t) + \sigma_\varepsilon^2)$. -/
noncomputable def gpObsVar {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (x : X) (t : T) : ℝ :=
  gpPosteriorVar k noiseVar pts x t + noiseVar

/-- Unfolding equation for `gpObsVar`. -/
lemma gpObsVar_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (x : X) (t : T) :
    gpObsVar k noiseVar pts x t = gpPosteriorVar k noiseVar pts x t + noiseVar := rfl

/-- Evaluation of `gpObsVar`. -/
@[simp, grind =]
lemma gpObsVar_apply {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (x : X) (t : T) :
    gpObsVar k noiseVar pts x t =
      k (x, t) (x, t) - dotProduct (crossCovVec k pts x t)
        ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts x t) + noiseVar := rfl

/-- Bridge between `gpPosteriorVar` and `ProbabilityTheory.simpleKrigingVar` when the prior
marginal variance at $(\mathbf{x}, t)$ is $k((\mathbf{x}, t), (\mathbf{x}, t)) = 1$. -/
theorem gpPosteriorVar_eq_simpleKrigingVar {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    {x : X} {t : T} (hkxx : k (x, t) (x, t) = 1) :
    gpPosteriorVar k noiseVar pts x t =
      ProbabilityTheory.simpleKrigingVar
        (noisyCovMatrix k noiseVar pts) (crossCovVec k pts x t) 1 := by
  rw [gpPosteriorVar_apply, hkxx, ProbabilityTheory.simpleKrigingVar_def, one_mul]

/-- Exact training-site interpolation in the noise-free limit $\sigma_\varepsilon^2 = 0$: when
`k` is symmetric and `priorGram k pts` is nonsingular, $\mu_n(\mathbf{x}_i, t_i) = y_i$. -/
theorem gpPosteriorMean_eq_of_zero_noise {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p) {n : ℕ}
    {pts : Fin n → X × T} (hdet : (priorGram k pts).det ≠ 0)
    (obs : Fin n → ℝ) (i : Fin n) :
    gpPosteriorMean k 0 pts obs (pts i).1 (pts i).2 = obs i := by
  have hcol : crossCovVec k pts (pts i).1 (pts i).2 = fun j ↦ priorGram k pts j i := by
    ext j
    simp [crossCovVec_apply, priorGram_apply, hk]
  rw [gpPosteriorMean_def, noisyCovMatrix_zero, hcol]
  exact ProbabilityTheory.simpleKrigingMean_col_eq hdet obs 0 i

/-- Nonnegativity of `gpPosteriorVar` whenever the augmented prior Gram matrix on
`Fin.snoc pts (x, t)` is positive semidefinite and `0 ≤ noiseVar`. -/
theorem gpPosteriorVar_nonneg {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    {n : ℕ} {pts : Fin n → X × T} {x : X} {t : T}
    (hG : (priorGram k (Fin.snoc pts (x, t))).PosSemidef)
    {noiseVar : ℝ} (hnoise : 0 ≤ noiseVar) :
    0 ≤ gpPosteriorVar k noiseVar pts x t := by
  have hG_symm : (priorGram k (Fin.snoc pts (x, t))).IsSymm := hG.isHermitian.isSymm
  have hkv : ∀ i : Fin n, k (pts i) (x, t) = k (x, t) (pts i) := by
    intro i
    have h := hG_symm.apply (Fin.last n) (Fin.castSucc i)
    simpa [priorGram_apply] using h
  have hK0_psd : (priorGram k pts).PosSemidef := by
    have hsub := hG.submatrix Fin.castSucc
    have heq : (priorGram k (Fin.snoc pts (x, t))).submatrix Fin.castSucc Fin.castSucc =
        priorGram k pts := by
      ext i j
      simp [priorGram_apply]
    rwa [heq] at hsub
  have hK_psd : (noisyCovMatrix k noiseVar pts).PosSemidef := by
    rw [noisyCovMatrix_def, ProbabilityTheory.nuggetMatrix_def]
    exact hK0_psd.add (Matrix.PosSemidef.one.smul hnoise)
  by_cases hdet : (noisyCovMatrix k noiseVar pts).det = 0
  · have hnotunit : ¬ IsUnit (noisyCovMatrix k noiseVar pts).det := by
      rw [hdet]
      exact not_isUnit_zero
    rw [gpPosteriorVar_apply, Matrix.nonsing_inv_apply_not_isUnit _ hnotunit,
      Matrix.zero_mulVec, dotProduct_zero, sub_zero]
    have hdiag := hG.diag_nonneg (i := Fin.last n)
    simpa [priorGram_apply] using hdiag
  · have hK_pd : (noisyCovMatrix k noiseVar pts).PosDef :=
      hK_psd.posDef_iff_det_ne_zero.mpr hdet
    let d_aug : Fin (n + 1) → ℝ := Fin.snoc (fun _ : Fin n ↦ noiseVar) 0
    have hd_aug : 0 ≤ d_aug := by
      intro i
      refine Fin.lastCases ?_ (fun _ ↦ ?_) i
      · simp [d_aug]
      · simpa [d_aug] using hnoise
    have hN_psd : (priorGram k (Fin.snoc pts (x, t)) + Matrix.diagonal d_aug).PosSemidef :=
      hG.add (Matrix.PosSemidef.diagonal hd_aug)
    have hblock : (Matrix.fromBlocks (noisyCovMatrix k noiseVar pts)
        (Matrix.of fun i (_ : Fin 1) ↦ crossCovVec k pts x t i)
        (Matrix.of fun (_ : Fin 1) j ↦ crossCovVec k pts x t j)
        (Matrix.of fun (_ _ : Fin 1) ↦ k (x, t) (x, t))).PosSemidef := by
      have hsub := hN_psd.submatrix finSumFinEquiv
      have heq : (priorGram k (Fin.snoc pts (x, t)) + Matrix.diagonal d_aug).submatrix
          finSumFinEquiv finSumFinEquiv =
          Matrix.fromBlocks (noisyCovMatrix k noiseVar pts)
            (Matrix.of fun i (_ : Fin 1) ↦ crossCovVec k pts x t i)
            (Matrix.of fun (_ : Fin 1) j ↦ crossCovVec k pts x t j)
            (Matrix.of fun (_ _ : Fin 1) ↦ k (x, t) (x, t)) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · change (priorGram k (Fin.snoc pts (x, t)) + Matrix.diagonal d_aug)
              (Fin.castSucc i) (Fin.castSucc j) =
            noisyCovMatrix k noiseVar pts i j
          simp [d_aug, Matrix.diagonal_apply, Matrix.one_apply]
        · fin_cases j
          change (priorGram k (Fin.snoc pts (x, t)) + Matrix.diagonal d_aug)
              (Fin.castSucc i) (Fin.last n) = crossCovVec k pts x t i
          simp [hkv i]
        · fin_cases i
          change (priorGram k (Fin.snoc pts (x, t)) + Matrix.diagonal d_aug)
              (Fin.last n) (Fin.castSucc j) = crossCovVec k pts x t j
          have hne : (Fin.last n : Fin (n + 1)) ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
          simp [Matrix.diagonal_apply_ne _ hne]
        · fin_cases i
          fin_cases j
          change (priorGram k (Fin.snoc pts (x, t)) + Matrix.diagonal d_aug)
              (Fin.last n) (Fin.last n) = k (x, t) (x, t)
          simp [d_aug]
      rwa [heq] at hsub
    rw [gpPosteriorVar_apply]
    exact ProbabilityTheory.schurComplement_nonneg_of_fromBlocks_posSemidef hK_pd hblock

/-- Strict positivity of `gpObsVar` when the augmented prior Gram matrix on `Fin.snoc pts (x, t)`
is positive semidefinite and `0 < noiseVar`. -/
theorem gpObsVar_pos {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    {n : ℕ} {pts : Fin n → X × T} {x : X} {t : T}
    (hG : (priorGram k (Fin.snoc pts (x, t))).PosSemidef)
    {noiseVar : ℝ} (hnoise : 0 < noiseVar) :
    0 < gpObsVar k noiseVar pts x t := by
  rw [gpObsVar_def]
  exact add_pos_of_nonneg_of_pos (gpPosteriorVar_nonneg hG hnoise.le) hnoise

end GaussianProcessPosterior

/-! ### One-step augmentation and recursive Schur-complement updates -/

section RecursiveSchurUpdate

private lemma dotProduct_snoc {n : ℕ} (u₁ u₂ : Fin n → ℝ) (c₁ c₂ : ℝ) :
    dotProduct (Fin.snoc u₁ c₁) (Fin.snoc u₂ c₂) = dotProduct u₁ u₂ + c₁ * c₂ := by
  simp [dotProduct, Fin.sum_univ_castSucc]

private lemma crossCovVec_snoc {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    {n : ℕ} (pts : Fin n → X × T) (pNew : X × T) (x : X) (t : T) :
    crossCovVec k (Fin.snoc pts pNew) x t =
      Fin.snoc (crossCovVec k pts x t) (k (x, t) pNew) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [crossCovVec_apply]
  · simp [crossCovVec_apply]

private lemma noisyCovMatrix_snoc_mulVec {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (xNew : X) (tNew : T)
    (u : Fin n → ℝ) (c : ℝ) :
    noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew)) *ᵥ Fin.snoc u c =
      Fin.snoc
        (noisyCovMatrix k noiseVar pts *ᵥ u + c • crossCovVec k pts xNew tNew)
        (dotProduct (crossCovVec k pts xNew tNew) u +
          (k (xNew, tNew) (xNew, tNew) + noiseVar) * c) := by
  ext i
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · rw [Fin.snoc_last, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hdiag : noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew))
        (Fin.last n) (Fin.last n) = k (xNew, tNew) (xNew, tNew) + noiseVar := by
      simp
    have hoff : ∀ j : Fin n, noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew))
        (Fin.last n) (Fin.castSucc j) = crossCovVec k pts xNew tNew j := by
      intro j
      have hne : (Fin.last n : Fin (n + 1)) ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
      simp [hne]
    simp_rw [Fin.snoc_castSucc, Fin.snoc_last, hoff, hdiag]
    rfl
  · rw [Fin.snoc_castSucc, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hoff : noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew))
        (Fin.castSucc i₀) (Fin.last n) = crossCovVec k pts xNew tNew i₀ := by
      have hne : Fin.castSucc i₀ ≠ Fin.last n := (Fin.castSucc_lt_last i₀).ne
      simp [hne, hk]
    have hblock : ∀ j : Fin n, noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew))
        (Fin.castSucc i₀) (Fin.castSucc j) = noisyCovMatrix k noiseVar pts i₀ j := by
      intro j
      simp [noisyCovMatrix_apply, Matrix.one_apply]
    simp_rw [Fin.snoc_castSucc, Fin.snoc_last, hoff, hblock]
    simp [Matrix.mulVec, dotProduct, mul_comm c]

/-- Strict positivity of `gpObsVar` directly from positive definiteness of the augmented noisy
covariance matrix on `Fin.snoc pts (x, t)`. -/
theorem gpObsVar_pos_of_posDef {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T} {x : X} {t : T}
    (hM : (noisyCovMatrix k noiseVar (Fin.snoc pts (x, t))).PosDef) :
    0 < gpObsVar k noiseVar pts x t := by
  set M := noisyCovMatrix k noiseVar (Fin.snoc pts (x, t))
  have hM_symm : M.IsSymm := hM.isHermitian.isSymm
  have hK_pd : (noisyCovMatrix k noiseVar pts).PosDef := by
    have hsub := hM.submatrix (Fin.castSucc_injective n)
    have heq : M.submatrix Fin.castSucc Fin.castSucc = noisyCovMatrix k noiseVar pts := by
      ext i j
      simp [M, noisyCovMatrix_apply, Matrix.one_apply]
    rwa [heq] at hsub
  set v := crossCovVec k pts x t
  set u := (noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ v
  have hKu : noisyCovMatrix k noiseVar pts *ᵥ u = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK_pd.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  set z : Fin (n + 1) → ℝ := Fin.snoc (-u) 1
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hlast := congrFun hz0 (Fin.last n)
    simp [z] at hlast
  have hMz : M *ᵥ z = Fin.snoc (0 : Fin n → ℝ) (gpObsVar k noiseVar pts x t) := by
    ext i
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · rw [Fin.snoc_last, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      have hdiag : M (Fin.last n) (Fin.last n) = k (x, t) (x, t) + noiseVar := by
        simp [M]
      have hoff : ∀ j : Fin n, M (Fin.last n) (Fin.castSucc j) = v j := by
        intro j
        have hne : (Fin.last n : Fin (n + 1)) ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
        simp [M, v, hne]
      simp_rw [z, Fin.snoc_castSucc, Fin.snoc_last, hoff, hdiag]
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, mul_one]
      rw [gpObsVar_apply]
      change -(dotProduct v u) + (k (x, t) (x, t) + noiseVar) =
        k (x, t) (x, t) - dotProduct v u + noiseVar
      ring
    · rw [Fin.snoc_castSucc, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      have hoff : M (Fin.castSucc i₀) (Fin.last n) = v i₀ := by
        have hsymm := hM_symm.apply (Fin.last n) (Fin.castSucc i₀)
        have hne : (Fin.last n : Fin (n + 1)) ≠ Fin.castSucc i₀ :=
          (Fin.castSucc_lt_last i₀).ne'
        have hlast := noisyCovMatrix_off_diag k noiseVar (Fin.snoc pts (x, t)) hne
        simpa [M, v, crossCovVec_apply] using hsymm.trans hlast
      have hblock : ∀ j : Fin n,
          M (Fin.castSucc i₀) (Fin.castSucc j) = noisyCovMatrix k noiseVar pts i₀ j := by
        intro j
        simp [M, noisyCovMatrix_apply, Matrix.one_apply]
      simp_rw [z, Fin.snoc_castSucc, Fin.snoc_last, hoff, hblock]
      have hKui : (noisyCovMatrix k noiseVar pts *ᵥ (-u)) i₀ = -v i₀ := by
        rw [Matrix.mulVec_neg, Pi.neg_apply, hKu]
      change (noisyCovMatrix k noiseVar pts *ᵥ (-u)) i₀ + v i₀ * 1 = 0
      rw [hKui, mul_one, neg_add_cancel]
  have hpos := hM.dotProduct_mulVec_pos hz_ne
  rw [star_trivial, hMz, dotProduct_snoc, dotProduct_zero, zero_add, one_mul] at hpos
  exact hpos

/-- Positive definiteness preservation under one-step point augmentation: if $\mathbf{K}_n$ is
positive definite, $k$ is symmetric, and $\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{new}},
t_{\mathrm{new}}) > 0$, then $\mathbf{K}_{n+1}$ is positive definite. -/
theorem posDef_noisyCovMatrix_snoc {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    (hk : ∀ p q, k p q = k q p) {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    {xNew : X} {tNew : T}
    (hs : 0 < gpObsVar k noiseVar pts xNew tNew) :
    (noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew))).PosDef := by
  set K := noisyCovMatrix k noiseVar pts
  set v := crossCovVec k pts xNew tNew
  set w := K⁻¹ *ᵥ v
  have hK_symm : K.IsSymm := isSymm_noisyCovMatrix hk noiseVar pts
  have hKw : K *ᵥ w = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact isSymm_noisyCovMatrix hk noiseVar (Fin.snoc pts (xNew, tNew))
  · set u : Fin n → ℝ := fun i ↦ z (Fin.castSucc i)
    set c : ℝ := z (Fin.last n)
    have hz_eq : z = Fin.snoc u c := by
      ext i
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · simp [c]
      · simp [u]
    rw [star_trivial, hz_eq, noisyCovMatrix_snoc_mulVec hk noiseVar pts xNew tNew u c,
      dotProduct_snoc]
    have hsymm_uw : dotProduct w (K *ᵥ u) = dotProduct u v := by
      rw [dotProduct_mulVec_comm hK_symm, hKw, dotProduct_comm]
    have hquad : dotProduct u (K *ᵥ u + c • v) +
        c * (dotProduct v u + (k (xNew, tNew) (xNew, tNew) + noiseVar) * c) =
        dotProduct (u + c • w) (K *ᵥ (u + c • w)) +
          gpObsVar k noiseVar pts xNew tNew * c ^ 2 := by
      have hwv : dotProduct w v = dotProduct v w := dotProduct_comm w v
      rw [dotProduct_add, dotProduct_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        hKw, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_dotProduct, hsymm_uw, dotProduct_comm u v, hwv, gpObsVar_apply]
      dsimp only [K, v, w]
      simp only [smul_eq_mul]
      ring
    rw [hquad]
    rcases eq_or_ne c 0 with hc0 | hc
    · have hu_ne : u ≠ 0 := by
        intro hu0
        apply hz
        rw [hz_eq, hu0, hc0]
        ext i
        refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
      have hpos1 : 0 < dotProduct (u + c • w) (K *ᵥ (u + c • w)) := by
        simpa [hc0] using hK.dotProduct_mulVec_pos hu_ne
      rw [hc0] at hpos1 ⊢
      linarith
    · have hnn1 : 0 ≤ dotProduct (u + c • w) (K *ᵥ (u + c • w)) := by
        simpa using hK.posSemidef.dotProduct_mulVec_nonneg (u + c • w)
      have hpos2 : 0 < gpObsVar k noiseVar pts xNew tNew * c ^ 2 :=
        mul_pos hs (sq_pos_of_ne_zero hc)
      linarith

/-- Rank-one $\mathcal{O}((n + 1)^2)$ inverse matrix-vector product update:
for $s = \sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{new}}, t_{\mathrm{new}}) > 0$ and
$\alpha = (c - \mathbf{v}^\top \mathbf{K}_n^{-1} \mathbf{u}) / s$,
$$\mathbf{K}_{n+1}^{-1} \begin{pmatrix} \mathbf{u} \\ c \end{pmatrix} =
\begin{pmatrix} \mathbf{K}_n^{-1} \mathbf{u} - \alpha \mathbf{K}_n^{-1} \mathbf{v} \\
\alpha \end{pmatrix}.$$ -/
theorem noisyCovMatrix_snoc_inv_mulVec {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    (hk : ∀ p q, k p q = k q p) {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    {xNew : X} {tNew : T}
    (hs : 0 < gpObsVar k noiseVar pts xNew tNew)
    (u : Fin n → ℝ) (c : ℝ) :
    (noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew)))⁻¹ *ᵥ Fin.snoc u c =
      Fin.snoc
        ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ u -
          ((c - dotProduct (crossCovVec k pts xNew tNew)
            ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ u)) /
            gpObsVar k noiseVar pts xNew tNew) •
            ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts xNew tNew))
        ((c - dotProduct (crossCovVec k pts xNew tNew)
          ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ u)) /
          gpObsVar k noiseVar pts xNew tNew) := by
  have hK1 : (noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew))).PosDef :=
    posDef_noisyCovMatrix_snoc hk hK hs
  apply hK1.mulVec_injective
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK1.det_pos.ne'.isUnit,
    Matrix.one_mulVec]
  set K := noisyCovMatrix k noiseVar pts
  set v := crossCovVec k pts xNew tNew
  set s := gpObsVar k noiseVar pts xNew tNew
  set α := (c - dotProduct v (K⁻¹ *ᵥ u)) / s
  rw [noisyCovMatrix_snoc_mulVec hk noiseVar pts xNew tNew]
  have hKu : K *ᵥ (K⁻¹ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hKv : K *ᵥ (K⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  congr 1
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hKu, hKv, sub_add_cancel]
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hs_eq : k (xNew, tNew) (xNew, tNew) + noiseVar - dotProduct v (K⁻¹ *ᵥ v) = s := by
      simp only [s, gpObsVar_apply, v, K]
      ring
    have hcalc : dotProduct v (K⁻¹ *ᵥ u) - α * dotProduct v (K⁻¹ *ᵥ v) +
        (k (xNew, tNew) (xNew, tNew) + noiseVar) * α =
        dotProduct v (K⁻¹ *ᵥ u) + α * s := by
      rw [← hs_eq]
      ring
    rw [hcalc]
    dsimp [α]
    have hs_ne : s ≠ 0 := hs.ne'
    field_simp
    ring

private lemma single_castSucc {n : ℕ} (j : Fin n) :
    (Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (n + 1) → ℝ) =
      Fin.snoc (Pi.single j 1) 0 := by
  ext m
  refine Fin.lastCases ?_ (fun m₀ ↦ ?_) m
  · simp [(Fin.castSucc_lt_last j).ne']
  · simp [Pi.single_apply]

private lemma single_last (n : ℕ) :
    (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) = Fin.snoc 0 1 := by
  ext m
  refine Fin.lastCases ?_ (fun m₀ ↦ ?_) m
  · simp
  · simp [(Fin.castSucc_lt_last m₀).ne]

/-- Leading $n \times n$ block entry of $\mathbf{K}_{n+1}^{-1}$ under one-step augmentation:
$(\mathbf{K}_{n+1}^{-1})_{i, j} = (\mathbf{K}_n^{-1})_{i, j} +
(\mathbf{K}_n^{-1} \mathbf{v})_i (\mathbf{K}_n^{-1} \mathbf{v})_j / s$. -/
theorem noisyCovMatrix_snoc_inv_castSucc_castSucc {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    {xNew : X} {tNew : T}
    (hs : 0 < gpObsVar k noiseVar pts xNew tNew) (i j : Fin n) :
    (noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew)))⁻¹
        (Fin.castSucc i) (Fin.castSucc j) =
      (noisyCovMatrix k noiseVar pts)⁻¹ i j +
        ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts xNew tNew) i *
          ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts xNew tNew) j /
          gpObsVar k noiseVar pts xNew tNew := by
  have hdot : dotProduct (crossCovVec k pts xNew tNew)
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ Pi.single j 1) =
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts xNew tNew) j := by
    rw [dotProduct_mulVec_comm (isSymm_noisyCovMatrix hk noiseVar pts).inv,
      single_dotProduct, one_mul]
  have hmul := congrFun (noisyCovMatrix_snoc_inv_mulVec hk hK hs (Pi.single j 1) 0)
    (Fin.castSucc i)
  rw [← single_castSucc j, Matrix.mulVec_single_one, Matrix.col_apply, Fin.snoc_castSucc,
    hdot] at hmul
  rw [hmul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply]
  ring

/-- Right-column off-diagonal entry of $\mathbf{K}_{n+1}^{-1}$ under one-step augmentation:
$(\mathbf{K}_{n+1}^{-1})_{i, n} = -(\mathbf{K}_n^{-1} \mathbf{v})_i / s$. -/
theorem noisyCovMatrix_snoc_inv_castSucc_last {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    {xNew : X} {tNew : T}
    (hs : 0 < gpObsVar k noiseVar pts xNew tNew) (i : Fin n) :
    (noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew)))⁻¹
        (Fin.castSucc i) (Fin.last n) =
      -(((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts xNew tNew) i /
        gpObsVar k noiseVar pts xNew tNew) := by
  have hmul := congrFun (noisyCovMatrix_snoc_inv_mulVec hk hK hs 0 1) (Fin.castSucc i)
  rw [← single_last n, Matrix.mulVec_single_one, Matrix.col_apply, Fin.snoc_castSucc] at hmul
  rw [hmul]
  simp only [Matrix.mulVec_zero, dotProduct_zero, sub_zero, zero_sub, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Bottom-row off-diagonal entry of $\mathbf{K}_{n+1}^{-1}$ under one-step augmentation:
$(\mathbf{K}_{n+1}^{-1})_{n, j} = -(\mathbf{K}_n^{-1} \mathbf{v})_j / s$. -/
theorem noisyCovMatrix_snoc_inv_last_castSucc {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    {xNew : X} {tNew : T}
    (hs : 0 < gpObsVar k noiseVar pts xNew tNew) (j : Fin n) :
    (noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew)))⁻¹
        (Fin.last n) (Fin.castSucc j) =
      -(((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts xNew tNew) j /
        gpObsVar k noiseVar pts xNew tNew) := by
  have hdot : dotProduct (crossCovVec k pts xNew tNew)
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ Pi.single j 1) =
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts xNew tNew) j := by
    rw [dotProduct_mulVec_comm (isSymm_noisyCovMatrix hk noiseVar pts).inv,
      single_dotProduct, one_mul]
  have hmul := congrFun (noisyCovMatrix_snoc_inv_mulVec hk hK hs (Pi.single j 1) 0)
    (Fin.last n)
  rw [← single_castSucc j, Matrix.mulVec_single_one, Matrix.col_apply, Fin.snoc_last,
    hdot] at hmul
  rw [hmul]
  ring

/-- Bottom-right diagonal entry of $\mathbf{K}_{n+1}^{-1}$ under one-step augmentation:
$(\mathbf{K}_{n+1}^{-1})_{n, n} = 1 / s$. -/
theorem noisyCovMatrix_snoc_inv_last_last {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    {xNew : X} {tNew : T}
    (hs : 0 < gpObsVar k noiseVar pts xNew tNew) :
    (noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew)))⁻¹
        (Fin.last n) (Fin.last n) =
      (gpObsVar k noiseVar pts xNew tNew)⁻¹ := by
  have hmul := congrFun (noisyCovMatrix_snoc_inv_mulVec hk hK hs 0 1) (Fin.last n)
  rw [← single_last n, Matrix.mulVec_single_one, Matrix.col_apply, Fin.snoc_last] at hmul
  rw [hmul]
  simp

/-- Complete entrywise rank-one update of $\mathbf{K}_{n+1}^{-1}$ from $\mathbf{K}_n^{-1}$,
exhibiting all four blocks in $\mathcal{O}((n + 1)^2)$ operations. -/
theorem noisyCovMatrix_snoc_inv_apply {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    {xNew : X} {tNew : T}
    (hs : 0 < gpObsVar k noiseVar pts xNew tNew) (i j : Fin (n + 1)) :
    (noisyCovMatrix k noiseVar (Fin.snoc pts (xNew, tNew)))⁻¹ i j =
      Fin.lastCases
        (Fin.lastCases (gpObsVar k noiseVar pts xNew tNew)⁻¹
          (fun j₀ ↦ -(((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ
            crossCovVec k pts xNew tNew) j₀ /
            gpObsVar k noiseVar pts xNew tNew)) j)
        (fun i₀ ↦ Fin.lastCases
          (-(((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ
            crossCovVec k pts xNew tNew) i₀ /
            gpObsVar k noiseVar pts xNew tNew))
          (fun j₀ ↦ (noisyCovMatrix k noiseVar pts)⁻¹ i₀ j₀ +
            ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ
              crossCovVec k pts xNew tNew) i₀ *
              ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ
                crossCovVec k pts xNew tNew) j₀ /
              gpObsVar k noiseVar pts xNew tNew) j) i := by
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · simpa using noisyCovMatrix_snoc_inv_last_last hk hK hs
  · simpa using noisyCovMatrix_snoc_inv_last_castSucc hk hK hs j₀
  · simpa using noisyCovMatrix_snoc_inv_castSucc_last hk hK hs i₀
  · simpa using noisyCovMatrix_snoc_inv_castSucc_castSucc hk hK hs i₀ j₀

/-- Exact recursive Gaussian process posterior mean update under one-step augmentation:
$$\mu_{n+1}(\mathbf{x}_q, T \mid (\mathbf{x}_{\mathrm{new}}, t_{\mathrm{new}}), y_{\mathrm{new}}) =
\mu_n(\mathbf{x}_q, T) +
\frac{\mathrm{cov}_n((\mathbf{x}_q, T), (\mathbf{x}_{\mathrm{new}}, t_{\mathrm{new}}))}
{\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{new}}, t_{\mathrm{new}})}
\bigl(y_{\mathrm{new}} - \mu_n(\mathbf{x}_{\mathrm{new}}, t_{\mathrm{new}})\bigr).$$ -/
theorem gpPosteriorMean_snoc_eq {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    (hk : ∀ p q, k p q = k q p) {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) {xNew : X} {tNew : T}
    (hs : 0 < gpObsVar k noiseVar pts xNew tNew)
    (xq : X) (T_hor : T) (yNew : ℝ) :
    gpPosteriorMean k noiseVar (Fin.snoc pts (xNew, tNew))
      (Fin.snoc obs yNew) xq T_hor =
      gpPosteriorMean k noiseVar pts obs xq T_hor +
        (gpPosteriorCov k noiseVar pts (xq, T_hor) (xNew, tNew) /
          gpObsVar k noiseVar pts xNew tNew) *
          (yNew - gpPosteriorMean k noiseVar pts obs xNew tNew) := by
  rw [gpPosteriorMean_eq_dotProduct_inv_mulVec hk, crossCovVec_snoc,
    noisyCovMatrix_snoc_inv_mulVec hk hK hs obs yNew, dotProduct_snoc,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hμ_q : dotProduct (crossCovVec k pts xq T_hor)
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ obs) =
      gpPosteriorMean k noiseVar pts obs xq T_hor :=
    (gpPosteriorMean_eq_dotProduct_inv_mulVec hk noiseVar pts obs xq T_hor).symm
  have hμ_new : dotProduct (crossCovVec k pts xNew tNew)
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ obs) =
      gpPosteriorMean k noiseVar pts obs xNew tNew :=
    (gpPosteriorMean_eq_dotProduct_inv_mulVec hk noiseVar pts obs xNew tNew).symm
  have hcov : k (xq, T_hor) (xNew, tNew) - dotProduct (crossCovVec k pts xq T_hor)
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts xNew tNew) =
      gpPosteriorCov k noiseVar pts (xq, T_hor) (xNew, tNew) :=
    (gpPosteriorCov_apply k noiseVar pts (xq, T_hor) (xNew, tNew)).symm
  rw [hμ_q, hμ_new, ← hcov]
  ring

/-- Explicit affine representation of the updated horizon posterior mean as a function of the
simulated observation $y_{\mathrm{new}}$:
$$\mu_{n+1}(\mathbf{x}_q, T \mid (\mathbf{x}_{\mathrm{new}}, t_{\mathrm{new}}), y_{\mathrm{new}}) =
a_n(\mathbf{x}_q, \mathbf{x}_{\mathrm{new}}) +
w_n(\mathbf{x}_q, \mathbf{x}_{\mathrm{new}})\, y_{\mathrm{new}}.$$ -/
theorem gpPosteriorMean_snoc_affine {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    (hk : ∀ p q, k p q = k q p) {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) {xNew : X} {tNew : T}
    (hs : 0 < gpObsVar k noiseVar pts xNew tNew)
    (xq : X) (T_hor : T) (yNew : ℝ) :
    gpPosteriorMean k noiseVar (Fin.snoc pts (xNew, tNew))
      (Fin.snoc obs yNew) xq T_hor =
      (gpPosteriorMean k noiseVar pts obs xq T_hor -
        (gpPosteriorCov k noiseVar pts (xq, T_hor) (xNew, tNew) /
          gpObsVar k noiseVar pts xNew tNew) *
          gpPosteriorMean k noiseVar pts obs xNew tNew) +
        (gpPosteriorCov k noiseVar pts (xq, T_hor) (xNew, tNew) /
          gpObsVar k noiseVar pts xNew tNew) * yNew := by
  rw [gpPosteriorMean_snoc_eq hk hK obs hs xq T_hor yNew]
  ring

/-- Tower-property evaluation at the predictive mean: observing $y_{\mathrm{new}} =
\mu_n(\mathbf{x}_{\mathrm{new}}, t_{\mathrm{new}})$ leaves the posterior mean at $(\mathbf{x}_q,
T)$ unchanged. -/
theorem gpPosteriorMean_snoc_at_mean {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    (hk : ∀ p q, k p q = k q p) {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (xNew : X) (tNew : T)
    (hs : 0 < gpObsVar k noiseVar pts xNew tNew)
    (xq : X) (T_hor : T) :
    gpPosteriorMean k noiseVar (Fin.snoc pts (xNew, tNew))
      (Fin.snoc obs (gpPosteriorMean k noiseVar pts obs xNew tNew)) xq T_hor =
      gpPosteriorMean k noiseVar pts obs xq T_hor := by
  rw [gpPosteriorMean_snoc_eq hk hK obs hs xq T_hor, sub_self, mul_zero, add_zero]

/-- Symmetry of the posterior predictive covariance $\mathrm{cov}_n(p_1, p_2) =
\mathrm{cov}_n(p_2, p_1)$ when the kernel $k$ is symmetric. -/
theorem gpPosteriorCov_symm {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    (hk : ∀ p q, k p q = k q p) (noiseVar : ℝ) {n : ℕ}
    (pts : Fin n → X × T) (p₁ p₂ : X × T) :
    gpPosteriorCov k noiseVar pts p₁ p₂ = gpPosteriorCov k noiseVar pts p₂ p₁ := by
  simp only [gpPosteriorCov_apply, hk p₁ p₂]
  rw [dotProduct_mulVec_comm (isSymm_noisyCovMatrix hk noiseVar pts).inv]

/-- Exact recursive Gaussian process posterior covariance update under one-step augmentation:
$$\mathrm{cov}_{n+1}(p_1, p_2) = \mathrm{cov}_n(p_1, p_2) -
\frac{\mathrm{cov}_n(p_1, (\mathbf{x}_{\mathrm{new}}, t_{\mathrm{new}}))\,
\mathrm{cov}_n((\mathbf{x}_{\mathrm{new}}, t_{\mathrm{new}}), p_2)}
{\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{new}}, t_{\mathrm{new}})}.$$ -/
theorem gpPosteriorCov_snoc_eq {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    (hk : ∀ p q, k p q = k q p) {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    {xNew : X} {tNew : T}
    (hs : 0 < gpObsVar k noiseVar pts xNew tNew)
    (p₁ p₂ : X × T) :
    gpPosteriorCov k noiseVar (Fin.snoc pts (xNew, tNew)) p₁ p₂ =
      gpPosteriorCov k noiseVar pts p₁ p₂ -
        gpPosteriorCov k noiseVar pts p₁ (xNew, tNew) *
          gpPosteriorCov k noiseVar pts (xNew, tNew) p₂ /
          gpObsVar k noiseVar pts xNew tNew := by
  rcases p₁ with ⟨x₁, t₁⟩
  rcases p₂ with ⟨x₂, t₂⟩
  have hsymm₂ : dotProduct (crossCovVec k pts xNew tNew)
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts x₂ t₂) =
      dotProduct (crossCovVec k pts x₂ t₂)
        ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts xNew tNew) :=
    dotProduct_mulVec_comm (isSymm_noisyCovMatrix hk noiseVar pts).inv _ _
  rw [gpPosteriorCov_apply, crossCovVec_snoc, crossCovVec_snoc,
    noisyCovMatrix_snoc_inv_mulVec hk hK hs, dotProduct_snoc,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hsymm₂]
  have hcov₀ : k (x₁, t₁) (x₂, t₂) - dotProduct (crossCovVec k pts x₁ t₁)
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts x₂ t₂) =
      gpPosteriorCov k noiseVar pts (x₁, t₁) (x₂, t₂) :=
    (gpPosteriorCov_apply k noiseVar pts (x₁, t₁) (x₂, t₂)).symm
  have hcov₁ : k (x₁, t₁) (xNew, tNew) - dotProduct (crossCovVec k pts x₁ t₁)
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts xNew tNew) =
      gpPosteriorCov k noiseVar pts (x₁, t₁) (xNew, tNew) :=
    (gpPosteriorCov_apply k noiseVar pts (x₁, t₁) (xNew, tNew)).symm
  have hcov₂ : k (xNew, tNew) (x₂, t₂) - dotProduct (crossCovVec k pts x₂ t₂)
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts xNew tNew) =
      gpPosteriorCov k noiseVar pts (xNew, tNew) (x₂, t₂) := by
    rw [gpPosteriorCov_apply]
    dsimp only
    rw [dotProduct_mulVec_comm (isSymm_noisyCovMatrix hk noiseVar pts).inv]
  rw [← hcov₀, ← hcov₁, ← hcov₂, hk (x₂, t₂) (xNew, tNew)]
  ring

/-- Exact recursive Gaussian process posterior variance reduction under one-step augmentation:
$$\sigma_{n+1}^2(\mathbf{x}_q, T) = \sigma_n^2(\mathbf{x}_q, T) -
\frac{\mathrm{cov}_n((\mathbf{x}_q, T), (\mathbf{x}_{\mathrm{new}}, t_{\mathrm{new}}))^2}
{\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{new}}, t_{\mathrm{new}})}.$$ -/
theorem gpPosteriorVar_snoc_eq {X T : Type*} {k : (X × T) → (X × T) → ℝ}
    (hk : ∀ p q, k p q = k q p) {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    {xNew : X} {tNew : T}
    (hs : 0 < gpObsVar k noiseVar pts xNew tNew)
    (xq : X) (T_hor : T) :
    gpPosteriorVar k noiseVar (Fin.snoc pts (xNew, tNew)) xq T_hor =
      gpPosteriorVar k noiseVar pts xq T_hor -
        gpPosteriorCov k noiseVar pts (xq, T_hor) (xNew, tNew) ^ 2 /
          gpObsVar k noiseVar pts xNew tNew := by
  rw [gpPosteriorVar_def, gpPosteriorCov_snoc_eq hk hK hs, ← gpPosteriorVar_def,
    gpPosteriorCov_symm hk noiseVar pts (xNew, tNew) (xq, T_hor), sq]

end RecursiveSchurUpdate

end Papers.arxiv_2006_08037
