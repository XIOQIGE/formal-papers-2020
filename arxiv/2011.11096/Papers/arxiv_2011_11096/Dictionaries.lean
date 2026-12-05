module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryeongkyung Yoon, Harish S. Bhat, Braxton
   Osting, "A non-autonomous equation discovery method for time signal classification",
   arXiv:2011.11096 (v1), https://arxiv.org/abs/2011.11096v1, DOI:
   https://doi.org/10.1137/21M1405216. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import PaperLib.Data.Fin.ScaledMonomial
import PaperLib.Data.Finset.MultiIndex
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

/-!
# Polynomial and Fourier Dictionaries, Sparse NAED, and Benchmark Dynamical Systems

This module formalizes the dictionary constructions, hard-thresholding sparse optimization step,
piecewise linear signal interpolation, parameter counting formulas, and synthetic benchmark
dynamical systems from R. Yoon, H. S. Bhat, and B. Osting, *"A non-autonomous equation discovery
method for time signal classification"* (`arXiv:2011.11096v1`), all proved in Lean under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2011_11096.taylorMonomial`: multivariate Taylor monomial dictionary function
  $\xi_\alpha(h) = \prod_{i=1}^m \frac{h_i^{\alpha_i}}{\alpha_i!}$ on `EuclideanSpace ℝ (Fin m)`.
* `Papers.arxiv_2011_11096.contDiff_taylorMonomial`,
  `Papers.arxiv_2011_11096.exists_lipschitzOnWith_taylorMonomial_of_isCompact`,
  `Papers.arxiv_2011_11096.lipschitzWith_taylorMonomial_of_sum_le_one`: smoothness, local
  Lipschitz continuity on compact sets, and global $1$-Lipschitz continuity for degree $\le 1$.
* `Papers.arxiv_2011_11096.polyBasisM2K2`: explicit 3-element quadratic polynomial basis
  $P_2(h_1, h_2) = (h_1^2/2, h_1 h_2, h_2^2/2)$ for $m = 2, k = 2$.
* `Papers.arxiv_2011_11096.homogPolyDictDim`, `Papers.arxiv_2011_11096.polyDictDim`,
  `Papers.arxiv_2011_11096.sum_homogPolyDictDim`: homogeneous degree-$k$ count
  $\binom{k+m-1}{m-1}$ and cumulative degree-$\le k$ count $\binom{k+m}{m}$.
* `Papers.arxiv_2011_11096.quadraticBlowupSol`,
  `Papers.arxiv_2011_11096.hasDerivAt_quadraticBlowupSol`,
  `Papers.arxiv_2011_11096.tendsto_quadraticBlowupSol_one_left`,
  `Papers.arxiv_2011_11096.no_global_quadraticBlowupSol`: finite-time blowup witness
  $h(t) = (1 - t)^{-1}$ for the quadratic dictionary element $\xi(h) = h^2 / 2$.
* `Papers.arxiv_2011_11096.univariateFourier`, `Papers.arxiv_2011_11096.fourierDictElem`:
  univariate harmonic modes and $m$-dimensional outer-product Fourier dictionary elements.
* `Papers.arxiv_2011_11096.lipschitzWith_univariateFourier`,
  `Papers.arxiv_2011_11096.lipschitzWith_fourierDictElem`: global Lipschitz bounds with
  univariate constant $2\pi K / L$.
* `Papers.arxiv_2011_11096.separable_fourier_prod_expansion`: separable product expansion of
  $m$ univariate degree-$K$ Fourier series into the $(2K+1)^m$ outer-product dictionary elements.
* `Papers.arxiv_2011_11096.fourierDictM2K1`: explicit 9-element Fourier dictionary for
  $m = 2, K = 1$ and its Pythagorean identity.
* `Papers.arxiv_2011_11096.hardThresholdScalar`,
  `Papers.arxiv_2011_11096.hardThresholdMatrix`,
  `Papers.arxiv_2011_11096.sparseNAEDStep`: hard-thresholding operator $\mathcal{T}_\lambda$
  and one iteration of the Sparse NAED method.
* `Papers.arxiv_2011_11096.linearInterp`: piecewise linear time-signal interpolation and its
  endpoint, norm, and derivative properties.
* `Papers.arxiv_2011_11096.naedParamCount`, `Papers.arxiv_2011_11096.naed_tables_param_counts`:
  exact parameter count formula $d m + n m + m |\mathcal{Y}| + |\mathcal{Y}|$ and verification of
  all reported counts across the paper's benchmark tables.
* `Papers.arxiv_2011_11096.forcedHarmonicOscRHS`,
  `Papers.arxiv_2011_11096.forcedVanDerPolRHS`,
  `Papers.arxiv_2011_11096.forcedLorenzRHS`,
  `Papers.arxiv_2011_11096.lotkaVolterra_state_augmentation`,
  `Papers.arxiv_2011_11096.survivalProbability_rate_eq_boundary_flux`,
  `Papers.arxiv_2011_11096.gatedDiffusion_cfl_ratio`: benchmark dynamical systems, state
  augmentation for multiplicatively forced Lotka-Volterra equations, survival probability flux,
  and CFL stability verification.

## Source correspondence

* Section 2.3 (, lines 292–366): `taylorMonomial`, `polyBasisM2K2`,
  `homogPolyDictDim`, `polyDictDim`, `quadraticBlowupSol`, `univariateFourier`,
  `fourierDictElem`, `separable_fourier_prod_expansion`, `fourierDictM2K1`.
* Section 2.5 (, Algorithm 1 , lines 395–421):
  `hardThresholdScalar`, `hardThresholdMatrix`, `nnzMatrix`, `NAEDTheta`, `sparseNAEDStep`.
* Section 3.1 (, lines 434–438): `linearInterp`.
* Section 3.2–3.4 (, , ,
  , , ,
  , Tables 1–7, lines 455–918): `naedParamCount`,
  `naed_tables_param_counts`, `forcedHarmonicOscRHS`, `harmonicOscCharPoly_roots_paper_params`,
  `forcedVanDerPolRHS`, `forcedLorenzRHS`, `lotkaVolterra_state_augmentation`,
  `survivalProbability`, `survivalProbability_rate_eq_boundary_flux`, `gatedDiffusion_cfl_ratio`.
-/

public section

namespace Papers.arxiv_2011_11096

open scoped BigOperators NNReal Topology
open Set Filter MeasureTheory

/-! ### Section 2.3: Polynomial Dictionary -/

/-- Multivariate Taylor monomial dictionary element
$\xi_\alpha(h) = \prod_{i=1}^m \frac{h_i^{\alpha_i}}{\alpha_i!}$ on $\mathbb{R}^m$. -/
noncomputable def taylorMonomial {m : ℕ} (α : Fin m → ℕ)
    (h : EuclideanSpace ℝ (Fin m)) : ℝ :=
  MultiIndex.taylorMonomial (0 : Fin m → ℝ) (1 : ℝ) h.ofLp α

theorem taylorMonomial_def {m : ℕ} (α : Fin m → ℕ)
    (h : EuclideanSpace ℝ (Fin m)) :
    taylorMonomial α h = ∏ i : Fin m, (h.ofLp i) ^ (α i) / ((α i).factorial : ℝ) := by
  change MultiIndex.taylorMonomial (0 : Fin m → ℝ) (1 : ℝ) h.ofLp α = _
  rw [MultiIndex.taylorMonomial_def, MultiIndex.scaledMonomial_def, MultiIndex.factorial_def,
    Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- The degree-zero Taylor monomial $\xi_0(h)$ is identically $1$. -/
@[simp, grind =]
theorem taylorMonomial_zero {m : ℕ} (h : EuclideanSpace ℝ (Fin m)) :
    taylorMonomial (0 : Fin m → ℕ) h = 1 :=
  MultiIndex.taylorMonomial_zero_right (0 : Fin m → ℝ) (1 : ℝ) h.ofLp

/-- The degree-one Taylor monomial for the $i$-th standard basis multi-index evaluates to the
coordinate $h_i$. -/
@[simp, grind =]
theorem taylorMonomial_single {m : ℕ} (i : Fin m) (h : EuclideanSpace ℝ (Fin m)) :
    taylorMonomial (Pi.single i 1) h = h.ofLp i := by
  classical
  rw [taylorMonomial_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Every Taylor monomial dictionary element is smooth ($C^\infty$) on $\mathbb{R}^m$. -/
theorem contDiff_taylorMonomial {m : ℕ} (α : Fin m → ℕ) :
    ContDiff ℝ ⊤ (taylorMonomial α) := by
  have hfun : taylorMonomial α =
      fun h : EuclideanSpace ℝ (Fin m) ↦
        MultiIndex.monomial h.ofLp α / (MultiIndex.factorial α : ℝ) := by
    ext h
    rw [taylorMonomial_def, MultiIndex.monomial_def, MultiIndex.factorial_def, Nat.cast_prod,
      Finset.prod_div_distrib]
  rw [hfun]
  exact (MultiIndex.contDiff_monomial_euclideanSpace (𝕜 := ℝ) (n := ⊤) α).div_const
    (MultiIndex.factorial α : ℝ)

/-- Every Taylor monomial dictionary element is locally Lipschitz on any compact subset of
$\mathbb{R}^m$. -/
theorem exists_lipschitzOnWith_taylorMonomial_of_isCompact {m : ℕ} (α : Fin m → ℕ)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (taylorMonomial α) K :=
  (((contDiff_taylorMonomial α).of_le le_top).locallyLipschitz.locallyLipschitzOn
    (s := K)).exists_lipschitzOnWith_of_compact hK

/-- Any Taylor monomial of total degree $\sum_{i=1}^m \alpha_i \le 1$ is globally $1$-Lipschitz
on $\mathbb{R}^m$. -/
theorem lipschitzWith_taylorMonomial_of_sum_le_one {m : ℕ} (α : Fin m → ℕ)
    (hα : ∑ i : Fin m, α i ≤ 1) :
    LipschitzWith 1 (taylorMonomial α) := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hα with h0 | h1
  · have hα0 : α = 0 := by
      ext i
      exact Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
    rw [hα0]
    have hfun : taylorMonomial (0 : Fin m → ℕ) = fun _ ↦ (1 : ℝ) := by
      ext h
      exact taylorMonomial_zero h
    rw [hfun]
    exact (LipschitzWith.const (1 : ℝ)).weaken zero_le_one
  · obtain ⟨i₀, _, hi₀pos⟩ : ∃ i₀ ∈ (Finset.univ : Finset (Fin m)), 0 < α i₀ :=
      Finset.sum_pos_iff.mp (by omega)
    have hi₀le : α i₀ ≤ 1 := by
      calc α i₀ ≤ ∑ i : Fin m, α i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i₀)
        _ = 1 := h1
    have hi₀ : α i₀ = 1 := by omega
    have hother : ∀ j : Fin m, j ≠ i₀ → α j = 0 := by
      intro j hji
      have hsum : α i₀ + ∑ k ∈ Finset.univ.erase i₀, α k = 1 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ i₀), h1]
      have herase : ∑ k ∈ Finset.univ.erase i₀, α k = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp herase j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have hα_single : α = Pi.single i₀ 1 := by
      ext j
      by_cases hj : j = i₀
      · subst hj
        simp [hi₀]
      · simp [Pi.single_eq_of_ne hj, hother j hj]
    rw [hα_single]
    have hfun : taylorMonomial (Pi.single i₀ 1) = fun h : EuclideanSpace ℝ (Fin m) ↦ h.ofLp i₀ := by
      ext h
      exact taylorMonomial_single i₀ h
    rw [hfun]
    exact LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) i₀

/-- Explicit 3-element quadratic polynomial basis $P_2(h_1, h_2) = (h_1^2/2, h_1 h_2, h_2^2/2)$
for $m = 2, k = 2$. -/
noncomputable def polyBasisM2K2 (h : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![(h.ofLp 0) ^ 2 / 2, h.ofLp 0 * h.ofLp 1, (h.ofLp 1) ^ 2 / 2]

theorem polyBasisM2K2_def (h : EuclideanSpace ℝ (Fin 2)) :
    polyBasisM2K2 h = ![(h.ofLp 0) ^ 2 / 2, h.ofLp 0 * h.ofLp 1, (h.ofLp 1) ^ 2 / 2] := by
  rfl

/-- The first element of $P_2(h_1, h_2)$ equals the Taylor monomial $\xi_{(2,0)}(h) = h_1^2/2$. -/
@[simp, grind =]
theorem polyBasisM2K2_zero (h : EuclideanSpace ℝ (Fin 2)) :
    polyBasisM2K2 h 0 = taylorMonomial ![2, 0] h := by
  simp [polyBasisM2K2, taylorMonomial_def, Fin.prod_univ_two]

/-- The second element of $P_2(h_1, h_2)$ equals the Taylor monomial $\xi_{(1,1)}(h) = h_1 h_2$. -/
@[simp, grind =]
theorem polyBasisM2K2_one (h : EuclideanSpace ℝ (Fin 2)) :
    polyBasisM2K2 h 1 = taylorMonomial ![1, 1] h := by
  simp [polyBasisM2K2, taylorMonomial_def, Fin.prod_univ_two]

/-- The third element of $P_2(h_1, h_2)$ equals the Taylor monomial $\xi_{(0,2)}(h) = h_2^2/2$. -/
@[simp, grind =]
theorem polyBasisM2K2_two (h : EuclideanSpace ℝ (Fin 2)) :
    polyBasisM2K2 h 2 = taylorMonomial ![0, 2] h := by
  simp [polyBasisM2K2, taylorMonomial_def, Fin.prod_univ_two]

/-- The sum of the three elements of $P_2(h_1, h_2)$ equals $(h_1 + h_2)^2 / 2$. -/
theorem polyBasisM2K2_binomial_sum (h : EuclideanSpace ℝ (Fin 2)) :
    (h.ofLp 0 + h.ofLp 1) ^ 2 / 2 =
      polyBasisM2K2 h 0 + polyBasisM2K2 h 1 + polyBasisM2K2 h 2 := by
  simp only [polyBasisM2K2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- Dimension $\binom{k+m-1}{m-1}$ of the homogeneous degree-$k$ polynomial basis $P_k(h)$ in $m$
variables. -/
def homogPolyDictDim (m k : ℕ) : ℕ :=
  Nat.choose (k + m - 1) (m - 1)

theorem homogPolyDictDim_def (m k : ℕ) :
    homogPolyDictDim m k = Nat.choose (k + m - 1) (m - 1) := by
  rfl

/-- Dimension $\binom{k+m}{m}$ of the cumulative polynomial dictionary
$\Xi(h) = [1, P_1(h), \dots, P_k(h)]$ up to degree $k$ in $m$ variables. -/
def polyDictDim (m k : ℕ) : ℕ :=
  Nat.choose (k + m) m

theorem polyDictDim_def (m k : ℕ) :
    polyDictDim m k = Nat.choose (k + m) m := by
  rfl

/-- The sum of the homogeneous polynomial basis dimensions $\binom{j+m-1}{m-1}$ for
$0 \le j \le k$ equals the cumulative polynomial dictionary dimension $\binom{k+m}{m}$ for
$m \ge 1$. -/
theorem sum_homogPolyDictDim (m k : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (k + 1), homogPolyDictDim m j = polyDictDim m k := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨m', rfl⟩
  induction k with
  | zero =>
    simp [homogPolyDictDim, polyDictDim]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [homogPolyDictDim, polyDictDim]
    have h1 : k + (m' + 1) = k + m' + 1 := by omega
    have h2 : k + 1 + (m' + 1) - 1 = k + m' + 1 := by omega
    have h3 : k + 1 + (m' + 1) = (k + m' + 1) + 1 := by omega
    have h4 : m' + 1 - 1 = m' := by omega
    rw [h1, h2, h3, h4, add_comm (Nat.choose (k + m' + 1) (m' + 1)),
      ← Nat.choose_succ_succ (k + m' + 1) m']

/-! ### Finite-Time Blowup Witness for Higher-Order Polynomial Dictionary -/

/-- Explicit solution $h(t) = (1 - t)^{-1}$ witnessing finite-time blowup at $t = 1$ for the
quadratic polynomial dictionary ODE $\dot{h} = 2 \cdot (h^2 / 2) = h^2$ with $h(0) = 1$. -/
noncomputable def quadraticBlowupSol (t : ℝ) : ℝ :=
  (1 - t)⁻¹

theorem quadraticBlowupSol_def (t : ℝ) :
    quadraticBlowupSol t = (1 - t)⁻¹ := by
  rfl

@[simp, grind =]
theorem quadraticBlowupSol_zero : quadraticBlowupSol 0 = 1 := by
  simp [quadraticBlowupSol]

/-- For every $t < 1$, $h(t) = (1 - t)^{-1}$ solves $\dot{h}(t) = 2 \cdot (h(t)^2 / 2) = h(t)^2$. -/
theorem hasDerivAt_quadraticBlowupSol {t : ℝ} (ht : t < 1) :
    HasDerivAt quadraticBlowupSol (2 * (quadraticBlowupSol t ^ 2 / 2)) t := by
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    (hasDerivAt_id t).const_sub (1 : ℝ)
  have hinv : HasDerivAt quadraticBlowupSol (-(-1) / (1 - t) ^ 2) t := hsub.inv hne
  have hval : 2 * (quadraticBlowupSol t ^ 2 / 2) = -(-1) / (1 - t) ^ 2 := by
    unfold quadraticBlowupSol
    rw [inv_pow]
    ring
  rwa [hval]

/-- The quadratic polynomial dictionary trajectory $h(t) = (1 - t)^{-1}$ blows up to $+\infty$ as
$t \to 1^-$. -/
theorem tendsto_quadraticBlowupSol_one_left :
    Tendsto quadraticBlowupSol (𝓝[<] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun t : ℝ ↦ 1 - t) := by fun_prop
      simpa using hcont.tendsto (1 : ℝ) |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      exact sub_pos.mpr ht
  exact tendsto_inv_nhdsGT_zero.comp hsub

/-- No positive differentiable solution $u : \mathbb{R} \to \mathbb{R}$ to the quadratic polynomial
dictionary IVP $\dot{u}(t) = u(t)^2$ with $u(0) = 1$ exists on the closed interval $[0, 1]$. -/
theorem no_global_quadraticBlowupSol :
    ¬ ∃ u : ℝ → ℝ, u 0 = 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < u t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u t ^ 2) (Icc (0 : ℝ) 1) t) := by
  rintro ⟨u, hu0, hupos, huderiv⟩
  let g : ℝ → ℝ := fun t ↦ (u t)⁻¹ + t
  have hgderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hune : u t ≠ 0 := ne_of_gt (hupos t ht)
    have hinv : HasDerivWithinAt (fun s ↦ (u s)⁻¹) (-(u t ^ 2) / (u t) ^ 2) (Icc (0 : ℝ) 1) t :=
      (huderiv t ht).inv hune
    have hadd : HasDerivWithinAt g (-(u t ^ 2) / (u t) ^ 2 + 1) (Icc (0 : ℝ) 1) t :=
      hinv.add (hasDerivWithinAt_id t (Icc (0 : ℝ) 1))
    have hzero : -(u t ^ 2) / (u t) ^ 2 + 1 = 0 := by
      have hsq : u t ^ 2 ≠ 0 := pow_ne_zero 2 hune
      rw [neg_div, div_self hsq, neg_add_cancel]
    rwa [hzero] at hadd
  have hgconst : ∀ t ∈ Icc (0 : ℝ) 1, g t = g 0 := by
    intro t ht
    exact convex_Icc (0 : ℝ) 1 |>.is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hgderiv s hs).differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hgderiv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext
        simp)
      ht (left_mem_Icc.mpr zero_le_one)
  have hg1 := hgconst 1 (right_mem_Icc.mpr zero_le_one)
  dsimp [g] at hg1
  rw [hu0, inv_one, add_zero] at hg1
  have hu1 : (u 1)⁻¹ = 0 := by linarith
  have hu1pos : 0 < (u 1)⁻¹ := inv_pos.mpr (hupos 1 (right_mem_Icc.mpr zero_le_one))
  linarith

/-! ### Section 2.3: Fourier Dictionary -/

/-- Univariate Fourier basis function on period $L$: mode $0$ is $1$, odd mode $2k - 1$ ($k \ge 1$)
is $\cos(2\pi k u / L)$, and even mode $2k$ ($k \ge 1$) is $\sin(2\pi k u / L)$. -/
noncomputable def univariateFourier (L : ℝ) (mode : ℕ) (u : ℝ) : ℝ :=
  if mode = 0 then 1
  else if mode % 2 = 1 then
    Real.cos (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * u / L)
  else
    Real.sin (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * u / L)

theorem univariateFourier_def (L : ℝ) (mode : ℕ) (u : ℝ) :
    univariateFourier L mode u =
      if mode = 0 then 1
      else if mode % 2 = 1 then
        Real.cos (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * u / L)
      else
        Real.sin (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * u / L) := by
  rfl

@[simp, grind =]
theorem univariateFourier_zero (L u : ℝ) :
    univariateFourier L 0 u = 1 := by
  simp [univariateFourier]

theorem univariateFourier_two_mul_sub_one (L : ℝ) {k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    univariateFourier L (2 * k - 1) u = Real.cos (2 * Real.pi * (k : ℝ) * u / L) := by
  have hne : 2 * k - 1 ≠ 0 := by omega
  have hmod : (2 * k - 1) % 2 = 1 := by omega
  have hdiv : (2 * k - 1 + 1) / 2 = k := by omega
  simp [univariateFourier, hne, hmod, hdiv]

theorem univariateFourier_two_mul (L : ℝ) {k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    univariateFourier L (2 * k) u = Real.sin (2 * Real.pi * (k : ℝ) * u / L) := by
  have hne : 2 * k ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [univariateFourier, hne, hdiv]

@[simp, grind =]
theorem univariateFourier_one (L u : ℝ) :
    univariateFourier L 1 u = Real.cos (2 * Real.pi * u / L) := by
  simpa using univariateFourier_two_mul_sub_one L le_rfl u

@[simp, grind =]
theorem univariateFourier_two (L u : ℝ) :
    univariateFourier L 2 u = Real.sin (2 * Real.pi * u / L) := by
  simpa using univariateFourier_two_mul L le_rfl u

/-- Every univariate Fourier basis function is bounded in absolute value by $1$. -/
theorem abs_univariateFourier_le_one (L : ℝ) (mode : ℕ) (u : ℝ) :
    |univariateFourier L mode u| ≤ 1 := by
  unfold univariateFourier
  split_ifs
  · simp
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

/-- Multivariate outer-product Fourier dictionary element
$\xi_{\mathrm{modes}}(h) = \prod_{i=1}^m \phi_{\mathrm{modes}_i}(h_i)$ on $\mathbb{R}^m$. -/
noncomputable def fourierDictElem {m : ℕ} (L : ℝ) (modes : Fin m → ℕ)
    (h : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∏ i : Fin m, univariateFourier L (modes i) (h.ofLp i)

theorem fourierDictElem_def {m : ℕ} (L : ℝ) (modes : Fin m → ℕ)
    (h : EuclideanSpace ℝ (Fin m)) :
    fourierDictElem L modes h = ∏ i : Fin m, univariateFourier L (modes i) (h.ofLp i) := by
  rfl

/-- Every multivariate outer-product Fourier dictionary element is uniformly bounded by $1$ on
$\mathbb{R}^m$. -/
theorem abs_fourierDictElem_le_one {m : ℕ} (L : ℝ) (modes : Fin m → ℕ)
    (h : EuclideanSpace ℝ (Fin m)) :
    |fourierDictElem L modes h| ≤ 1 := by
  rw [fourierDictElem, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _)
    (fun i _ ↦ abs_univariateFourier_le_one L (modes i) (h.ofLp i))

/-- Every univariate Fourier mode with index $\le 2K$ ($K$ maximum frequency multiplier, period
$L > 0$) is globally Lipschitz with constant $2\pi K / L$. -/
theorem lipschitzWith_univariateFourier {L : ℝ} (hL : 0 < L) (K mode : ℕ)
    (hmode : mode ≤ 2 * K) :
    LipschitzWith (Real.toNNReal (2 * Real.pi * (K : ℝ) / L)) (univariateFourier L mode) := by
  have hCnonneg : 0 ≤ 2 * Real.pi * (K : ℝ) / L := by positivity
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal _ hCnonneg, Real.dist_eq, Real.dist_eq]
  unfold univariateFourier
  have hk_le : ((mode + 1) / 2 : ℕ) ≤ K := by omega
  have hfreq_nonneg : 0 ≤ 2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) / L := by positivity
  have hfreq_le : 2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) / L ≤ 2 * Real.pi * (K : ℝ) / L := by
    gcongr
  split_ifs
  · simp only [sub_self, abs_zero]
    positivity
  · calc |Real.cos (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * u / L) -
            Real.cos (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * v / L)|
        ≤ |2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * u / L -
            2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * v / L| :=
          Real.abs_cos_sub_cos_le _ _
      _ = (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) / L) * |u - v| := by
          have : 2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * u / L -
              2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * v / L =
              (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) / L) * (u - v) := by ring
          rw [this, abs_mul, abs_of_nonneg hfreq_nonneg]
      _ ≤ (2 * Real.pi * (K : ℝ) / L) * |u - v| :=
          mul_le_mul_of_nonneg_right hfreq_le (abs_nonneg _)
  · calc |Real.sin (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * u / L) -
            Real.sin (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * v / L)|
        ≤ |2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * u / L -
            2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * v / L| :=
          Real.abs_sin_sub_sin_le _ _
      _ = (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) / L) * |u - v| := by
          have : 2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * u / L -
              2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) * v / L =
              (2 * Real.pi * (((mode + 1) / 2 : ℕ) : ℝ) / L) * (u - v) := by ring
          rw [this, abs_mul, abs_of_nonneg hfreq_nonneg]
      _ ≤ (2 * Real.pi * (K : ℝ) / L) * |u - v| :=
          mul_le_mul_of_nonneg_right hfreq_le (abs_nonneg _)

/-- Helper bound for the difference of products of factors bounded by $1$. -/
private theorem abs_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hsplit : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hprod_a : |∏ i ∈ s, a i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _)
        (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
    have hbj : |b j| ≤ 1 := hb j (Finset.mem_insert_self j s)
    have hih : |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| :=
      ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
    calc |(a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a j - b j) * ∏ i ∈ s, a i| + |b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| :=
          abs_add_le _ _
      _ = |a j - b j| * |∏ i ∈ s, a i| + |b j| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a j - b j| * 1 + 1 * ∑ i ∈ s, |a i - b i| := by
          gcongr
      _ = |a j - b j| + ∑ i ∈ s, |a i - b i| := by ring

/-- Every $m$-dimensional outer-product Fourier dictionary element with modes $\le 2K$ and period
$L > 0$ is globally Lipschitz on $\mathbb{R}^m$. -/
theorem lipschitzWith_fourierDictElem {m : ℕ} {L : ℝ} (hL : 0 < L) (K : ℕ)
    (modes : Fin m → ℕ) (hmodes : ∀ i, modes i ≤ 2 * K) :
    LipschitzWith ((m : ℝ≥0) * Real.toNNReal (2 * Real.pi * (K : ℝ) / L))
      (fourierDictElem L modes) := by
  have hCnonneg : 0 ≤ 2 * Real.pi * (K : ℝ) / L := by positivity
  refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
  rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hCnonneg, Real.dist_eq, dist_eq_norm]
  unfold fourierDictElem
  calc |∏ i : Fin m, univariateFourier L (modes i) (h₁.ofLp i) -
          ∏ i : Fin m, univariateFourier L (modes i) (h₂.ofLp i)|
      ≤ ∑ i : Fin m,
          |univariateFourier L (modes i) (h₁.ofLp i) -
            univariateFourier L (modes i) (h₂.ofLp i)| :=
        abs_prod_sub_prod_le_sum Finset.univ _ _
          (fun i _ ↦ abs_univariateFourier_le_one L (modes i) (h₁.ofLp i))
          (fun i _ ↦ abs_univariateFourier_le_one L (modes i) (h₂.ofLp i))
    _ ≤ ∑ _i : Fin m, (2 * Real.pi * (K : ℝ) / L) * ‖h₁ - h₂‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlip := (lipschitzWith_univariateFourier hL K (modes i) (hmodes i)).dist_le_mul
          (h₁.ofLp i) (h₂.ofLp i)
        rw [Real.coe_toNNReal _ hCnonneg, Real.dist_eq, Real.dist_eq] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (h₁ - h₂) i) hCnonneg)
    _ = (m : ℝ) * (2 * Real.pi * (K : ℝ) / L) * ‖h₁ - h₂‖ := by
        simp [Finset.sum_const, mul_assoc]

/-- Mode coefficient selector mapping a 1D trigonometric series
$a_0 + \sum_{k=1}^K (a_k \cos(2\pi k u / L) + b_k \sin(2\pi k u / L))$ to the indexed basis
$\{\text{univariateFourier } L\ \text{mode}\}_{0 \le \text{mode} \le 2K}$. -/
def fourierSeriesModeCoeff (a0 : ℝ) (a b : ℕ → ℝ) (mode : ℕ) : ℝ :=
  if mode = 0 then a0
  else if mode % 2 = 1 then a ((mode + 1) / 2)
  else b ((mode + 1) / 2)

theorem fourierSeriesModeCoeff_def (a0 : ℝ) (a b : ℕ → ℝ) (mode : ℕ) :
    fourierSeriesModeCoeff a0 a b mode =
      if mode = 0 then a0
      else if mode % 2 = 1 then a ((mode + 1) / 2)
      else b ((mode + 1) / 2) := by
  rfl

/-- Every 1D truncated Fourier series of order $K$ expands as a linear combination of the first
$2K + 1$ univariate Fourier basis functions. -/
theorem univariate_fourierSeries_eq_sum (L : ℝ) (K : ℕ) (a0 : ℝ) (a b : ℕ → ℝ) (u : ℝ) :
    a0 + ∑ k ∈ Finset.Icc 1 K,
        (a k * Real.cos (2 * Real.pi * (k : ℝ) * u / L) +
          b k * Real.sin (2 * Real.pi * (k : ℝ) * u / L)) =
      ∑ mode : Fin (2 * K + 1),
        fourierSeriesModeCoeff a0 a b mode.val * univariateFourier L mode.val u := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ fourierSeriesModeCoeff a0 a b j * univariateFourier L j u)]
  induction K with
  | zero =>
    simp [fourierSeriesModeCoeff]
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : K + 1 ∉ Finset.Icc 1 K := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, ← add_assoc, add_right_comm a0, ih]
    have hrange : 2 * (K + 1) + 1 = (2 * K + 1) + 1 + 1 := by omega
    have hrhs : ∑ i ∈ Finset.range (2 * (K + 1) + 1),
          fourierSeriesModeCoeff a0 a b i * univariateFourier L i u =
        (∑ i ∈ Finset.range (2 * K + 1),
          fourierSeriesModeCoeff a0 a b i * univariateFourier L i u) +
        fourierSeriesModeCoeff a0 a b (2 * K + 1) * univariateFourier L (2 * K + 1) u +
        fourierSeriesModeCoeff a0 a b ((2 * K + 1) + 1) *
          univariateFourier L ((2 * K + 1) + 1) u := by
      rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [hrhs]
    have hodd_eq : 2 * K + 1 = 2 * (K + 1) - 1 := by omega
    have heven_eq : (2 * K + 1) + 1 = 2 * (K + 1) := by omega
    have hk : 1 ≤ K + 1 := by omega
    have h1 : fourierSeriesModeCoeff a0 a b (2 * K + 1) = a (K + 1) := by
      unfold fourierSeriesModeCoeff
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
      omega
    have h2 : fourierSeriesModeCoeff a0 a b ((2 * K + 1) + 1) = b (K + 1) := by
      unfold fourierSeriesModeCoeff
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1
      omega
    have hodd : univariateFourier L (2 * K + 1) u =
        Real.cos (2 * Real.pi * ((K + 1 : ℕ) : ℝ) * u / L) := by
      rw [hodd_eq]
      exact univariateFourier_two_mul_sub_one L hk u
    have heven : univariateFourier L ((2 * K + 1) + 1) u =
        Real.sin (2 * Real.pi * ((K + 1 : ℕ) : ℝ) * u / L) := by
      rw [heven_eq]
      exact univariateFourier_two_mul L hk u
    rw [h1, h2, hodd, heven]
    ring

/-- Separable product expansion: a product $\prod_{i=1}^m f_i(h_i)$ of $m$ univariate truncated
Fourier series of order $K$ expands as a linear combination of the $(2K + 1)^m$ outer-product
Fourier dictionary elements `fourierDictElem L`. -/
theorem separable_fourier_prod_expansion {m : ℕ} (L : ℝ) (K : ℕ)
    (a0 : Fin m → ℝ) (a b : Fin m → ℕ → ℝ) (h : EuclideanSpace ℝ (Fin m)) :
    (∏ i : Fin m,
      (a0 i + ∑ k ∈ Finset.Icc 1 K,
        (a i k * Real.cos (2 * Real.pi * (k : ℝ) * h.ofLp i / L) +
          b i k * Real.sin (2 * Real.pi * (k : ℝ) * h.ofLp i / L)))) =
      ∑ modes : Fin m → Fin (2 * K + 1),
        (∏ i : Fin m, fourierSeriesModeCoeff (a0 i) (a i) (b i) (modes i).val) *
          fourierDictElem L (fun i ↦ (modes i).val) h := by
  simp_rw [univariate_fourierSeries_eq_sum L K]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun modes _ ↦ ?_
  rw [Finset.prod_mul_distrib, fourierDictElem]

/-- Explicit 9-element Fourier dictionary for $m = 2, K = 1$ with period $L$. -/
noncomputable def fourierDictM2K1 (L : ℝ) (h : EuclideanSpace ℝ (Fin 2)) : Fin 9 → ℝ :=
  ![1,
    Real.cos (2 * Real.pi * h.ofLp 0 / L),
    Real.sin (2 * Real.pi * h.ofLp 0 / L),
    Real.cos (2 * Real.pi * h.ofLp 1 / L),
    Real.sin (2 * Real.pi * h.ofLp 1 / L),
    Real.cos (2 * Real.pi * h.ofLp 0 / L) * Real.cos (2 * Real.pi * h.ofLp 1 / L),
    Real.sin (2 * Real.pi * h.ofLp 0 / L) * Real.cos (2 * Real.pi * h.ofLp 1 / L),
    Real.cos (2 * Real.pi * h.ofLp 0 / L) * Real.sin (2 * Real.pi * h.ofLp 1 / L),
    Real.sin (2 * Real.pi * h.ofLp 0 / L) * Real.sin (2 * Real.pi * h.ofLp 1 / L)]

theorem fourierDictM2K1_def (L : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    fourierDictM2K1 L h =
      ![1,
        Real.cos (2 * Real.pi * h.ofLp 0 / L),
        Real.sin (2 * Real.pi * h.ofLp 0 / L),
        Real.cos (2 * Real.pi * h.ofLp 1 / L),
        Real.sin (2 * Real.pi * h.ofLp 1 / L),
        Real.cos (2 * Real.pi * h.ofLp 0 / L) * Real.cos (2 * Real.pi * h.ofLp 1 / L),
        Real.sin (2 * Real.pi * h.ofLp 0 / L) * Real.cos (2 * Real.pi * h.ofLp 1 / L),
        Real.cos (2 * Real.pi * h.ofLp 0 / L) * Real.sin (2 * Real.pi * h.ofLp 1 / L),
        Real.sin (2 * Real.pi * h.ofLp 0 / L) * Real.sin (2 * Real.pi * h.ofLp 1 / L)] := by
  rfl

/-- Mode-pair indexing table in $\{0, 1, 2\}^2$ for the 9-element Fourier dictionary with
$m = 2, K = 1$. -/
def fourierModesM2K1 : Fin 9 → (Fin 2 → ℕ) :=
  ![![0, 0], ![1, 0], ![2, 0], ![0, 1], ![0, 2], ![1, 1], ![2, 1], ![1, 2], ![2, 2]]

/-- Each of the 9 elements of `fourierDictM2K1 L h` coincides with the outer-product dictionary
element `fourierDictElem L (fourierModesM2K1 j) h`. -/
theorem fourierDictM2K1_eq_fourierDictElem (L : ℝ) (h : EuclideanSpace ℝ (Fin 2)) (j : Fin 9) :
    fourierDictM2K1 L h j = fourierDictElem L (fourierModesM2K1 j) h := by
  fin_cases j <;>
    simp [fourierDictM2K1, fourierModesM2K1, fourierDictElem, Fin.prod_univ_two]

/-- The sum of squares of the four pure-product harmonic terms in the $m = 2, K = 1$ Fourier
dictionary equals $1$. -/
theorem pythagorean_fourierDictM2K1 (L : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    (fourierDictM2K1 L h 5) ^ 2 + (fourierDictM2K1 L h 6) ^ 2 +
      (fourierDictM2K1 L h 7) ^ 2 + (fourierDictM2K1 L h 8) ^ 2 = 1 := by
  have h0 := Real.cos_sq_add_sin_sq (2 * Real.pi * h.ofLp 0 / L)
  have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * h.ofLp 1 / L)
  change (Real.cos (2 * Real.pi * h.ofLp 0 / L) * Real.cos (2 * Real.pi * h.ofLp 1 / L)) ^ 2 +
      (Real.sin (2 * Real.pi * h.ofLp 0 / L) * Real.cos (2 * Real.pi * h.ofLp 1 / L)) ^ 2 +
      (Real.cos (2 * Real.pi * h.ofLp 0 / L) * Real.sin (2 * Real.pi * h.ofLp 1 / L)) ^ 2 +
      (Real.sin (2 * Real.pi * h.ofLp 0 / L) * Real.sin (2 * Real.pi * h.ofLp 1 / L)) ^ 2 = 1
  calc (Real.cos (2 * Real.pi * h.ofLp 0 / L) * Real.cos (2 * Real.pi * h.ofLp 1 / L)) ^ 2 +
          (Real.sin (2 * Real.pi * h.ofLp 0 / L) * Real.cos (2 * Real.pi * h.ofLp 1 / L)) ^ 2 +
          (Real.cos (2 * Real.pi * h.ofLp 0 / L) * Real.sin (2 * Real.pi * h.ofLp 1 / L)) ^ 2 +
          (Real.sin (2 * Real.pi * h.ofLp 0 / L) * Real.sin (2 * Real.pi * h.ofLp 1 / L)) ^ 2
      = (Real.cos (2 * Real.pi * h.ofLp 0 / L) ^ 2 +
          Real.sin (2 * Real.pi * h.ofLp 0 / L) ^ 2) *
        (Real.cos (2 * Real.pi * h.ofLp 1 / L) ^ 2 +
          Real.sin (2 * Real.pi * h.ofLp 1 / L) ^ 2) := by ring
    _ = 1 * 1 := by rw [h0, h1]
    _ = 1 := mul_one 1

/-! ### Section 2.5: Hard Thresholding and Sparse NAED Method -/

/-- Scalar hard-thresholding operator $\mathcal{T}_\lambda(x)$ setting entries with magnitude
strictly below $\lambda$ to $0$. -/
noncomputable def hardThresholdScalar (lam x : ℝ) : ℝ :=
  if |x| ≥ lam then x else 0

theorem hardThresholdScalar_def (lam x : ℝ) :
    hardThresholdScalar lam x = if |x| ≥ lam then x else 0 := by
  rfl

/-- Entrywise matrix hard-thresholding operator $\mathcal{T}_\lambda(\beta)$ on dictionary
coefficient matrices $\beta \in \mathbb{R}^{m \times d}$. -/
noncomputable def hardThresholdMatrix {m d : ℕ} (lam : ℝ)
    (β : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  fun i j ↦ hardThresholdScalar lam (β i j)

theorem hardThresholdMatrix_def {m d : ℕ} (lam : ℝ)
    (β : Matrix (Fin m) (Fin d) ℝ) :
    hardThresholdMatrix lam β = fun i j ↦ hardThresholdScalar lam (β i j) := by
  rfl

@[simp, grind =]
theorem hardThresholdMatrix_apply {m d : ℕ} (lam : ℝ)
    (β : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) (j : Fin d) :
    hardThresholdMatrix lam β i j = hardThresholdScalar lam (β i j) := by
  rfl

/-- Scalar hard thresholding is idempotent:
$\mathcal{T}_\lambda(\mathcal{T}_\lambda(x)) = \mathcal{T}_\lambda(x)$. -/
@[simp, grind =]
theorem hardThresholdScalar_idem (lam x : ℝ) :
    hardThresholdScalar lam (hardThresholdScalar lam x) = hardThresholdScalar lam x := by
  unfold hardThresholdScalar
  split_ifs <;> rfl

/-- Matrix hard thresholding is idempotent:
$\mathcal{T}_\lambda(\mathcal{T}_\lambda(\beta)) = \mathcal{T}_\lambda(\beta)$. -/
@[simp, grind =]
theorem hardThresholdMatrix_idem {m d : ℕ} (lam : ℝ) (β : Matrix (Fin m) (Fin d) ℝ) :
    hardThresholdMatrix lam (hardThresholdMatrix lam β) = hardThresholdMatrix lam β := by
  ext i j
  exact hardThresholdScalar_idem lam (β i j)

/-- For $\lambda > 0$, scalar hard thresholding changes each entry by strictly less than
$\lambda$. -/
theorem abs_hardThresholdScalar_sub_lt {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    |hardThresholdScalar lam x - x| < lam := by
  unfold hardThresholdScalar
  split_ifs with h
  · simpa using hlam
  · simpa using not_le.mp h

/-- For $\lambda > 0$, $\mathcal{T}_\lambda(x) = 0$ if and only if $|x| < \lambda$. -/
theorem hardThresholdScalar_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    hardThresholdScalar lam x = 0 ↔ |x| < lam := by
  unfold hardThresholdScalar
  split_ifs with h
  · constructor
    · intro hx0
      subst hx0
      rw [ge_iff_le, abs_zero] at h
      linarith
    · intro hlt
      linarith
  · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ rfl⟩

/-- Number of nonzero entries (`nnz`) of a matrix $\beta \in \mathbb{R}^{m \times d}$. -/
noncomputable def nnzMatrix {m d : ℕ} (β : Matrix (Fin m) (Fin d) ℝ) : ℕ :=
  Matrix.nnz β

theorem nnzMatrix_def {m d : ℕ} (β : Matrix (Fin m) (Fin d) ℝ) :
    nnzMatrix β =
      by classical exact
        ((Finset.univ : Finset (Fin m × Fin d)).filter (fun p ↦ β p.1 p.2 ≠ 0)).card := by
  classical
  change Matrix.nnz β = _
  rw [Matrix.nnz_def, Matrix.supportPattern_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

/-- Increasing the hard-thresholding cutoff $\lambda_1 \le \lambda_2$ monotonically reduces (or
preserves) the number of nonzero entries in $\mathcal{T}_\lambda(\beta)$. -/
theorem nnz_hardThresholdMatrix_antitone {m d : ℕ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (β : Matrix (Fin m) (Fin d) ℝ) :
    nnzMatrix (hardThresholdMatrix lam₂ β) ≤ nnzMatrix (hardThresholdMatrix lam₁ β) := by
  classical
  rw [nnzMatrix_def, nnzMatrix_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  intro h1
  apply hp
  unfold hardThresholdMatrix hardThresholdScalar at h1 ⊢
  split_ifs at h1 with hle1
  · split_ifs with hle2
    · exact h1
    · rfl
  · split_ifs with hle2
    · linarith
    · rfl

/-- Trainable parameter bundle $\Theta = (\beta, B, A, b)$ of the NAED model with hidden dimension
$m$, signal dimension $n$, dictionary dimension $d$, and class count $c$. -/
structure NAEDTheta (m n d c : ℕ) where
  /-- Dictionary coefficient matrix $\beta \in \mathbb{R}^{m \times d}$. -/
  β : Matrix (Fin m) (Fin d) ℝ
  /-- Input forcing matrix $B \in \mathbb{R}^{m \times n}$. -/
  B : Matrix (Fin m) (Fin n) ℝ
  /-- Linear classification readout matrix $A \in \mathbb{R}^{c \times m}$. -/
  A : Matrix (Fin c) (Fin m) ℝ
  /-- Classification readout bias vector $b \in \mathbb{R}^c$. -/
  b : Fin c → ℝ

/-- One iteration of the Sparse NAED algorithm: a gradient descent update
$\Theta \leftarrow \Theta - t \nabla_\Theta J$ with step size $t$, followed by entrywise hard
thresholding $\beta \leftarrow \mathcal{T}_\lambda(\beta)$ with cutoff $\lambda$. -/
noncomputable def sparseNAEDStep {m n d c : ℕ} (lam stepSize : ℝ)
    (Θ gradJ : NAEDTheta m n d c) : NAEDTheta m n d c where
  β := hardThresholdMatrix lam (Θ.β - stepSize • gradJ.β)
  B := Θ.B - stepSize • gradJ.B
  A := Θ.A - stepSize • gradJ.A
  b := Θ.b - stepSize • gradJ.b

theorem sparseNAEDStep_def {m n d c : ℕ} (lam stepSize : ℝ)
    (Θ gradJ : NAEDTheta m n d c) :
    sparseNAEDStep lam stepSize Θ gradJ =
      ⟨hardThresholdMatrix lam (Θ.β - stepSize • gradJ.β),
       Θ.B - stepSize • gradJ.B,
       Θ.A - stepSize • gradJ.A,
       Θ.b - stepSize • gradJ.b⟩ := by
  rfl

@[simp, grind =]
theorem sparseNAEDStep_β {m n d c : ℕ} (lam stepSize : ℝ)
    (Θ gradJ : NAEDTheta m n d c) :
    (sparseNAEDStep lam stepSize Θ gradJ).β =
      hardThresholdMatrix lam (Θ.β - stepSize • gradJ.β) := by
  rfl

/-- Increasing the threshold $\lambda$ after a gradient descent step never increases the number of
nonzero dictionary coefficients in `(sparseNAEDStep lam stepSize Θ gradJ).β`. -/
theorem nnz_sparseNAEDStep_β_antitone {m n d c : ℕ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (stepSize : ℝ) (Θ gradJ : NAEDTheta m n d c) :
    nnzMatrix (sparseNAEDStep lam₂ stepSize Θ gradJ).β ≤
      nnzMatrix (sparseNAEDStep lam₁ stepSize Θ gradJ).β :=
  nnz_hardThresholdMatrix_antitone hlam (Θ.β - stepSize • gradJ.β)

/-! ### Section 3.1: Piecewise Linear Interpolation of Sampled Time Signals -/

/-- Linear interpolation $x(t) = \frac{t_1 - t}{t_1 - t_0} x_0 + \frac{t - t_0}{t_1 - t_0} x_1$
between sampled values $x_0, x_1$ on $[t_0, t_1]$. -/
noncomputable def linearInterp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t₀ t₁ : ℝ) (x₀ x₁ : E) (t : ℝ) : E :=
  ((t₁ - t) / (t₁ - t₀)) • x₀ + ((t - t₀) / (t₁ - t₀)) • x₁

theorem linearInterp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t₀ t₁ : ℝ) (x₀ x₁ : E) (t : ℝ) :
    linearInterp t₀ t₁ x₀ x₁ t =
      ((t₁ - t) / (t₁ - t₀)) • x₀ + ((t - t₀) / (t₁ - t₀)) • x₁ := by
  rfl

/-- At the left sample time $t = t_0$ (with $t_0 \ne t_1$), linear interpolation recovers $x_0$. -/
@[simp, grind =]
theorem linearInterp_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁) (x₀ x₁ : E) :
    linearInterp t₀ t₁ x₀ x₁ t₀ = x₀ := by
  have hsub : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  simp [linearInterp, div_self hsub]

/-- At the right sample time $t = t_1$ (with $t_0 \ne t_1$), linear interpolation recovers $x_1$. -/
@[simp, grind =]
theorem linearInterp_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁) (x₀ x₁ : E) :
    linearInterp t₀ t₁ x₀ x₁ t₁ = x₁ := by
  have hsub : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  simp [linearInterp, div_self hsub]

/-- On the interval $[t_0, t_1]$ with $t_0 < t_1$, the norm of the linearly interpolated signal is
bounded by $\max(\|x_0\|, \|x_1\|)$. -/
theorem norm_linearInterp_le_max {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ t₁ : ℝ} (t : ℝ) (ht₀ : t₀ ≤ t) (ht₁ : t ≤ t₁) (hlt : t₀ < t₁) (x₀ x₁ : E) :
    ‖linearInterp t₀ t₁ x₀ x₁ t‖ ≤ max ‖x₀‖ ‖x₁‖ := by
  have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have hw0 : 0 ≤ (t₁ - t) / (t₁ - t₀) := div_nonneg (sub_nonneg.mpr ht₁) hpos.le
  have hw1 : 0 ≤ (t - t₀) / (t₁ - t₀) := div_nonneg (sub_nonneg.mpr ht₀) hpos.le
  have hsum : (t₁ - t) / (t₁ - t₀) + (t - t₀) / (t₁ - t₀) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hpos.ne']
  calc ‖linearInterp t₀ t₁ x₀ x₁ t‖
      ≤ ‖((t₁ - t) / (t₁ - t₀)) • x₀‖ + ‖((t - t₀) / (t₁ - t₀)) • x₁‖ :=
        norm_add_le _ _
    _ = ((t₁ - t) / (t₁ - t₀)) * ‖x₀‖ + ((t - t₀) / (t₁ - t₀)) * ‖x₁‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hw0, Real.norm_of_nonneg hw1]
    _ ≤ ((t₁ - t) / (t₁ - t₀)) * max ‖x₀‖ ‖x₁‖ + ((t - t₀) / (t₁ - t₀)) * max ‖x₀‖ ‖x₁‖ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = ((t₁ - t) / (t₁ - t₀) + (t - t₀) / (t₁ - t₀)) * max ‖x₀‖ ‖x₁‖ := by ring
    _ = max ‖x₀‖ ‖x₁‖ := by rw [hsum, one_mul]

/-- Linear interpolation has constant time derivative $(t_1 - t_0)^{-1} (x_1 - x_0)$. -/
theorem hasDerivAt_linearInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁) (x₀ x₁ : E) (t : ℝ) :
    HasDerivAt (linearInterp t₀ t₁ x₀ x₁) ((t₁ - t₀)⁻¹ • (x₁ - x₀)) t := by
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  have heq : linearInterp t₀ t₁ x₀ x₁ =
      fun s ↦ x₀ + ((s - t₀) / (t₁ - t₀)) • (x₁ - x₀) := by
    ext s
    have hsplit : (t₁ - s) / (t₁ - t₀) = 1 - (s - t₀) / (t₁ - t₀) := by
      field_simp [hne]
      ring
    rw [linearInterp_def, hsplit, sub_smul, one_smul, smul_sub]
    abel
  rw [heq]
  have hd1 : HasDerivAt (fun s : ℝ ↦ (s - t₀) / (t₁ - t₀)) ((t₁ - t₀)⁻¹) t := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_id t).sub (hasDerivAt_const t t₀)).div_const (t₁ - t₀)
  exact (hd1.smul_const (x₁ - x₀)).const_add x₀

/-! ### Section 3.2–3.4: NAED Parameter Count Formula and Table Verifications -/

/-- Total number of trainable parameters
$\dim(\beta) + \dim(B) + \dim(A) + \dim(b) = d m + n m + m c + c$ for the NAED model with hidden
dimension $m$, input signal dimension $n$, dictionary size $d$, and class count
$c = |\mathcal{Y}|$. -/
def naedParamCount (m n d c : ℕ) : ℕ :=
  d * m + n * m + m * c + c

theorem naedParamCount_def (m n d c : ℕ) :
    naedParamCount m n d c = d * m + n * m + m * c + c := by
  rfl

/-- Total number of trainable parameters for the NAED model with the degree-$k$ polynomial
dictionary in $m$ hidden dimensions. -/
def naedPolyParamCount (m n k c : ℕ) : ℕ :=
  naedParamCount m n (polyDictDim m k) c

theorem naedPolyParamCount_def (m n k c : ℕ) :
    naedPolyParamCount m n k c = naedParamCount m n (polyDictDim m k) c := by
  rfl

/-- Total number of trainable parameters for the NAED model with the order-$K$ outer-product
Fourier dictionary in $m$ hidden dimensions. -/
def naedFourierParamCount (m n K c : ℕ) : ℕ :=
  naedParamCount m n ((2 * K + 1) ^ m) c

theorem naedFourierParamCount_def (m n K c : ℕ) :
    naedFourierParamCount m n K c = naedParamCount m n ((2 * K + 1) ^ m) c := by
  rfl

/-- Verification of every NAED model parameter count reported across the benchmark experiments
(including both full and hard-thresholded sparse UCR dictionary configurations). -/
theorem naed_tables_param_counts :
    naedPolyParamCount 2 1 1 2 = 14 ∧
    naedPolyParamCount 3 1 1 2 = 23 ∧
    naedPolyParamCount 4 1 1 2 = 34 ∧
    naedPolyParamCount 2 1 2 2 = 20 ∧
    naedPolyParamCount 2 1 3 2 = 28 ∧
    naedPolyParamCount 3 1 2 2 = 41 ∧
    naedPolyParamCount 3 1 3 2 = 71 ∧
    naedFourierParamCount 2 1 1 2 = 26 ∧
    naedFourierParamCount 2 1 2 2 = 58 ∧
    naedFourierParamCount 3 1 1 2 = 92 ∧
    naedFourierParamCount 2 1 1 4 = 32 ∧
    naedFourierParamCount 2 1 1 7 = 41 ∧
    naedFourierParamCount 2 1 1 3 = 29 ∧
    naedFourierParamCount 2 1 1 2 - 1 = 25 := by
  decide

/-! ### Section 3.2.1: Forced Harmonic Oscillator -/

/-- First-order 2D state-space vector field
$\dot{u}_1 = u_2$, $\dot{u}_2 = -\omega^2 u_1 - \gamma u_2 + x(t)$ for the forced damped harmonic
oscillator $\ddot{u} + \gamma \dot{u} + \omega^2 u = x(t)$. -/
def forcedHarmonicOscRHS (γ ω : ℝ) (x : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 1, -ω ^ 2 * u 0 - γ * u 1 + x]

theorem forcedHarmonicOscRHS_def (γ ω : ℝ) (x : ℝ) (u : Fin 2 → ℝ) :
    forcedHarmonicOscRHS γ ω x u = ![u 1, -ω ^ 2 * u 0 - γ * u 1 + x] := by
  rfl

/-- Binary terminal-sign ground-truth label mapping $u(T) > 0 \mapsto (1, 0)$ and
$u(T) \le 0 \mapsto (0, 1)$. -/
noncomputable def signBinaryLabel (uT : ℝ) : Fin 2 → ℝ :=
  if uT > 0 then ![1, 0] else ![0, 1]

theorem signBinaryLabel_def (uT : ℝ) :
    signBinaryLabel uT = if uT > 0 then ![1, 0] else ![0, 1] := by
  rfl

/-- Equivalence between the 2D first-order forced harmonic oscillator system and the second-order
scalar equation $\ddot{u} + \gamma \dot{u} + \omega^2 u = x(t)$. -/
theorem forcedHarmonicOsc_secondOrder {γ ω : ℝ} {u₁ u₂ x : ℝ → ℝ} {t : ℝ}
    (hu₁ : HasDerivAt u₁ (u₂ t) t)
    (hu₂ : HasDerivAt u₂ (-ω ^ 2 * u₁ t - γ * u₂ t + x t) t) :
    deriv u₂ t + γ * deriv u₁ t + ω ^ 2 * u₁ t = x t := by
  rw [hu₁.deriv, hu₂.deriv]
  ring

/-- Characteristic polynomial $P(s) = s^2 + \gamma s + \omega^2$ of the unforced damped harmonic
oscillator. -/
def harmonicOscCharPoly (γ ω s : ℂ) : ℂ :=
  s ^ 2 + γ * s + ω ^ 2

theorem harmonicOscCharPoly_def (γ ω s : ℂ) :
    harmonicOscCharPoly γ ω s = s ^ 2 + γ * s + ω ^ 2 := by
  rfl

/-- For the benchmark parameters $\gamma = 0.2 = 1/5$ and $\omega = 1$, the characteristic roots of
the unforced harmonic oscillator are exactly $-0.1 \pm i \sqrt{0.99}$
(numerically $-0.1 \pm 0.995 i$). -/
theorem harmonicOscCharPoly_roots_paper_params (s : ℂ) :
    harmonicOscCharPoly (1 / 5 : ℂ) 1 s = 0 ↔
      s = (-1 / 10 : ℂ) + Complex.I * (Real.sqrt (99 / 100) : ℂ) ∨
      s = (-1 / 10 : ℂ) - Complex.I * (Real.sqrt (99 / 100) : ℂ) := by
  have h99 : (0 : ℝ) ≤ 99 / 100 := by norm_num
  have hsq : ((Real.sqrt (99 / 100) : ℝ) : ℂ) ^ 2 = (99 / 100 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h99]
    push_cast
    rfl
  have hfact : harmonicOscCharPoly (1 / 5 : ℂ) 1 s =
      (s - ((-1 / 10 : ℂ) + Complex.I * (Real.sqrt (99 / 100) : ℂ))) *
      (s - ((-1 / 10 : ℂ) - Complex.I * (Real.sqrt (99 / 100) : ℂ))) := by
    unfold harmonicOscCharPoly
    calc s ^ 2 + (1 / 5 : ℂ) * s + 1 ^ 2
        = (s + (1 / 10 : ℂ)) ^ 2 - Complex.I ^ 2 * (99 / 100 : ℂ) := by
          rw [Complex.I_sq]
          ring
      _ = (s + (1 / 10 : ℂ)) ^ 2 -
            Complex.I ^ 2 * ((Real.sqrt (99 / 100) : ℝ) : ℂ) ^ 2 := by
          rw [hsq]
      _ = (s - ((-1 / 10 : ℂ) + Complex.I * (Real.sqrt (99 / 100) : ℂ))) *
          (s - ((-1 / 10 : ℂ) - Complex.I * (Real.sqrt (99 / 100) : ℂ))) := by
          ring
  rw [hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### Section 3.2.2: Forced Van der Pol Oscillator -/

/-- First-order 2D state-space vector field
$\dot{u}_1 = u_2$, $\dot{u}_2 = \mu (1 - u_1^2) u_2 - u_1 + x(t)$ for the forced Van der Pol
oscillator $\ddot{u} - \mu(1 - u^2)\dot{u} + u = x(t)$. -/
def forcedVanDerPolRHS (μ : ℝ) (x : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 1, μ * (1 - (u 0) ^ 2) * u 1 - u 0 + x]

theorem forcedVanDerPolRHS_def (μ : ℝ) (x : ℝ) (u : Fin 2 → ℝ) :
    forcedVanDerPolRHS μ x u = ![u 1, μ * (1 - (u 0) ^ 2) * u 1 - u 0 + x] := by
  rfl

/-- Equivalence between the 2D first-order Van der Pol system and the second-order scalar equation
$\ddot{u} - \mu(1 - u^2)\dot{u} + u = x(t)$. -/
theorem forcedVanDerPol_secondOrder {μ : ℝ} {u₁ u₂ x : ℝ → ℝ} {t : ℝ}
    (hu₁ : HasDerivAt u₁ (u₂ t) t)
    (hu₂ : HasDerivAt u₂ (μ * (1 - u₁ t ^ 2) * u₂ t - u₁ t + x t) t) :
    deriv u₂ t - μ * (1 - u₁ t ^ 2) * deriv u₁ t + u₁ t = x t := by
  rw [hu₁.deriv, hu₂.deriv]
  ring

/-! ### Section 3.2.3: Forced Lorenz System -/

/-- Three-dimensional forced Lorenz vector field
$(\sigma(u_2 - u_3) + x(t), u_1(\rho - u_3) - u_2, u_1 u_2 - \beta u_3)$. -/
noncomputable def forcedLorenzRHS (σ ρ β : ℝ) (x : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![σ * (u.ofLp 1 - u.ofLp 2) + x,
    u.ofLp 0 * (ρ - u.ofLp 2) - u.ofLp 1,
    u.ofLp 0 * u.ofLp 1 - β * u.ofLp 2]

theorem forcedLorenzRHS_def (σ ρ β : ℝ) (x : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    forcedLorenzRHS σ ρ β x u =
      ![σ * (u.ofLp 1 - u.ofLp 2) + x,
        u.ofLp 0 * (ρ - u.ofLp 2) - u.ofLp 1,
        u.ofLp 0 * u.ofLp 1 - β * u.ofLp 2] := by
  rfl

/-- The forced Lorenz vector field decomposes exactly into a linear combination of degree-$\le 2$
Taylor monomials on $\mathbb{R}^3$ plus the linear forcing vector $(x, 0, 0)$. -/
theorem forcedLorenzRHS_in_polyDict_deg2 (σ ρ β : ℝ) (x : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    forcedLorenzRHS σ ρ β x u 0 =
      σ * taylorMonomial ![0, 1, 0] u - σ * taylorMonomial ![0, 0, 1] u + x ∧
    forcedLorenzRHS σ ρ β x u 1 =
      ρ * taylorMonomial ![1, 0, 0] u - taylorMonomial ![1, 0, 1] u -
        taylorMonomial ![0, 1, 0] u ∧
    forcedLorenzRHS σ ρ β x u 2 =
      taylorMonomial ![1, 1, 0] u - β * taylorMonomial ![0, 0, 1] u := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [forcedLorenzRHS, taylorMonomial_def, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Nat.factorial]
    ring

/-! ### Section 3.2.4: Forced Lotka-Volterra Equations and 3D State Augmentation -/

/-- Multiplicatively forced 2D Lotka-Volterra vector field
$(\alpha u_1 - \beta x(t) u_1 u_2, \delta x(t) u_1 u_2 - \gamma u_2)$. -/
def forcedLotkaVolterra2DRHS (α β δ γ : ℝ) (xt : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![α * u 0 - β * xt * u 0 * u 1, δ * xt * u 0 * u 1 - γ * u 1]

theorem forcedLotkaVolterra2DRHS_def (α β δ γ : ℝ) (xt : ℝ) (u : Fin 2 → ℝ) :
    forcedLotkaVolterra2DRHS α β δ γ xt u =
      ![α * u 0 - β * xt * u 0 * u 1, δ * xt * u 0 * u 1 - γ * u 1] := by
  rfl

/-- Augmented 3D Lotka-Volterra NAED vector field
$(\alpha u_1 - \beta u_1 u_2 u_3, \delta u_1 u_2 u_3 - \gamma u_2, \dot{x}(t))$ in which the
derivative signal $\dot{x}(t)$ enters linearly and the autonomous part is a degree-$3$
polynomial. Note that `onefile.tex:664-665` omits $\beta, \delta$ in the display whereas
`(17a)-(17b)` (`onefile.tex:655-656`) and line `660` include them, and `augmentedLotkaVolterra3DRHS`
retains general $(\alpha, \beta, \delta, \gamma)$. -/
def augmentedLotkaVolterra3DRHS (α β δ γ : ℝ) (dxt : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![α * u 0 - β * u 0 * u 1 * u 2, δ * u 0 * u 1 * u 2 - γ * u 1, dxt]

theorem augmentedLotkaVolterra3DRHS_def (α β δ γ : ℝ) (dxt : ℝ) (u : Fin 3 → ℝ) :
    augmentedLotkaVolterra3DRHS α β δ γ dxt u =
      ![α * u 0 - β * u 0 * u 1 * u 2, δ * u 0 * u 1 * u 2 - γ * u 1, dxt] := by
  rfl

/-- State-augmentation theorem for multiplicatively forced Lotka-Volterra equations: if
$(u_1, u_2)$ solves the 2D multiplicatively forced system with differentiable forcing $x(t)$
satisfying $x(0) = 0$, then augmenting the state by $u_3(t) = x(t)$ yields a solution
$(u_1, u_2, u_3)$ of the 3D degree-$3$ polynomial NAED system with linear input forcing
$\dot{x}(t)$ and initial condition $u_3(0) = 0$. -/
theorem lotkaVolterra_state_augmentation {α β δ γ : ℝ} {u₁ u₂ x dx : ℝ → ℝ}
    (hx0 : x 0 = 0)
    (hu₁ : ∀ t, HasDerivAt u₁ (forcedLotkaVolterra2DRHS α β δ γ (x t) ![u₁ t, u₂ t] 0) t)
    (hu₂ : ∀ t, HasDerivAt u₂ (forcedLotkaVolterra2DRHS α β δ γ (x t) ![u₁ t, u₂ t] 1) t)
    (hx : ∀ t, HasDerivAt x (dx t) t) :
    let u₃ := x
    u₃ 0 = 0 ∧
    (∀ t, HasDerivAt u₁ (augmentedLotkaVolterra3DRHS α β δ γ (dx t) ![u₁ t, u₂ t, u₃ t] 0) t) ∧
    (∀ t, HasDerivAt u₂ (augmentedLotkaVolterra3DRHS α β δ γ (dx t) ![u₁ t, u₂ t, u₃ t] 1) t) ∧
    (∀ t, HasDerivAt u₃ (augmentedLotkaVolterra3DRHS α β δ γ (dx t) ![u₁ t, u₂ t, u₃ t] 2) t) := by
  refine ⟨hx0, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · convert hu₁ t using 2
    simp [forcedLotkaVolterra2DRHS, augmentedLotkaVolterra3DRHS]
    ring
  · convert hu₂ t using 2
    simp [forcedLotkaVolterra2DRHS, augmentedLotkaVolterra3DRHS]
    ring
  · simpa [augmentedLotkaVolterra3DRHS] using hx t

/-- The autonomous part of the 3D augmented Lotka-Volterra vector field lies in the span of the
degree-$\le 3$ Taylor polynomial dictionary on $\mathbb{R}^3$. -/
theorem augmentedLotkaVolterra3DRHS_in_polyDict_deg3 (α β δ γ dxt : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    augmentedLotkaVolterra3DRHS α β δ γ dxt u.ofLp 0 =
      α * taylorMonomial ![1, 0, 0] u - β * taylorMonomial ![1, 1, 1] u ∧
    augmentedLotkaVolterra3DRHS α β δ γ dxt u.ofLp 1 =
      δ * taylorMonomial ![1, 1, 1] u - γ * taylorMonomial ![0, 1, 0] u ∧
    augmentedLotkaVolterra3DRHS α β δ γ dxt u.ofLp 2 = dxt := by
  refine ⟨?_, ?_, rfl⟩ <;>
  · simp only [augmentedLotkaVolterra3DRHS, taylorMonomial_def, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Nat.factorial]
    ring

/-! ### Section 3.2.5: Stochastic Gated 1D Diffusion Equation -/

/-- Survival probability $S(t) = \int_0^1 u(z, t)\,dz$ of a diffusing particle on $[0, 1]$. -/
noncomputable def survivalProbability (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, u z t

theorem survivalProbability_def (u : ℝ → ℝ → ℝ) (t : ℝ) :
    survivalProbability u t = ∫ z in (0 : ℝ)..1, u z t := by
  rfl

/-- Binary class label assigned from the terminal survival probability $S(1)$:
$(1, 0)$ if $S(1) < 1/2$, and $(0, 1)$ if $S(1) \ge 1/2$. -/
noncomputable def heatSurvivalLabel (S1 : ℝ) : Fin 2 → ℝ :=
  if S1 < 1 / 2 then ![1, 0] else ![0, 1]

theorem heatSurvivalLabel_def (S1 : ℝ) :
    heatSurvivalLabel S1 = if S1 < 1 / 2 then ![1, 0] else ![0, 1] := by
  rfl

/-- For a solution $u$ of the 1D diffusion equation $u_t(z, t) = \kappa u_{zz}(z, t)$ on
$z \in [0, 1]$ with spatial derivative $u_z = \partial_z u$ satisfying the reflecting Neumann
boundary condition $u_z(0, t) = 0$, the integral survival rate $\int_0^1 u_t(z, t)\,dz$ equals
the right-endpoint diffusive flux $\kappa u_z(1, t)$. -/
theorem survivalProbability_rate_eq_boundary_flux {κ : ℝ} {u ut uz uzz : ℝ → ℝ}
    (huz_deriv : ∀ z ∈ uIcc (0 : ℝ) 1, HasDerivAt u (uz z) z)
    (hpde : ∀ z ∈ uIcc (0 : ℝ) 1, ut z = κ * uzz z)
    (hderiv : ∀ z ∈ uIcc (0 : ℝ) 1, HasDerivAt uz (uzz z) z)
    (huzz_int : IntervalIntegrable uzz volume 0 1)
    (hreflect : uz 0 = 0) :
    (∫ z in (0 : ℝ)..1, ut z) = κ * uz 1 := by
  have hcongr : (∫ z in (0 : ℝ)..1, ut z) = ∫ z in (0 : ℝ)..1, κ * uzz z :=
    intervalIntegral.integral_congr hpde
  have hdu_eq : ∀ z ∈ Icc (0 : ℝ) 1, deriv u z = uz z :=
    fun z hz ↦ (huz_deriv z (Icc_subset_uIcc hz)).deriv
  have hdu_cont : ContinuousOn (deriv u) (Icc (0 : ℝ) 1) :=
    ContinuousOn.congr
      (f := uz)
      (fun z hz ↦ (hderiv z (Icc_subset_uIcc hz)).continuousAt.continuousWithinAt)
      hdu_eq
  have hdu_deriv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv u) (uzz z) z := by
    intro z hz
    have hev : deriv u =ᶠ[𝓝 z] uz :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) fun y hy ↦
        hdu_eq y (Ioo_subset_Icc_self hy)
    exact (hderiv z (Icc_subset_uIcc (Ioo_subset_Icc_self hz))).congr_of_eventuallyEq hev
  have hftc : (∫ z in (0 : ℝ)..1, uzz z) = deriv u 1 - deriv u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hdu_cont hdu_deriv huzz_int
  rw [hcongr, intervalIntegral.integral_const_mul, hftc,
    hdu_eq 1 (right_mem_Icc.mpr zero_le_one), hdu_eq 0 (left_mem_Icc.mpr zero_le_one),
    hreflect, sub_zero]

/-- Explicit Courant-Friedrichs-Lewy (CFL) diffusive stability ratio verification for the paper's
discretization parameters $\kappa = 0.165$, $dt = 0.01$, and $dx = 0.05$:
$\frac{\kappa \, dt}{(dx)^2} = 0.66 < 1$. -/
theorem gatedDiffusion_cfl_ratio :
    (0.165 : ℝ) * 0.01 / (0.05 ^ 2) = 0.66 ∧
    (0.165 : ℝ) * 0.01 / (0.05 ^ 2) < 1 := by
  constructor <;> norm_num

end Papers.arxiv_2011_11096
