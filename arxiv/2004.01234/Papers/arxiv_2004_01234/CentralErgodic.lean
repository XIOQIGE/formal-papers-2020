module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. P. McCarthy, "The Ergodic Theorem for
   Random Walks on Finite Quantum Groups", arXiv:2004.01234 (v2),
   https://arxiv.org/abs/2004.01234, DOI: https://doi.org/10.1080/00927872.2021.1908551.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.Plancherel
public import Papers.arxiv_2004_01234.SpectralAndDuals

import Mathlib.Analysis.Normed.Algebra.GelfandRadius

/-!
# Zhang Convergence and Baraquin's Ergodic Theorem on Finite Quantum Groups

This module formalizes Section 5.2 (*Zhang Convergence*) and Section 5.4 (*Baraquin's Ergodic
Theorem*) of J. P. McCarthy, *"The Ergodic Theorem for Random Walks on Finite Quantum Groups"*,
`arXiv:2004.01234v2` (Comm. Algebra 49:9, 2021, 3850--3871), under standard Lean axioms.

Section 5.2 establishes Zhang convergence (Theorem 5.1): for any state $\nu \in M_p(G)$ placing
strictly positive weight $\nu(p_\varepsilon) = \nu(\eta) > 0$ on the Haar projection $\eta$,
decomposing the Riesz density $f_\nu = \frac{\nu(\eta)}{\int_G \eta}\eta + f_\psi$ expresses $\nu$
as a convex combination $\nu(\eta)\varepsilon + (1 - \nu(\eta))\tilde{\psi}$ (when
$\nu(\eta) < 1$), localizes $\sigma(T_\nu) \subseteq \overline{B}_{1 - \nu(\eta)}(\nu(\eta))$ with
$\sigma(T_\nu) \cap \mathbb{T} = \{1\}$, and proves that the convolution powers
$(\nu^{\star k})_{k \ge 1}$ converge to an idempotent state. Section 5.4 defines the functional
$L^2$-norm squared $\|\varphi\|_2^2 = \int_G |f_\varphi|^2$, states the Plancherel expansion
(Eq. (14)) and Diaconis--Shahshahani upper bound for $\|\nu^{\star k} - \pi\|$, derives the scalar
Fourier transform formula for central states $f_\nu = \sum_\alpha f_\alpha \chi_\alpha$, proves
Baraquin's Ergodic Theorem (Corollary 5.3: $|f_\alpha| < d_\alpha$ for all $\alpha \neq \tau$),
and instantiates both theorems on the non-commutative group algebra $\mathbb{C}[S_3]$.

## Main declarations

- `Papers.arxiv_2004_01234.zhangResidualDensity`,
  `Papers.arxiv_2004_01234.zhangNormalizedResidual`,
  `Papers.arxiv_2004_01234.spectrum_stochasticOperator_subset_closedBall`,
  `Papers.arxiv_2004_01234.peripheral_spectrum_eq_one_of_haarProjection_pos`,
  `Papers.arxiv_2004_01234.tendsto_convPow_of_haarProjection_pos`,
  `Papers.arxiv_2004_01234.exists_tendsto_convPow_of_haarProjection_pos`: Zhang density
  decomposition, spectral ball localization, and convergence of $(\nu^{\star k})_{k \ge 1}$
  whenever $\nu(\eta) > 0$.
- `Papers.arxiv_2004_01234.l2NormSq`,
  `Papers.arxiv_2004_01234.l2NormSq_convPow_sub_haarState`,
  `Papers.arxiv_2004_01234.distanceToRandom_sq_le_sum_fourierTransform`,
  `Papers.arxiv_2004_01234.fourierTransform_central_state`,
  `Papers.arxiv_2004_01234.l2NormSq_convPow_sub_haarState_of_central`: Plancherel $L^2$
  identity, Diaconis--Shahshahani upper bound, and central-state Fourier formulas.
- `Papers.arxiv_2004_01234.isErgodicWalk_iff_tendsto_l2NormSq_zero`,
  `Papers.arxiv_2004_01234.baraquin_ergodic_theorem`,
  `Papers.arxiv_2004_01234.baraquin_ergodic_theorem_centralAlgebra`,
  `Papers.arxiv_2004_01234.permThreeHalfCounitHalfHaarState_witness`: Baraquin's Ergodic
  Theorem and non-commutative witness on $\mathbb{C}[S_3]$.

## Source correspondence

- `main.tex` (`arXiv:2004.01234v2`):
  - §5.2 (Theorem 5.1, `main.tex:759-805`): `haarProjection_nonneg`,
    `haarProjection_apply_nonneg_of_mem_stateSpace`, `haarProjection_apply_re_bounds`,
    `zhangResidualDensity`,
    `zhangResidualDensity_nonneg`, `haarState_zhangResidualDensity`, `zhangNormalizedResidual`,
    `zhangNormalizedResidual_mem_stateSpace`, `spectrum_stochasticOperator_subset_closedBall`,
    `peripheral_spectrum_eq_one_of_haarProjection_pos`,
    `spectrum_inter_sphere_eq_one_of_haarProjection_pos`,
    `tendsto_stochasticOperator_pow_of_haarProjection_pos`,
    `tendsto_convPow_of_haarProjection_pos`, `exists_tendsto_convPow_of_haarProjection_pos`,
    `exists_tendsto_convPow_of_stateSupportProj_counitState_pos`.
  - §5.4 (Eq. (14) at `main.tex:844-846`, Corollary 5.3 at `main.tex:873-877`): `l2NormSq`,
    `l2NormSq_convPow_sub_haarState`, `distanceToRandom_sq_le_sum_fourierTransform`,
    `fourierTransform_central_state`,
    `conjTranspose_pow_mul_pow_fourierTransform_central_state`,
    `l2NormSq_convPow_sub_haarState_of_central`, `isErgodicWalk_iff_tendsto_l2NormSq_zero`,
    `baraquin_ergodic_theorem`, `baraquin_ergodic_theorem_centralAlgebra`,
    `rieszDensity_counitState_eq_sum_irrepChar`, `permThreeHalfCounitHalfHaarState_witness`.

## Formalization notes

- Section 5.4, Eq. (14) (`main.tex:844-846`): the displayed Plancherel expansion omits the matrix
  trace around the $d_\alpha \times d_\alpha$ matrix product
  $(\widehat{\nu}(\alpha)^*)^k \widehat{\nu}(\alpha)^k$, although `main.tex:869-871` implicitly
  applies $\mathrm{Tr}(I_{d_\alpha}) = d_\alpha$ to pass to the scalar sum. Both
  `l2NormSq_convPow_sub_haarState` and `distanceToRandom_sq_le_sum_fourierTransform` include the
  explicit `Matrix.trace` factor.
-/

public section
noncomputable section

namespace Papers.arxiv_2004_01234

open Coalgebra Filter HopfAlgebra Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix MonoidAlgebra TensorProduct

/-! ### Section 5.2: Zhang Convergence -/

section ZhangConvergence

variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- The central Haar projection $\eta$ is positive in $F(G)$. -/
theorem haarProjection_nonneg : (0 : A) ≤ CStarHopfAlgebra.haarProjection A := by
  have hp := CStarHopfAlgebra.isStarProjection_haarProjection (A := A)
  have hidem : star (CStarHopfAlgebra.haarProjection A) * CStarHopfAlgebra.haarProjection A =
      CStarHopfAlgebra.haarProjection A := by
    rw [CStarHopfAlgebra.star_haarProjection, hp.isIdempotentElem.eq]
  rw [← hidem]
  exact star_mul_self_nonneg (CStarHopfAlgebra.haarProjection A)

/-- For every state $\nu \in M_p(G)$, the pairing $\nu(\eta)$ is non-negative in $\mathbb{C}$. -/
theorem haarProjection_apply_nonneg_of_mem_stateSpace {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    (0 : ℂ) ≤ ν (CStarHopfAlgebra.haarProjection A) :=
  TauCeti.map_nonneg_of_mem_stateSpace hν haarProjection_nonneg

/-- For every state $\nu \in M_p(G)$, the pairing $\nu(\eta)$ is real with
$0 \le \mathrm{Re}\,\nu(\eta) \le 1$. -/
theorem haarProjection_apply_re_bounds {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    (ν (CStarHopfAlgebra.haarProjection A)).im = 0 ∧
      0 ≤ (ν (CStarHopfAlgebra.haarProjection A)).re ∧
      (ν (CStarHopfAlgebra.haarProjection A)).re ≤ 1 := by
  obtain ⟨hre0, him0⟩ := Complex.nonneg_iff.mp (haarProjection_apply_nonneg_of_mem_stateSpace hν)
  have h1_sub : (0 : A) ≤ 1 - CStarHopfAlgebra.haarProjection A := by
    have hp := CStarHopfAlgebra.isStarProjection_haarProjection (A := A)
    have hidem : star (1 - CStarHopfAlgebra.haarProjection A) *
        (1 - CStarHopfAlgebra.haarProjection A) = 1 - CStarHopfAlgebra.haarProjection A := by
      simp only [star_sub, star_one, CStarHopfAlgebra.star_haarProjection, sub_mul, mul_sub,
        one_mul, mul_one, hp.isIdempotentElem.eq]
      abel
    rw [← hidem]
    exact star_mul_self_nonneg (1 - CStarHopfAlgebra.haarProjection A)
  have hnonneg_sub : (0 : ℂ) ≤ ν (1 - CStarHopfAlgebra.haarProjection A) :=
    TauCeti.map_nonneg_of_mem_stateSpace hν h1_sub
  rw [map_sub, TauCeti.map_one_of_mem_stateSpace hν, Complex.nonneg_iff] at hnonneg_sub
  refine ⟨him0.symm, hre0, ?_⟩
  simp only [Complex.sub_re, Complex.one_re] at hnonneg_sub
  linarith

/-- For every state $\nu \in M_p(G)$, the real-part condition
$0 < \mathrm{Re}\,\nu(\eta)$ is equivalent to $\nu(\eta) \neq 0$. -/
theorem haarProjection_apply_re_pos_iff_ne_zero {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    0 < (ν (CStarHopfAlgebra.haarProjection A)).re ↔
      ν (CStarHopfAlgebra.haarProjection A) ≠ 0 := by
  obtain ⟨him0, hre0, _⟩ := haarProjection_apply_re_bounds hν
  refine ⟨fun hpos hzero ↦ by rw [hzero, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos,
    fun hne ↦ lt_of_le_of_ne hre0 fun h0 ↦ hne (Complex.ext h0.symm him0)⟩

/-- The residual Riesz density $f_\psi = f_\nu - \frac{\nu(\eta)}{\int_G \eta}\eta$ in the
decomposition $M_p(G) \subset \mathbb{C}\varepsilon \oplus (\ker \varepsilon)^*$. -/
def zhangResidualDensity (ν : WeakDual ℂ A) : A :=
  ν.rieszDensity -
    (ν (CStarHopfAlgebra.haarProjection A) *
      (CStarHopfAlgebra.haarState A (CStarHopfAlgebra.haarProjection A))⁻¹) •
      CStarHopfAlgebra.haarProjection A

/-- Definitional unfolding of `zhangResidualDensity`. -/
theorem zhangResidualDensity_def (ν : WeakDual ℂ A) :
    zhangResidualDensity ν =
      ν.rieszDensity -
        (ν (CStarHopfAlgebra.haarProjection A) *
          (CStarHopfAlgebra.haarState A (CStarHopfAlgebra.haarProjection A))⁻¹) •
          CStarHopfAlgebra.haarProjection A := by
  rfl

@[simp, grind =]
theorem zhangResidualDensity_eq (ν : WeakDual ℂ A) :
    zhangResidualDensity ν =
      ν.rieszDensity -
        (ν (CStarHopfAlgebra.haarProjection A) *
          (CStarHopfAlgebra.haarState A (CStarHopfAlgebra.haarProjection A))⁻¹) •
          CStarHopfAlgebra.haarProjection A := by
  rfl

private lemma apply_haarProjection_eq_counit_rieszDensity_mul (ν : WeakDual ℂ A) :
    ν (CStarHopfAlgebra.haarProjection A) =
      Coalgebra.counit (R := ℂ) ν.rieszDensity *
        CStarHopfAlgebra.haarState A (CStarHopfAlgebra.haarProjection A) := by
  rw [← CStarHopfAlgebra.haarState_mul_rieszDensity ν (CStarHopfAlgebra.haarProjection A),
    CStarHopfAlgebra.haarProjection_mul ν.rieszDensity, map_smul, smul_eq_mul]

/-- The residual density $f_\psi$ annihilates the Haar projection $\eta$ on the right. -/
theorem zhangResidualDensity_mul_haarProjection (ν : WeakDual ℂ A) :
    zhangResidualDensity ν * CStarHopfAlgebra.haarProjection A = 0 := by
  rw [zhangResidualDensity_eq, sub_mul, smul_mul_assoc,
    CStarHopfAlgebra.haarProjection_mul_self, CStarHopfAlgebra.mul_haarProjection,
    apply_haarProjection_eq_counit_rieszDensity_mul, mul_assoc,
    mul_inv_cancel₀ CStarHopfAlgebra.haarState_haarProjection_ne_zero, mul_one, sub_self]

/-- The residual density $f_\psi$ annihilates the Haar projection $\eta$ on the left. -/
theorem haarProjection_mul_zhangResidualDensity (ν : WeakDual ℂ A) :
    CStarHopfAlgebra.haarProjection A * zhangResidualDensity ν = 0 := by
  rw [zhangResidualDensity_eq, mul_sub, mul_smul_comm,
    CStarHopfAlgebra.haarProjection_mul_self, CStarHopfAlgebra.haarProjection_mul,
    apply_haarProjection_eq_counit_rieszDensity_mul, mul_assoc,
    mul_inv_cancel₀ CStarHopfAlgebra.haarState_haarProjection_ne_zero, mul_one, sub_self]

/-- The residual density $f_\psi$ lies in $\ker \varepsilon$. -/
theorem counit_zhangResidualDensity (ν : WeakDual ℂ A) :
    Coalgebra.counit (R := ℂ) (zhangResidualDensity ν) = 0 := by
  rw [zhangResidualDensity_eq, map_sub, map_smul, smul_eq_mul,
    CStarHopfAlgebra.counit_haarProjection, mul_one,
    apply_haarProjection_eq_counit_rieszDensity_mul, mul_assoc,
    mul_inv_cancel₀ CStarHopfAlgebra.haarState_haarProjection_ne_zero, mul_one, sub_self]

/-- Corner sandwich identity $f_\psi = (1 - \eta)^* f_\nu (1 - \eta)$. -/
theorem zhangResidualDensity_eq_sandwich (ν : WeakDual ℂ A) :
    zhangResidualDensity ν =
      star (1 - CStarHopfAlgebra.haarProjection A) * ν.rieszDensity *
        (1 - CStarHopfAlgebra.haarProjection A) := by
  have h1 : (1 - CStarHopfAlgebra.haarProjection A) * zhangResidualDensity ν *
      (1 - CStarHopfAlgebra.haarProjection A) = zhangResidualDensity ν := by
    rw [sub_mul, one_mul, haarProjection_mul_zhangResidualDensity, sub_zero, mul_sub, mul_one,
      zhangResidualDensity_mul_haarProjection, sub_zero]
  have hkill : (1 - CStarHopfAlgebra.haarProjection A) * CStarHopfAlgebra.haarProjection A = 0 := by
    rw [sub_mul, one_mul, CStarHopfAlgebra.haarProjection_mul_self, sub_self]
  have hleft : (1 - CStarHopfAlgebra.haarProjection A) * zhangResidualDensity ν =
      (1 - CStarHopfAlgebra.haarProjection A) * ν.rieszDensity := by
    rw [zhangResidualDensity_eq, mul_sub, mul_smul_comm, hkill, smul_zero, sub_zero]
  rw [star_sub, star_one, CStarHopfAlgebra.star_haarProjection, ← hleft, h1]

/-- For every state $\nu \in M_p(G)$, the residual density $f_\psi$ satisfies $f_\psi \ge 0$. -/
theorem zhangResidualDensity_nonneg {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    (0 : A) ≤ zhangResidualDensity ν := by
  rw [zhangResidualDensity_eq_sandwich]
  exact star_left_conjugate_nonneg (WeakDual.rieszDensity_nonneg_of_mem_stateSpace hν) _

/-- For every state $\nu \in M_p(G)$, the Haar integral of the residual density $f_\psi$ equals
$\int_G f_\psi = 1 - \nu(\eta)$. -/
theorem haarState_zhangResidualDensity {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    CStarHopfAlgebra.haarState A (zhangResidualDensity ν) =
      1 - ν (CStarHopfAlgebra.haarProjection A) := by
  rw [zhangResidualDensity_eq, map_sub, map_smul, smul_eq_mul,
    CStarHopfAlgebra.haarState_rieszDensity, TauCeti.map_one_of_mem_stateSpace hν, mul_assoc,
    inv_mul_cancel₀ CStarHopfAlgebra.haarState_haarProjection_ne_zero, mul_one]

/-- Functional decomposition $\nu = \nu(\eta)\varepsilon + \mathcal{F}(f_\psi)$. -/
theorem eq_haarProjection_smul_counitState_add_rieszDensityEquiv_symm (ν : WeakDual ℂ A) :
    ν = ν (CStarHopfAlgebra.haarProjection A) • CStarHopfAlgebra.counitState A +
      (CStarHopfAlgebra.rieszDensityEquiv A).symm (zhangResidualDensity ν) := by
  apply (CStarHopfAlgebra.rieszDensityEquiv A).injective
  simp only [map_add, map_smul, CStarHopfAlgebra.rieszDensityEquiv_apply,
    WeakDual.rieszDensity_counitState, WeakDual.rieszDensity_rieszDensityEquiv_symm,
    zhangResidualDensity_eq, smul_smul]
  abel

/-- The normalized residual state $\tilde{\psi} = \mathcal{F}((1 - \nu(\eta))^{-1} f_\psi)$
when $\nu(\eta) < 1$. -/
def zhangNormalizedResidual (ν : WeakDual ℂ A) : WeakDual ℂ A :=
  (CStarHopfAlgebra.rieszDensityEquiv A).symm
    ((1 - ν (CStarHopfAlgebra.haarProjection A))⁻¹ • zhangResidualDensity ν)

/-- Definitional unfolding of `zhangNormalizedResidual`. -/
theorem zhangNormalizedResidual_def (ν : WeakDual ℂ A) :
    zhangNormalizedResidual ν =
      (CStarHopfAlgebra.rieszDensityEquiv A).symm
        ((1 - ν (CStarHopfAlgebra.haarProjection A))⁻¹ • zhangResidualDensity ν) := by
  rfl

@[simp, grind =]
theorem zhangNormalizedResidual_rieszDensity (ν : WeakDual ℂ A) :
    (zhangNormalizedResidual ν).rieszDensity =
      (1 - ν (CStarHopfAlgebra.haarProjection A))⁻¹ • zhangResidualDensity ν :=
  WeakDual.rieszDensity_rieszDensityEquiv_symm _

/-- Whenever $\nu \in M_p(G)$ satisfies $\mathrm{Re}\,\nu(\eta) < 1$, the normalized residual
functional $\tilde{\psi}$ belongs to the state space $M_p(G)$. -/
theorem zhangNormalizedResidual_mem_stateSpace {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hlt : (ν (CStarHopfAlgebra.haarProjection A)).re < 1) :
    zhangNormalizedResidual ν ∈ TauCeti.stateSpace A := by
  obtain ⟨him0, _, _⟩ := haarProjection_apply_re_bounds hν
  have hsub_eq : 1 - ν (CStarHopfAlgebra.haarProjection A) =
      ((1 - (ν (CStarHopfAlgebra.haarProjection A)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him0]
  have hsub_pos : 0 < 1 - (ν (CStarHopfAlgebra.haarProjection A)).re := sub_pos.mpr hlt
  have hinv_nonneg : (0 : ℂ) ≤ (1 - ν (CStarHopfAlgebra.haarProjection A))⁻¹ := by
    rw [hsub_eq, ← Complex.ofReal_inv, Complex.zero_le_real]
    exact inv_nonneg.mpr hsub_pos.le
  have hne : 1 - ν (CStarHopfAlgebra.haarProjection A) ≠ 0 := by
    rw [hsub_eq, ne_eq, Complex.ofReal_eq_zero]
    exact hsub_pos.ne'
  rw [WeakDual.mem_stateSpace_iff_rieszDensity, zhangNormalizedResidual_rieszDensity]
  refine ⟨smul_nonneg hinv_nonneg (zhangResidualDensity_nonneg hν), ?_⟩
  rw [map_smul, smul_eq_mul, haarState_zhangResidualDensity hν, inv_mul_cancel₀ hne]

/-- Convex-combination decomposition $\nu = \nu(\eta)\varepsilon + (1 - \nu(\eta))\tilde{\psi}$
whenever $\mathrm{Re}\,\nu(\eta) < 1$. -/
theorem eq_convex_counitState_zhangNormalizedResidual (ν : WeakDual ℂ A)
    (hlt : (ν (CStarHopfAlgebra.haarProjection A)).re < 1) :
    ν = ν (CStarHopfAlgebra.haarProjection A) • CStarHopfAlgebra.counitState A +
      (1 - ν (CStarHopfAlgebra.haarProjection A)) • zhangNormalizedResidual ν := by
  have hne : 1 - ν (CStarHopfAlgebra.haarProjection A) ≠ 0 := by
    intro h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre0
    linarith
  conv_lhs => rw [eq_haarProjection_smul_counitState_add_rieszDensityEquiv_symm ν]
  congr 1
  rw [zhangNormalizedResidual_def, ← map_smul, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Stochastic operator decomposition
$T_\nu = \nu(\eta) I_{F(G)} + (1 - \nu(\eta)) T_{\tilde{\psi}}$
whenever $\mathrm{Re}\,\nu(\eta) < 1$. -/
theorem stochasticOperator_eq_convex_id_zhangNormalizedResidual (ν : WeakDual ℂ A)
    (hlt : (ν (CStarHopfAlgebra.haarProjection A)).re < 1) :
    stochasticOperator ν =
      ν (CStarHopfAlgebra.haarProjection A) • LinearMap.id +
        (1 - ν (CStarHopfAlgebra.haarProjection A)) •
          stochasticOperator (zhangNormalizedResidual ν) := by
  conv_lhs => rw [eq_convex_counitState_zhangNormalizedResidual ν hlt]
  simp only [stochasticOperator_eq_markovSlice, CStarHopfAlgebra.markovSlice_add,
    CStarHopfAlgebra.markovSlice_smul, CStarHopfAlgebra.markovSlice_counitState]

/-- Spectral ball localization: for every state $\nu \in M_p(G)$,
$\sigma(T_\nu) \subseteq \overline{B}_{1 - \nu(\eta)}(\nu(\eta))$. -/
theorem spectrum_stochasticOperator_subset_closedBall
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    spectrum ℂ (stochasticOperator ν) ⊆
      Metric.closedBall (ν (CStarHopfAlgebra.haarProjection A))
        (1 - (ν (CStarHopfAlgebra.haarProjection A)).re) := by
  obtain ⟨him0, _, hre_le⟩ := haarProjection_apply_re_bounds hν
  set p : ℂ := ν (CStarHopfAlgebra.haarProjection A)
  have hp_real : p = (p.re : ℂ) := Complex.ext rfl him0
  rcases eq_or_lt_of_le hre_le with hp1 | hlt
  · have hp_one : p = 1 := by rw [hp_real, hp1, Complex.ofReal_one]
    have hl1_zero : CStarHopfAlgebra.l1Norm (zhangResidualDensity ν) = 0 := by
      rw [CStarHopfAlgebra.l1Norm_of_nonneg (zhangResidualDensity_nonneg hν),
        haarState_zhangResidualDensity hν, show ν (CStarHopfAlgebra.haarProjection A) = p from rfl,
        hp_one, sub_self, Complex.zero_re]
    have hres_zero : zhangResidualDensity ν = 0 :=
      (CStarHopfAlgebra.l1Norm_eq_zero_iff).mp hl1_zero
    have hν_eq : ν = CStarHopfAlgebra.counitState A := by
      rw [eq_haarProjection_smul_counitState_add_rieszDensityEquiv_symm ν,
        show ν (CStarHopfAlgebra.haarProjection A) = p from rfl, hp_one, one_smul, hres_zero,
        map_zero, add_zero]
    have hT_id : stochasticOperator ν = LinearMap.id := by
      rw [hν_eq, stochasticOperator_eq_markovSlice, CStarHopfAlgebra.markovSlice_counitState]
    intro μ hμ
    rw [hT_id] at hμ
    obtain ⟨a, ha⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
    have ha0 : a ≠ 0 := (Module.End.hasEigenvector_iff.mp ha).2
    have h1a : μ • a = (1 : ℂ) • a := by simpa using ha.apply_eq_smul.symm
    have hμ1 : μ = 1 := smul_left_injective ℂ ha0 h1a
    rw [Metric.mem_closedBall, hμ1, hp_one, dist_self, Complex.one_re, sub_self]
  · set ψ : WeakDual ℂ A := zhangNormalizedResidual ν
    have hψ : ψ ∈ TauCeti.stateSpace A := zhangNormalizedResidual_mem_stateSpace hν hlt
    have hsub_pos : 0 < 1 - p.re := sub_pos.mpr hlt
    have h1p_eq : 1 - p = ((1 - p.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him0])
    have h1p_ne : 1 - p ≠ 0 := by
      rw [h1p_eq, ne_eq, Complex.ofReal_eq_zero]
      exact hsub_pos.ne'
    have h1p_norm : ‖1 - p‖ = 1 - p.re := by
      rw [h1p_eq, Complex.norm_real, Real.norm_of_nonneg hsub_pos.le]
    intro μ hμ
    obtain ⟨a, ha⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
    have ha0 : a ≠ 0 := (Module.End.hasEigenvector_iff.mp ha).2
    have happly : stochasticOperator ν a = μ • a := ha.apply_eq_smul
    rw [stochasticOperator_eq_convex_id_zhangNormalizedResidual ν hlt, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply] at happly
    change p • a + (1 - p) • stochasticOperator ψ a = μ • a at happly
    have hψ_eig : stochasticOperator ψ a = ((μ - p) / (1 - p)) • a := by
      have hscale : (1 - p) • stochasticOperator ψ a = (μ - p) • a := by
        rw [sub_smul μ p a]
        exact eq_sub_of_add_eq' happly
      calc stochasticOperator ψ a
          = ((1 - p)⁻¹ * (1 - p)) • stochasticOperator ψ a := by
              rw [inv_mul_cancel₀ h1p_ne, one_smul]
        _ = (1 - p)⁻¹ • ((1 - p) • stochasticOperator ψ a) := (smul_smul _ _ _).symm
        _ = (1 - p)⁻¹ • ((μ - p) • a) := by rw [hscale]
        _ = ((μ - p) / (1 - p)) • a := by rw [smul_smul, div_eq_inv_mul]
    have hquot_mem : (μ - p) / (1 - p) ∈ spectrum ℂ (stochasticOperator ψ) :=
      (Module.End.hasEigenvalue_of_hasEigenvector
        ((Module.End.hasEigenvector_iff).mpr
          ⟨Module.End.mem_eigenspace_iff.mpr hψ_eig, ha0⟩)).mem_spectrum
    have hquot_le : ‖(μ - p) / (1 - p)‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (one_mem_spectrum_and_spectrum_subset_closedBall hψ).2 hquot_mem
    rw [norm_div, h1p_norm, div_le_one hsub_pos] at hquot_le
    rwa [Metric.mem_closedBall, dist_eq_norm]

/-- Peripheral eigenvalue uniqueness: for every state $\nu \in M_p(G)$ with $\nu(\eta) > 0$,
the only element of $\sigma(T_\nu)$ of modulus $1$ is $\lambda = 1$. -/
theorem peripheral_spectrum_eq_one_of_haarProjection_pos {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hpos : 0 < (ν (CStarHopfAlgebra.haarProjection A)).re)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (stochasticOperator ν)) (hnorm : ‖μ‖ = 1) :
    μ = 1 := by
  obtain ⟨him0, _, hre_le⟩ := haarProjection_apply_re_bounds hν
  set p : ℂ := ν (CStarHopfAlgebra.haarProjection A)
  have hball := spectrum_stochasticOperator_subset_closedBall hν hμ
  rw [Metric.mem_closedBall, dist_eq_norm] at hball
  have hsq_le : ‖μ - p‖ ^ 2 ≤ (1 - p.re) ^ 2 :=
    sq_le_sq.mpr
      (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (sub_nonneg.mpr hre_le)]; exact hball)
  have hμ_sq : μ.re ^ 2 + μ.im ^ 2 = 1 := by
    have h := Complex.sq_norm μ
    rw [hnorm, one_pow, Complex.normSq_apply] at h
    linarith
  have hdiff_sq : ‖μ - p‖ ^ 2 = (μ.re - p.re) ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, him0, sub_zero]
    ring
  rw [hdiff_sq] at hsq_le
  have hre_ge : 1 ≤ μ.re := by nlinarith
  have hre_le1 : μ.re ≤ 1 := by nlinarith [sq_nonneg μ.im]
  have him_zero : μ.im = 0 := by nlinarith
  exact Complex.ext (le_antisymm hre_le1 hre_ge) him_zero

/-- The peripheral spectrum $\sigma(T_\nu) \cap \mathbb{T}$ equals $\{1\}$ whenever
$\nu \in M_p(G)$ satisfies $\nu(\eta) > 0$. -/
theorem spectrum_inter_sphere_eq_one_of_haarProjection_pos {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hpos : 0 < (ν (CStarHopfAlgebra.haarProjection A)).re) :
    spectrum ℂ (stochasticOperator ν) ∩ Metric.sphere (0 : ℂ) 1 = {1} := by
  ext μ
  simp only [Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right, Set.mem_singleton_iff]
  exact ⟨fun ⟨hμ, hn⟩ ↦ peripheral_spectrum_eq_one_of_haarProjection_pos hν hpos hμ hn,
    fun h ↦ h ▸ ⟨(one_mem_spectrum_and_spectrum_subset_closedBall hν).1, norm_one⟩⟩

private lemma haarState_stochasticOperator_zhang {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (x : A) :
    CStarHopfAlgebra.haarState A (stochasticOperator ν x) = CStarHopfAlgebra.haarState A x := by
  rw [stochasticOperator_eq_markovSlice]
  exact CStarHopfAlgebra.haarState_markovSlice hν x

/-- Operator-iterate convergence in Zhang's theorem: for every state $\nu \in M_p(G)$ with
$\nu(\eta) > 0$ and every $x \in F(G)$, $(T_\nu^k x)_{k \in \mathbb{N}}$ converges to the
Cesàro orthogonal projection $P_\nu x$. -/
theorem tendsto_stochasticOperator_pow_of_haarProjection_pos {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hpos : 0 < (ν (CStarHopfAlgebra.haarProjection A)).re)
    (x : A) :
    Tendsto (fun k : ℕ ↦ ((stochasticOperator ν) ^ k) x) atTop
      (𝓝 ((isSchwarzMap_stochasticOperator hν).cesaroProjection
        CStarHopfAlgebra.haarState_mem_stateSpace
        (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState) x)) := by
  let Φ : Module.End ℂ A := stochasticOperator ν
  have hΦ : Φ.IsSchwarzMap := isSchwarzMap_stochasticOperator hν
  let R : Submodule ℂ A := LinearMap.range (Φ - LinearMap.id)
  have hR_inv : ∀ y ∈ R, Φ y ∈ R := by
    rintro y ⟨z, rfl⟩
    refine ⟨Φ z, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  let ΦR : Module.End ℂ R := Φ.restrict hR_inv
  have h1_not_mem : (1 : ℂ) ∉ spectrum ℂ ΦR := by
    intro h1
    obtain ⟨⟨v, hvR⟩, hv⟩ :=
      (Module.End.hasEigenvalue_iff_mem_spectrum.mpr h1).exists_hasEigenvector
    have hv_apply : Φ v = v := by simpa [ΦR] using congrArg Subtype.val hv.apply_eq_smul
    have hv_ker : v ∈ LinearMap.ker (Φ - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hv_apply, sub_self]
    have hdisj := hΦ.disjoint_ker_range_sub_smul CStarHopfAlgebra.haarState_mem_stateSpace
      (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
      (haarState_stochasticOperator_zhang hν) (norm_one : ‖(1 : ℂ)‖ = 1)
    rw [one_smul] at hdisj
    have hv0 : v = 0 := by
      have hmem : v ∈ LinearMap.ker (Φ - LinearMap.id) ⊓ R := ⟨hv_ker, hvR⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot] at hmem
    exact (Module.End.hasEigenvector_iff.mp hv).2 (Subtype.ext hv0)
  have htend_R : ∀ y ∈ R, Tendsto (fun k : ℕ ↦ (Φ ^ k) y) atTop (𝓝 0) := by
    intro y hy
    rcases subsingleton_or_nontrivial R with _ | _
    · have hy0 : y = 0 := congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : R) 0)
      simp [hy0]
    · let T : R →L[ℂ] R := LinearMap.toContinuousLinearMap ΦR
      have hspec_sub : ∀ μ ∈ spectrum ℂ T, ‖μ‖₊ < 1 := by
        intro μ hμ
        rw [ContinuousLinearMap.spectrum_eq] at hμ
        change μ ∈ spectrum ℂ ΦR at hμ
        obtain ⟨⟨v, hvR⟩, hv⟩ :=
          (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
        have hv_apply : Φ v = μ • v := by simpa [ΦR] using congrArg Subtype.val hv.apply_eq_smul
        have hvne : v ≠ 0 := fun h0 ↦ (Module.End.hasEigenvector_iff.mp hv).2 (Subtype.ext h0)
        have hμΦ : μ ∈ spectrum ℂ Φ :=
          (Module.End.hasEigenvalue_of_hasEigenvector
            ((Module.End.hasEigenvector_iff).mpr
              ⟨Module.End.mem_eigenspace_iff.mpr hv_apply, hvne⟩)).mem_spectrum
        have hle : ‖μ‖₊ ≤ 1 := by
          have hb : ‖μ‖ ≤ 1 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using
              (one_mem_spectrum_and_spectrum_subset_closedBall hν).2 hμΦ
          exact_mod_cast hb
        refine lt_of_le_of_ne hle fun heq ↦ h1_not_mem ?_
        have hμ1 : μ = 1 := peripheral_spectrum_eq_one_of_haarProjection_pos hν hpos hμΦ
          (congrArg NNReal.toReal heq)
        rwa [hμ1] at hμ
      have hρ : spectralRadius ℂ T < 1 := spectrum.spectralRadius_lt_of_forall_lt T hspec_sub
      rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_one] at hρ
      set r : ℝ := (gelfandRadius T + 1) / 2
      have hg_lt : gelfandRadius T < r := by dsimp [r]; linarith
      have hr_lt : r < 1 := by dsimp [r]; linarith
      obtain ⟨C, -, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hg_lt
      have hpow_coe (k : ℕ) : (Φ ^ k) y = (((T ^ k) ⟨y, hy⟩ : R) : A) := by
        induction k with
        | zero => rfl
        | succ k ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]; rfl
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound (k : ℕ) : ‖(Φ ^ k) y‖ ≤ C * ‖(⟨y, hy⟩ : R)‖ * r ^ k := by
        rw [hpow_coe k]
        change ‖(T ^ k) ⟨y, hy⟩‖ ≤ _
        calc ‖(T ^ k) ⟨y, hy⟩‖ ≤ ‖T ^ k‖ * ‖(⟨y, hy⟩ : R)‖ := (T ^ k).le_opNorm _
          _ ≤ (C * r ^ k) * ‖(⟨y, hy⟩ : R)‖ := by gcongr; exact hC k
          _ = C * ‖(⟨y, hy⟩ : R)‖ * r ^ k := by ring
      have hr_lim : Tendsto (fun k : ℕ ↦ C * ‖(⟨y, hy⟩ : R)‖ * r ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by dsimp [r]; linarith [gelfandRadius_nonneg T]) hr_lt).const_mul (C * ‖(⟨y, hy⟩ : R)‖)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hr_lim
  have htop := hΦ.ker_sup_range_sub_smul_eq_top CStarHopfAlgebra.haarState_mem_stateSpace
    (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
    (haarState_stochasticOperator_zhang hν) (norm_one : ‖(1 : ℂ)‖ = 1)
  have hx : x ∈ LinearMap.ker (Φ - (1 : ℂ) • LinearMap.id) ⊔ R := by
    rw [one_smul]; rw [one_smul] at htop; rw [htop]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, y, hy, rfl⟩
  rw [one_smul, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hu
  let P := hΦ.cesaroProjection CStarHopfAlgebra.haarState_mem_stateSpace
    (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
  have hPu : P u = u := (hΦ.cesaroProjection_eq_self_iff _ _).mpr hu
  have hPy : P y = 0 := by
    rcases hy with ⟨z, rfl⟩
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      hΦ.cesaroProjection_apply_map _ _ (haarState_stochasticOperator_zhang hν), sub_self]
  have hpow_u (k : ℕ) : (Φ ^ k) u = u := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, hu, ih]
  rw [map_add, hPu, hPy, add_zero]
  have hsum_tend := (htend_R y hy).const_add u
  rw [add_zero] at hsum_tend
  exact hsum_tend.congr fun k ↦ by change u + (Φ ^ k) y = (Φ ^ k) (u + y); rw [map_add, hpow_u]

/-- **Zhang's Convergence Theorem (explicit Cesàro limit form)**: if $\nu \in M_p(G)$ satisfies
$\nu(\eta) > 0$, then the convolution powers $(\nu^{\star k})_{k \ge 1}$ converge in
$M_p(G)$ to the idempotent Cesàro limit state `ν.cesaroLimitState hν`. -/
theorem tendsto_convPow_of_haarProjection_pos {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hpos : 0 < (ν (CStarHopfAlgebra.haarProjection A)).re) :
    Tendsto (fun k : ℕ ↦ ν.convPow (k + 1)) atTop (𝓝 (ν.cesaroLimitState hν)) := by
  rw [_root_.tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro a
  change Tendsto (fun i ↦ ν.convPow (i + 1) a) atTop (𝓝 (ν.cesaroLimitState hν a))
  let εCLM : A →L[ℂ] ℂ := (Coalgebra.counit (R := ℂ)).toContinuousLinearMap
  have htend := (εCLM.continuous.tendsto _).comp
    ((tendsto_stochasticOperator_pow_of_haarProjection_pos hν hpos a).comp
      (tendsto_add_atTop_nat 1))
  dsimp only [εCLM, Function.comp_apply] at htend
  simp only [LinearMap.coe_toContinuousLinearMap', stochasticOperator_eq_markovSlice] at htend
  rw [WeakDual.cesaroLimitState_apply]
  refine htend.congr fun k ↦ ?_
  change Coalgebra.counit (R := ℂ) (((CStarHopfAlgebra.markovSlice ν) ^ (k + 1)) a) =
    ν.convPow (k + 1) a
  rw [← CStarHopfAlgebra.markovSlice_convPow, CStarHopfAlgebra.counit_markovSlice]

/-- **Zhang's Convergence Theorem**: if $\nu \in M_p(G)$ satisfies $\nu(p_\varepsilon) =
\nu(\eta) > 0$, then the sequence of convolution powers $(\nu^{\star k})_{k \ge 1}$ converges in
$M_p(G)$ to an idempotent state $\varphi \in M_p(G)$. -/
theorem exists_tendsto_convPow_of_haarProjection_pos {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hpos : 0 < (ν (CStarHopfAlgebra.haarProjection A)).re) :
    ∃ φ ∈ TauCeti.stateSpace A, φ.IsIdempotentState ∧
      Tendsto (fun k : ℕ ↦ ν.convPow (k + 1)) atTop (𝓝 φ) :=
  ⟨ν.cesaroLimitState hν, WeakDual.cesaroLimitState_mem_stateSpace hν,
    WeakDual.isIdempotentState_cesaroLimitState hν, tendsto_convPow_of_haarProjection_pos hν hpos⟩

/-- Equivalent support-projection formulation of Zhang's Convergence Theorem for
$\nu(p_\varepsilon) > 0$. -/
theorem exists_tendsto_convPow_of_stateSupportProj_counitState_pos {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A)
    (hpos : 0 < (ν (stateSupportProj CStarHopfAlgebra.counitState_mem_stateSpace)).re) :
    ∃ φ ∈ TauCeti.stateSpace A, φ.IsIdempotentState ∧
      Tendsto (fun k : ℕ ↦ ν.convPow (k + 1)) atTop (𝓝 φ) := by
  rw [stateSupportProj_counitState] at hpos
  exact exists_tendsto_convPow_of_haarProjection_pos hν hpos

end ZhangConvergence

/-! ### Section 5.4: Plancherel Upper Bound and Baraquin's Ergodic Theorem -/

section BaraquinErgodic

variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- The $L^2$-norm squared $\|\varphi\|_2^2 := \|f_\varphi\|_{\mathcal{L}^2}^2 =
\int_G |f_\varphi|^2$ of a linear functional $\varphi$ on $F(G)$. -/
def l2NormSq (φ : WeakDual ℂ A) : ℝ :=
  (CStarHopfAlgebra.haarState A (star φ.rieszDensity * φ.rieszDensity)).re

/-- Definitional unfolding of `l2NormSq`. -/
theorem l2NormSq_def (φ : WeakDual ℂ A) :
    l2NormSq φ = (CStarHopfAlgebra.haarState A (star φ.rieszDensity * φ.rieszDensity)).re := by
  rfl

@[simp, grind =]
theorem l2NormSq_apply (φ : WeakDual ℂ A) :
    l2NormSq φ = (CStarHopfAlgebra.haarState A (star φ.rieszDensity * φ.rieszDensity)).re := by
  rfl

/-- Non-negativity $\|\varphi\|_2^2 \ge 0$ of the functional $L^2$-norm squared. -/
theorem l2NormSq_nonneg (φ : WeakDual ℂ A) : 0 ≤ l2NormSq φ := by
  rw [l2NormSq_apply]
  exact (Complex.nonneg_iff.mp
    (TauCeti.map_nonneg_of_mem_stateSpace CStarHopfAlgebra.haarState_mem_stateSpace
      (star_mul_self_nonneg φ.rieszDensity))).1

/-- Definiteness of `l2NormSq`: $\|\varphi\|_2^2 = 0$ if and only if $\varphi = 0$. -/
theorem l2NormSq_eq_zero_iff (φ : WeakDual ℂ A) : l2NormSq φ = 0 ↔ φ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hnonneg := TauCeti.map_nonneg_of_mem_stateSpace CStarHopfAlgebra.haarState_mem_stateSpace
    (star_mul_self_nonneg φ.rieszDensity)
  have him0 := (Complex.nonneg_iff.mp hnonneg).2
  have hstate0 : CStarHopfAlgebra.haarState A (star φ.rieszDensity * φ.rieszDensity) = 0 :=
    Complex.ext h0 him0.symm
  have hdens0 : φ.rieszDensity = 0 :=
    WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState φ.rieszDensity hstate0
  exact WeakDual.rieszDensity_eq_zero_iff.mp hdens0

/-- Identification of `l2NormSq φ` with the squared Hilbert-space norm of $f_\varphi$ in
`CStarAlgebra.FaithfulStateL2`. -/
theorem l2NormSq_eq_norm_sq_faithfulStateL2 (φ : WeakDual ℂ A) :
    l2NormSq φ =
      ‖CStarAlgebra.toFaithfulStateL2 (CStarHopfAlgebra.haarState A)
        CStarHopfAlgebra.haarState_mem_stateSpace
        (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
        φ.rieszDensity‖ ^ 2 := by
  let e := CStarAlgebra.toFaithfulStateL2 (CStarHopfAlgebra.haarState A)
    CStarHopfAlgebra.haarState_mem_stateSpace
    (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
  have hinner : CStarHopfAlgebra.haarState A (star φ.rieszDensity * φ.rieszDensity) =
      ⟪e φ.rieszDensity, e φ.rieszDensity⟫_ℂ := by
    dsimp only [e]
    rw [CStarAlgebra.inner_faithfulStateL2_eq, CStarAlgebra.ofFaithfulStateL2_toFaithfulStateL2]
  rw [l2NormSq_apply, hinner, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Plancherel $L^2$-expansion of $\nu^{\star k} - \pi$:
$\|\nu^{\star k} - \pi\|_2^2 = \sum_{\alpha \neq \tau} d_\alpha\,
\mathrm{Re}\,\mathrm{Tr}((\widehat{\nu}(\alpha)^k)^* \widehat{\nu}(\alpha)^k)$. -/
theorem l2NormSq_convPow_sub_haarState {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (k : ℕ) :
    l2NormSq (ν.convPow k - CStarHopfAlgebra.haarState A) =
      ∑ α ∈ Finset.univ.erase (CStarHopfAlgebra.trivialIrreducible A),
        (CStarHopfAlgebra.irrepDim α : ℝ) *
          (Matrix.trace (((ν.fourierTransform α) ^ k)ᴴ * (ν.fourierTransform α) ^ k)).re := by
  rw [l2NormSq_apply, WeakDual.rieszDensity_sub, WeakDual.rieszDensity_haarState,
    WeakDual.re_haarState_star_rieszDensity_convPow_sub_one hν k]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hconj : ((ν.fourierTransform α) ^ k)ᴴ = ((ν.fourierTransform α)ᴴ) ^ k := by
    rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, star_pow]
  rw [hconj]

/-- Diaconis--Shahshahani upper bound for the total-variation distance to random:
$\|\nu^{\star k} - \pi\|^2 \le \frac{1}{4}\sum_{\alpha \neq \tau} d_\alpha\,
\mathrm{Re}\,\mathrm{Tr}((\widehat{\nu}(\alpha)^k)^* \widehat{\nu}(\alpha)^k)$. -/
theorem distanceToRandom_sq_le_sum_fourierTransform {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (k : ℕ) :
    distanceToRandom ν k ^ 2 ≤
      (1 / 4 : ℝ) * ∑ α ∈ Finset.univ.erase (CStarHopfAlgebra.trivialIrreducible A),
        (CStarHopfAlgebra.irrepDim α : ℝ) *
          (Matrix.trace (((ν.fourierTransform α) ^ k)ᴴ * (ν.fourierTransform α) ^ k)).re := by
  rw [distanceToRandom_apply,
    WeakDual.projDist_eq_tvNorm_sub_of_mem_stateSpace (ν.convPow_mem_stateSpace hν k)
      CStarHopfAlgebra.haarState_mem_stateSpace]
  refine (WeakDual.tvNorm_convPow_sub_haarState_sq_le hν k).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hconj : ((ν.fourierTransform α) ^ k)ᴴ = ((ν.fourierTransform α)ᴴ) ^ k := by
    rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, star_pow]
  rw [hconj]

/-- Scalar Fourier transform of a central functional
$f_\varphi = \sum_\alpha f_\alpha \chi_\alpha$:
$\widehat{\varphi}(\alpha) = \frac{f_\alpha}{d_\alpha} I_{d_\alpha}$. -/
theorem fourierTransform_central_state {φ : WeakDual ℂ A}
    {f : CStarHopfAlgebra.Irreducible A → ℂ}
    (hf : φ.rieszDensity =
      ∑ α : CStarHopfAlgebra.Irreducible A, f α • CStarHopfAlgebra.irrepChar α)
    (α : CStarHopfAlgebra.Irreducible A) :
    φ.fourierTransform α = ((CStarHopfAlgebra.irrepDim α : ℂ)⁻¹ * f α) • 1 :=
  WeakDual.fourierTransform_of_rieszDensity_eq_sum_irrepChar hf α

/-- Scalar power identity for the Fourier transform of a central functional
$f_\varphi = \sum_\alpha f_\alpha \chi_\alpha$:
$((\widehat{\varphi}(\alpha)^*)^k)\widehat{\varphi}(\alpha)^k =
\frac{|f_\alpha|^{2k}}{d_\alpha^{2k}} I_{d_\alpha}$. -/
theorem conjTranspose_pow_mul_pow_fourierTransform_central_state {φ : WeakDual ℂ A}
    {f : CStarHopfAlgebra.Irreducible A → ℂ}
    (hf : φ.rieszDensity =
      ∑ α : CStarHopfAlgebra.Irreducible A, f α • CStarHopfAlgebra.irrepChar α)
    (α : CStarHopfAlgebra.Irreducible A) (k : ℕ) :
    ((φ.fourierTransform α)ᴴ) ^ k * (φ.fourierTransform α) ^ k =
      ((‖f α‖ ^ (2 * k) / (CStarHopfAlgebra.irrepDim α : ℝ) ^ (2 * k) : ℝ) : ℂ) • 1 := by
  let z : ℂ := (CStarHopfAlgebra.irrepDim α : ℂ)⁻¹ * f α
  have hft : φ.fourierTransform α = z • 1 := fourierTransform_central_state hf α
  have hnorm_z : ‖z‖ ^ (2 * k) =
      ‖f α‖ ^ (2 * k) / (CStarHopfAlgebra.irrepDim α : ℝ) ^ (2 * k) := by
    dsimp only [z]
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_comm, ← div_eq_mul_inv, div_pow]
  rw [hft, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_pow, one_pow, smul_pow,
    one_pow, smul_mul_smul_comm, mul_one, ← mul_pow, Complex.star_def, Complex.conj_mul',
    ← pow_mul, ← Complex.ofReal_pow, hnorm_z]

/-- Central-state $L^2$ identity: for a state $\nu \in M_p(G)$ with central density
$f_\nu = \sum_{\alpha \in \mathrm{Irr}(G)} f_\alpha \chi_\alpha$,
$\|\nu^{\star k} - \pi\|_2^2 = \sum_{\alpha \neq \tau} d_\alpha^2
(|f_\alpha| / d_\alpha)^{2k}$. -/
theorem l2NormSq_convPow_sub_haarState_of_central {ν : WeakDual ℂ A}
    {f : CStarHopfAlgebra.Irreducible A → ℂ} (hν : ν ∈ TauCeti.stateSpace A)
    (hf : ν.rieszDensity =
      ∑ α : CStarHopfAlgebra.Irreducible A, f α • CStarHopfAlgebra.irrepChar α)
    (k : ℕ) :
    l2NormSq (ν.convPow k - CStarHopfAlgebra.haarState A) =
      ∑ α ∈ Finset.univ.erase (CStarHopfAlgebra.trivialIrreducible A),
        (CStarHopfAlgebra.irrepDim α : ℝ) ^ 2 *
          (‖f α‖ / (CStarHopfAlgebra.irrepDim α : ℝ)) ^ (2 * k) := by
  rw [l2NormSq_apply, WeakDual.rieszDensity_sub, WeakDual.rieszDensity_haarState]
  exact WeakDual.re_haarState_star_rieszDensity_convPow_sub_one_of_central hν hf k

private lemma rieszDensity_eq_sum_irrepMatrix_apply (φ : WeakDual ℂ A) :
    φ.rieszDensity =
      ∑ α : CStarHopfAlgebra.Irreducible A,
        ∑ i : Fin (CStarHopfAlgebra.irrepDim α),
          ∑ j : Fin (CStarHopfAlgebra.irrepDim α),
            ((CStarHopfAlgebra.irrepDim α : ℂ) * φ (star (CStarHopfAlgebra.irrepMatrix α i j))) •
              CStarHopfAlgebra.irrepMatrix α i j := by
  conv_lhs => rw [CStarHopfAlgebra.eq_sum_irrepMatrix φ.rieszDensity]
  simp only [CStarHopfAlgebra.haarState_mul_rieszDensity]

private lemma tendsto_finset_sum_zero {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {g : ι → ℕ → E}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ s, g i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      simpa using (hg i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Norm equivalence on finite quantum groups: a random walk driven by $\nu$ is ergodic if and
only if $\|\nu^{\star k} - \pi\|_2^2 \to 0$ as $k \to \infty$. -/
theorem isErgodicWalk_iff_tendsto_l2NormSq_zero (ν : WeakDual ℂ A) :
    IsErgodicWalk ν ↔
      Tendsto (fun k : ℕ ↦ l2NormSq (ν.convPow (k + 1) - CStarHopfAlgebra.haarState A))
        atTop (𝓝 0) := by
  rw [isErgodicWalk_iff, _root_.tendsto_iff_forall_eval_tendsto_topDualPairing]
  let e := CStarAlgebra.toFaithfulStateL2 (CStarHopfAlgebra.haarState A)
    CStarHopfAlgebra.haarState_mem_stateSpace
    (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
  refine ⟨fun hlim ↦ ?_, fun hl2 a ↦ ?_⟩
  · have hdens_lim :
        Tendsto (fun k : ℕ ↦ (ν.convPow (k + 1) - CStarHopfAlgebra.haarState A).rieszDensity)
          atTop (𝓝 0) := by
      simp_rw [rieszDensity_eq_sum_irrepMatrix_apply]
      have hterm (α : CStarHopfAlgebra.Irreducible A) (i j : Fin (CStarHopfAlgebra.irrepDim α)) :
          Tendsto (fun k : ℕ ↦
            ((CStarHopfAlgebra.irrepDim α : ℂ) *
              (ν.convPow (k + 1) - CStarHopfAlgebra.haarState A)
                (star (CStarHopfAlgebra.irrepMatrix α i j))) •
              CStarHopfAlgebra.irrepMatrix α i j) atTop (𝓝 0) := by
        have heval : Tendsto (fun k : ℕ ↦
            (ν.convPow (k + 1) - CStarHopfAlgebra.haarState A)
              (star (CStarHopfAlgebra.irrepMatrix α i j))) atTop (𝓝 0) := by
          have hsub := (hlim (star (CStarHopfAlgebra.irrepMatrix α i j))).sub
            (tendsto_const_nhds (x := CStarHopfAlgebra.haarState A
              (star (CStarHopfAlgebra.irrepMatrix α i j))))
          rw [show ((topDualPairing ℂ A) (CStarHopfAlgebra.haarState A))
              (star (CStarHopfAlgebra.irrepMatrix α i j)) -
            CStarHopfAlgebra.haarState A (star (CStarHopfAlgebra.irrepMatrix α i j)) = 0 from
              sub_self _] at hsub
          exact hsub.congr fun _ ↦ rfl
        simpa using (heval.const_mul (CStarHopfAlgebra.irrepDim α : ℂ)).smul_const
          (CStarHopfAlgebra.irrepMatrix α i j)
      have hsum_j (α : CStarHopfAlgebra.Irreducible A) (i : Fin (CStarHopfAlgebra.irrepDim α)) :
          Tendsto (fun k : ℕ ↦ ∑ j : Fin (CStarHopfAlgebra.irrepDim α),
            ((CStarHopfAlgebra.irrepDim α : ℂ) *
              (ν.convPow (k + 1) - CStarHopfAlgebra.haarState A)
                (star (CStarHopfAlgebra.irrepMatrix α i j))) •
              CStarHopfAlgebra.irrepMatrix α i j) atTop (𝓝 0) :=
        tendsto_finset_sum_zero Finset.univ fun j _ ↦ hterm α i j
      have hsum_i (α : CStarHopfAlgebra.Irreducible A) :
          Tendsto (fun k : ℕ ↦ ∑ i : Fin (CStarHopfAlgebra.irrepDim α),
            ∑ j : Fin (CStarHopfAlgebra.irrepDim α),
              ((CStarHopfAlgebra.irrepDim α : ℂ) *
                (ν.convPow (k + 1) - CStarHopfAlgebra.haarState A)
                  (star (CStarHopfAlgebra.irrepMatrix α i j))) •
                CStarHopfAlgebra.irrepMatrix α i j) atTop (𝓝 0) :=
        tendsto_finset_sum_zero Finset.univ fun i _ ↦ hsum_j α i
      exact tendsto_finset_sum_zero Finset.univ fun α _ ↦ hsum_i α
    have he_lim :
        Tendsto (fun k : ℕ ↦ e ((ν.convPow (k + 1) - CStarHopfAlgebra.haarState A).rieszDensity))
          atTop (𝓝 0) := by
      have hcomp := ((e.toLinearMap.continuous_of_finiteDimensional).tendsto 0).comp hdens_lim
      change Tendsto
        (fun k : ℕ ↦ e ((ν.convPow (k + 1) - CStarHopfAlgebra.haarState A).rieszDensity))
        atTop (𝓝 (e 0)) at hcomp
      rwa [map_zero] at hcomp
    have hnorm_sq := (tendsto_zero_iff_norm_tendsto_zero.mp he_lim).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hnorm_sq
    exact hnorm_sq.congr fun k ↦ (l2NormSq_eq_norm_sq_faithfulStateL2 _).symm
  · have hnorm_sq : Tendsto (fun k : ℕ ↦
        ‖e ((ν.convPow (k + 1) - CStarHopfAlgebra.haarState A).rieszDensity)‖ ^ 2)
        atTop (𝓝 0) :=
      hl2.congr fun k ↦ l2NormSq_eq_norm_sq_faithfulStateL2 _
    have hnorm_lim : Tendsto (fun k : ℕ ↦
        ‖e ((ν.convPow (k + 1) - CStarHopfAlgebra.haarState A).rieszDensity)‖)
        atTop (𝓝 0) := by
      have hsqrt := (Filter.Tendsto.sqrt hnorm_sq)
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    have he_lim :
        Tendsto (fun k : ℕ ↦ e ((ν.convPow (k + 1) - CStarHopfAlgebra.haarState A).rieszDensity))
          atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
    have hdens_lim :
        Tendsto (fun k : ℕ ↦ (ν.convPow (k + 1) - CStarHopfAlgebra.haarState A).rieszDensity)
          atTop (𝓝 0) := by
      have hsymm := ((e.symm.toLinearMap.continuous_of_finiteDimensional).tendsto 0).comp he_lim
      change Tendsto
        (fun k : ℕ ↦ e.symm (e ((ν.convPow (k + 1) - CStarHopfAlgebra.haarState A).rieszDensity)))
        atTop (𝓝 (e.symm 0)) at hsymm
      rw [map_zero] at hsymm
      exact hsymm.congr fun k ↦ LinearEquiv.symm_apply_apply e _
    let L : A →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ CStarHopfAlgebra.haarState A (a * f)
        map_add' := fun x y ↦ by rw [mul_add, map_add]
        map_smul' := fun c x ↦ by rw [mul_smul_comm, map_smul]; rfl }
    have hL_lim := ((L.continuous_of_finiteDimensional).tendsto 0).comp hdens_lim
    rw [map_zero] at hL_lim
    have hdiff : Tendsto (fun k : ℕ ↦
        ν.convPow (k + 1) a - CStarHopfAlgebra.haarState A a) atTop (𝓝 0) := by
      refine hL_lim.congr fun k ↦ ?_
      change CStarHopfAlgebra.haarState A
        (a * (ν.convPow (k + 1) - CStarHopfAlgebra.haarState A).rieszDensity) = _
      rw [CStarHopfAlgebra.haarState_mul_rieszDensity]
      rfl
    have hgoal := hdiff.add (tendsto_const_nhds (x := CStarHopfAlgebra.haarState A a))
    rw [zero_add] at hgoal
    exact hgoal.congr fun k ↦ sub_add_cancel _ _

/-- **Baraquin's Ergodic Theorem**: if a random walk on $G$ given by $\nu \in M_p(G)$ has
central Riesz density $f_\nu = \sum_{\alpha \in \mathrm{Irr}(G)} f_\alpha \chi_\alpha$, then
the walk is ergodic if and only if $|f_\alpha| < d_\alpha$ for every non-trivial irreducible
representation $\alpha \neq \tau$. -/
theorem baraquin_ergodic_theorem {ν : WeakDual ℂ A}
    {f : CStarHopfAlgebra.Irreducible A → ℂ} (hν : ν ∈ TauCeti.stateSpace A)
    (hf : ν.rieszDensity =
      ∑ α : CStarHopfAlgebra.Irreducible A, f α • CStarHopfAlgebra.irrepChar α) :
    IsErgodicWalk ν ↔
      ∀ α : CStarHopfAlgebra.Irreducible A, α ≠ CStarHopfAlgebra.trivialIrreducible A →
        ‖f α‖ < (CStarHopfAlgebra.irrepDim α : ℝ) := by
  rw [isErgodicWalk_iff_tendsto_l2NormSq_zero]
  simp_rw [l2NormSq_convPow_sub_haarState_of_central hν hf]
  let S : Finset (CStarHopfAlgebra.Irreducible A) :=
    Finset.univ.erase (CStarHopfAlgebra.trivialIrreducible A)
  refine ⟨fun hlim α hα ↦ ?_, fun hlt ↦ tendsto_finset_sum_zero S fun α hα ↦ ?_⟩
  · have hαS : α ∈ S := Finset.mem_erase.mpr ⟨hα, Finset.mem_univ α⟩
    have hterm_lim : Tendsto (fun k : ℕ ↦
        (CStarHopfAlgebra.irrepDim α : ℝ) ^ 2 *
          (‖f α‖ / (CStarHopfAlgebra.irrepDim α : ℝ)) ^ (2 * (k + 1))) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) hlim
      exact Finset.single_le_sum
        (f := fun β : CStarHopfAlgebra.Irreducible A ↦
          (CStarHopfAlgebra.irrepDim β : ℝ) ^ 2 *
            (‖f β‖ / (CStarHopfAlgebra.irrepDim β : ℝ)) ^ (2 * (k + 1)))
        (fun β _ ↦ by positivity) hαS
    have hd_pos : (0 : ℝ) < (CStarHopfAlgebra.irrepDim α : ℝ) :=
      Nat.cast_pos.mpr (CStarHopfAlgebra.irrepDim_pos α)
    have hpow_lim : Tendsto (fun k : ℕ ↦
        (‖f α‖ / (CStarHopfAlgebra.irrepDim α : ℝ)) ^ (2 * (k + 1))) atTop (𝓝 0) := by
      have hdiv := hterm_lim.const_mul ((CStarHopfAlgebra.irrepDim α : ℝ) ^ 2)⁻¹
      rw [mul_zero] at hdiv
      refine hdiv.congr fun k ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hd_pos.ne'), one_mul]
    rw [← div_lt_one hd_pos]
    by_contra hge
    push Not at hge
    have hge1 : ∀ k : ℕ, 1 ≤ (‖f α‖ / (CStarHopfAlgebra.irrepDim α : ℝ)) ^ (2 * (k + 1)) :=
      fun k ↦ one_le_pow₀ hge
    have h1_le_0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hpow_lim (Eventually.of_forall hge1)
    linarith
  · have hα : α ≠ CStarHopfAlgebra.trivialIrreducible A := Finset.ne_of_mem_erase hα
    have hd_pos : (0 : ℝ) < (CStarHopfAlgebra.irrepDim α : ℝ) :=
      Nat.cast_pos.mpr (CStarHopfAlgebra.irrepDim_pos α)
    have hq_nonneg : 0 ≤ ‖f α‖ / (CStarHopfAlgebra.irrepDim α : ℝ) := by positivity
    have hq_lt : ‖f α‖ / (CStarHopfAlgebra.irrepDim α : ℝ) < 1 :=
      (div_lt_one hd_pos).mpr (hlt α hα)
    have hsq_nonneg : 0 ≤ (‖f α‖ / (CStarHopfAlgebra.irrepDim α : ℝ)) ^ 2 := sq_nonneg _
    have hsq_lt : (‖f α‖ / (CStarHopfAlgebra.irrepDim α : ℝ)) ^ 2 < 1 :=
      pow_lt_one₀ hq_nonneg hq_lt (by decide : 2 ≠ 0)
    have hpow_lim : Tendsto (fun k : ℕ ↦
        (‖f α‖ / (CStarHopfAlgebra.irrepDim α : ℝ)) ^ (2 * (k + 1))) atTop (𝓝 0) := by
      have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hsq_nonneg hsq_lt).comp
        (tendsto_add_atTop_nat 1))
      refine h1.congr fun k ↦ ?_
      simp [Function.comp_apply, pow_mul]
    simpa using hpow_lim.const_mul ((CStarHopfAlgebra.irrepDim α : ℝ) ^ 2)

/-- Coordinate-free formulation of Baraquin's Ergodic Theorem on the central character
subalgebra `CStarHopfAlgebra.centralAlgebra A`. -/
theorem baraquin_ergodic_theorem_centralAlgebra {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A)
    (hmem : ν.rieszDensity ∈ CStarHopfAlgebra.centralAlgebra A) :
    IsErgodicWalk ν ↔
      ∀ α : CStarHopfAlgebra.Irreducible A, α ≠ CStarHopfAlgebra.trivialIrreducible A →
        ‖(CStarHopfAlgebra.irrepCharBasis A).repr ⟨ν.rieszDensity, hmem⟩ α‖ <
          (CStarHopfAlgebra.irrepDim α : ℝ) := by
  have hf : ν.rieszDensity = ∑ α : CStarHopfAlgebra.Irreducible A,
      (CStarHopfAlgebra.irrepCharBasis A).repr ⟨ν.rieszDensity, hmem⟩ α •
        CStarHopfAlgebra.irrepChar α := by
    have hsum := congrArg Subtype.val
      ((CStarHopfAlgebra.irrepCharBasis A).sum_repr ⟨ν.rieszDensity, hmem⟩).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul,
      CStarHopfAlgebra.coe_irrepCharBasis_apply] using hsum
  exact baraquin_ergodic_theorem hν hf

/-- Character expansion $f_\varepsilon = \sum_{\alpha \in \mathrm{Irr}(G)} d_\alpha \chi_\alpha$
of the counit state $\varepsilon$ on every finite quantum group. -/
theorem rieszDensity_counitState_eq_sum_irrepChar :
    (CStarHopfAlgebra.counitState A).rieszDensity =
      ∑ α : CStarHopfAlgebra.Irreducible A,
        (CStarHopfAlgebra.irrepDim α : ℂ) • CStarHopfAlgebra.irrepChar α := by
  rw [WeakDual.rieszDensity_counitState]
  conv_lhs =>
    rw [CStarHopfAlgebra.eq_sum_irrepMatrix
      ((CStarHopfAlgebra.haarState A (CStarHopfAlgebra.haarProjection A))⁻¹ •
        CStarHopfAlgebra.haarProjection A)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [CStarHopfAlgebra.irrepChar_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [CStarHopfAlgebra.haarState_mul_inv_haarState_smul_haarProjection,
      ← CStarHopfAlgebra.antipode_irrepMatrix α i i]
    simp [CStarHopfAlgebra.counit_irrepMatrix]
  · intro j _ hji
    rw [CStarHopfAlgebra.haarState_mul_inv_haarState_smul_haarProjection,
      ← CStarHopfAlgebra.antipode_irrepMatrix α j i]
    simp [CStarHopfAlgebra.counit_irrepMatrix, hji.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- The Riesz density of the counit state $\varepsilon$ belongs to
`CStarHopfAlgebra.centralAlgebra A`. -/
theorem counitState_rieszDensity_mem_centralAlgebra :
    (CStarHopfAlgebra.counitState A).rieszDensity ∈ CStarHopfAlgebra.centralAlgebra A := by
  rw [rieszDensity_counitState_eq_sum_irrepChar]
  exact Submodule.sum_mem _ fun α _ ↦
    Submodule.smul_mem _ _ (CStarHopfAlgebra.irrepChar_mem_centralAlgebra α)

end BaraquinErgodic

/-! ### Concrete Non-Commutative Witness on $\mathbb{C}[S_3]$ -/

section PermThreeWitness

/-- The convex combination $\nu = \frac{1}{2}\varepsilon + \frac{1}{2}\pi$ on the non-commutative
group algebra $\mathbb{C}[S_3]$. -/
def permThreeHalfCounitHalfHaarState : WeakDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  (1 / 2 : ℝ) • CStarHopfAlgebra.counitState (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) +
    (1 / 2 : ℝ) • CStarHopfAlgebra.haarState (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))

/-- Definitional unfolding of `permThreeHalfCounitHalfHaarState`. -/
theorem permThreeHalfCounitHalfHaarState_def :
    permThreeHalfCounitHalfHaarState =
      (1 / 2 : ℝ) • CStarHopfAlgebra.counitState (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) +
        (1 / 2 : ℝ) • CStarHopfAlgebra.haarState (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) := by
  rfl

@[simp, grind =]
theorem permThreeHalfCounitHalfHaarState_apply (a : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :
    permThreeHalfCounitHalfHaarState a =
      (1 / 2 : ℝ) • CStarHopfAlgebra.counitState (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) a +
        (1 / 2 : ℝ) • CStarHopfAlgebra.haarState (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) a := by
  rfl

/-- Concrete non-commutative instantiation on $\mathbb{C}[S_3]$: $\mathbb{C}[S_3]$ is
non-commutative, $\nu = \frac{1}{2}\varepsilon + \frac{1}{2}\pi$ is a central state satisfying
$\nu(\eta) > 0$ and Baraquin's ergodicity criterion ($|f_\alpha| = \frac{1}{2}d_\alpha <
d_\alpha$ for $\alpha \neq \tau$), while the central state $\varepsilon$ has $|f_\alpha| =
d_\alpha$ and is non-ergodic. -/
theorem permThreeHalfCounitHalfHaarState_witness :
    let A := MonoidAlgebra ℂ (Equiv.Perm (Fin 3))
    (∃ a b : A, a * b ≠ b * a) ∧
      permThreeHalfCounitHalfHaarState ∈ TauCeti.stateSpace A ∧
      0 < (permThreeHalfCounitHalfHaarState (CStarHopfAlgebra.haarProjection A)).re ∧
      permThreeHalfCounitHalfHaarState.rieszDensity ∈ CStarHopfAlgebra.centralAlgebra A ∧
      IsErgodicWalk permThreeHalfCounitHalfHaarState ∧
      (CStarHopfAlgebra.counitState A).rieszDensity ∈ CStarHopfAlgebra.centralAlgebra A ∧
      ¬ IsErgodicWalk (CStarHopfAlgebra.counitState A) := by
  intro A
  have hnoncomm : ∃ a b : A, a * b ≠ b * a := by
    refine ⟨MonoidAlgebra.single (Equiv.swap 0 1) 1,
      MonoidAlgebra.single (Equiv.swap 1 2) 1, fun hcomm ↦ ?_⟩
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single] at hcomm
    have hcoeff := congrArg
      (fun x : A ↦ x.coeff (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)) hcomm
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_mul] at hcoeff
    by_cases heq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
        Equiv.swap 1 2 * Equiv.swap 0 1
    · have h0 := DFunLike.congr_fun heq 0
      revert h0
      decide
    · rw [Finsupp.single_eq_of_ne heq] at hcoeff
      exact one_ne_zero hcoeff
  have hmem : permThreeHalfCounitHalfHaarState ∈ TauCeti.stateSpace A := by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · change (0 : ℂ) ≤ (1 / 2 : ℝ) • CStarHopfAlgebra.counitState A a +
        (1 / 2 : ℝ) • CStarHopfAlgebra.haarState A a
      rw [Complex.real_smul, Complex.real_smul]
      have hhalf : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by rw [Complex.zero_le_real]; norm_num
      exact add_nonneg
        (mul_nonneg hhalf
          (TauCeti.map_nonneg_of_mem_stateSpace CStarHopfAlgebra.counitState_mem_stateSpace ha))
        (mul_nonneg hhalf
          (TauCeti.map_nonneg_of_mem_stateSpace CStarHopfAlgebra.haarState_mem_stateSpace ha))
    · change (1 / 2 : ℝ) • CStarHopfAlgebra.counitState A 1 +
        (1 / 2 : ℝ) • CStarHopfAlgebra.haarState A 1 = 1
      rw [TauCeti.map_one_of_mem_stateSpace CStarHopfAlgebra.counitState_mem_stateSpace,
        TauCeti.map_one_of_mem_stateSpace CStarHopfAlgebra.haarState_mem_stateSpace,
        Complex.real_smul]
      norm_num
  have hη_pos :
      0 < (permThreeHalfCounitHalfHaarState (CStarHopfAlgebra.haarProjection A)).re := by
    change 0 < ((1 / 2 : ℝ) • CStarHopfAlgebra.counitState A (CStarHopfAlgebra.haarProjection A) +
      (1 / 2 : ℝ) • CStarHopfAlgebra.haarState A (CStarHopfAlgebra.haarProjection A)).re
    rw [CStarHopfAlgebra.counitState_apply, CStarHopfAlgebra.counit_haarProjection,
      Complex.real_smul, Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    linarith [CStarHopfAlgebra.haarState_haarProjection_re_pos (A := A)]
  let f : CStarHopfAlgebra.Irreducible A → ℂ := fun α ↦
    ((1 / 2 : ℝ) : ℂ) * (CStarHopfAlgebra.irrepDim α : ℂ) +
      if α = CStarHopfAlgebra.trivialIrreducible A then ((1 / 2 : ℝ) : ℂ) else 0
  have hf_eq : permThreeHalfCounitHalfHaarState.rieszDensity =
      ∑ α : CStarHopfAlgebra.Irreducible A, f α • CStarHopfAlgebra.irrepChar α := by
    have hdef : permThreeHalfCounitHalfHaarState =
        ((1 / 2 : ℝ) : ℂ) • CStarHopfAlgebra.counitState A +
          ((1 / 2 : ℝ) : ℂ) • CStarHopfAlgebra.haarState A :=
      DFunLike.ext _ _ fun _ ↦ rfl
    rw [hdef, WeakDual.rieszDensity_add, WeakDual.rieszDensity_smul, WeakDual.rieszDensity_smul,
      rieszDensity_counitState_eq_sum_irrepChar, WeakDual.rieszDensity_haarState,
      ← CStarHopfAlgebra.irrepChar_trivialIrreducible (A := A), Finset.smul_sum]
    simp only [f, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_smul]
    rfl
  have hcentral : permThreeHalfCounitHalfHaarState.rieszDensity ∈
      CStarHopfAlgebra.centralAlgebra A := by
    rw [hf_eq]
    exact Submodule.sum_mem _ fun α _ ↦
      Submodule.smul_mem _ _ (CStarHopfAlgebra.irrepChar_mem_centralAlgebra α)
  have herg : IsErgodicWalk permThreeHalfCounitHalfHaarState := by
    rw [baraquin_ergodic_theorem hmem hf_eq]
    intro α hα
    have hd_pos : (0 : ℝ) < (CStarHopfAlgebra.irrepDim α : ℝ) :=
      Nat.cast_pos.mpr (CStarHopfAlgebra.irrepDim_pos α)
    simp only [f, hα, ↓reduceIte, add_zero, norm_mul, Complex.norm_real, Complex.norm_natCast]
    norm_num
    linarith
  have hnot_erg : ¬ IsErgodicWalk (CStarHopfAlgebra.counitState A) := by
    rw [baraquin_ergodic_theorem CStarHopfAlgebra.counitState_mem_stateSpace
      rieszDensity_counitState_eq_sum_irrepChar]
    push Not
    have hfin : 1 < Module.finrank ℂ A := by
      let v : Bool → A := fun b ↦
        MonoidAlgebra.single (if b then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 0 1) 1
      have hli : LinearIndependent ℂ v := by
        rw [Fintype.linearIndependent_iff]
        intro c hc b
        have hne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
        cases b
        · have h0 := congrArg
            (MonoidAlgebra.posDefFunctional (Pi.single (Equiv.swap (0 : Fin 3) 1) 1)) hc
          simpa [v, Bool.univ_eq, MonoidAlgebra.posDefFunctional_single, hne] using h0
        · have h1 := congrArg
            (MonoidAlgebra.posDefFunctional (Pi.single (1 : Equiv.Perm (Fin 3)) 1)) hc
          simpa [v, Bool.univ_eq, MonoidAlgebra.posDefFunctional_single, hne.symm] using h1
      have hcard : 2 ≤ Module.finrank ℂ A := by simpa using hli.fintype_card_le_finrank
      omega
    obtain ⟨α, hα⟩ := CStarHopfAlgebra.exists_irreducible_ne_trivialIrreducible hfin
    exact ⟨α, hα, by simp⟩
  exact ⟨hnoncomm, hmem, hη_pos, hcentral, herg, counitState_rieszDensity_mem_centralAlgebra,
    hnot_erg⟩

end PermThreeWitness

end Papers.arxiv_2004_01234
