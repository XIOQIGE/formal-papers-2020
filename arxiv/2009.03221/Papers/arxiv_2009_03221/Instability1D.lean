module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Russell, Louis F. Rossi,
   "Analysis and Simulation of a Novel Run-and-Tumble Model with Autochemotaxis",
   arXiv:2009.03221 (v2), https://arxiv.org/abs/2009.03221. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2009_03221.Stability1D
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Autochemotactic Instability, Critical-Point Curvature, and Maximizer Repair

This module formalizes the one-dimensional linear instability criterion for constant steady states
of the run-and-tumble autochemotaxis model, the sharp Routh–Hurwitz stability converse, the
implicit-function second-derivative classification of the spectral abscissa $R(k)$ at $k = 0$, the
repaired existence theorem for a positive most-unstable wavenumber $k_u > 0$, and a concrete
smooth-carrier counterexample to the unamended curvature formula under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_03221.exists_pos_real_root_charPoly1D_of_lt`,
  `Papers.arxiv_2009_03221.maxRealRoot1D_pos_of_lt`: positive real characteristic root and
  $R(k) > 0$ whenever $0 < d_1 k^2 < d_3 + \overline{c} d_2 / \delta$.
- `Papers.arxiv_2009_03221.exists_domain_fourier_unstable_of_gt_threshold`,
  `Papers.arxiv_2009_03221.prop2_exists_domain_fourier_unstable`,
  `Papers.arxiv_2009_03221.prop2_exists_domain_linearized_pde_unstable`: existence of a spatial
  period $\ell > 0$ admitting both unstable Fourier eigenvalues and an explicit smooth,
  spatially non-constant, $\ell$-periodic, exponentially growing classical plane-wave solution of
  `IsLinearizedSol1D`.
- `Papers.arxiv_2009_03221.maxRealRoot1D_neg_of_le_threshold`: sharp Routh–Hurwitz converse
  showing $R(k) < 0$ for every $k \neq 0$ when $d_3 \le -\overline{c} d_2 / \delta$.
- `Papers.arxiv_2009_03221.contDiffAt_and_second_deriv_maxRealRoot1D_of_pos`,
  `Papers.arxiv_2009_03221.contDiffAt_and_second_deriv_maxRealRoot1D_of_neg`: smooth local root
  branch coincidence via `ContDiffAt.implicitFunction`, $R'(0) = 0$, and exact formulas for
  $R''(0)$ when $d_3 > 0$ and when $d_3 < 0$.
- `Papers.arxiv_2009_03221.prop2_repaired_most_unstable_wavenumber`: sharp repaired parameter
  window guaranteeing a positive maximizer $k_u > 0$ of $R$ on $[0, \infty)$ with
  $R(k_u) > R(0) \ge 0$.
- `Papers.arxiv_2009_03221.prop2_second_deriv_and_maximizer_counterexample`: genuine steady-state
  counterexample satisfying Eq. (19) with $R''(0) = -1 < 0$, $R(k) < R(0)$ for all $k > 0$, and
  no positive maximizer $k_u > 0$ on $(0, \infty)$.

## Source correspondence

- `ARXIV_MS.tex` (`arXiv:2009.03221v2`), Section 4.1: Eq. (18), Proposition 2, and Eq. (19).
- `ARXIV_MS.tex` (`arXiv:2009.03221v2`), Appendix B.2: Eqs. (45)–(51).

## Formalization notes

In `ARXIV_MS.tex` (`arXiv:2009.03221v2`), Appendix B.2, Eq. (48) writes an extraneous overall minus
sign (dropped in Eqs. (49)–(51)) and omits the linear term $-(d_1 + 1)\lambda$ from Eq. (47) when
differentiating Eq. (46) at $k = 0$: the exact numerator over $3\lambda^2 + 2\lambda(1 - d_3) - d_3$
is $2(d_3 + \overline{c} d_2 / \delta - d_1 \lambda^2 - (d_1 + 1)\lambda)$. For $d_3 > 0$
($\lambda = d_3$), Eq. (49) consequently states
$R''(0) = 2(d_3 + \overline{c} d_2 / \delta - d_1 d_3^2) / (d_3^2 + d_3)$ instead of the true
value $R''(0) = 2(\overline{c} d_2 / \delta - d_1 d_3^2 - d_1 d_3) / (d_3^2 + d_3)$, shifting the
positive-curvature upper threshold from $(1 + \sqrt{1 + 4 \overline{c} d_1 d_2 / \delta})/(2 d_1)$
to $(-1 + \sqrt{1 + 4 \overline{c} d_2 / (d_1 \delta)}) / 2$. While the verbatim instability claim
of Proposition 2 (`prop2_exists_domain_linearized_pde_unstable`) remains valid because the lower
bound $d_3 > -\overline{c} d_2 / \delta$ alone yields positive real roots for small $k > 0$,
`prop2_second_deriv_and_maximizer_counterexample` exhibits smooth parameters inside Eq. (19) where
$R''(0) = -1 < 0$ and $\arg\max_{k > 0} R(k)$ fails to exist; see `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2009_03221

open Filter Polynomial Topology
open scoped ContDiff

/-! ### Positive Real Roots, Plane-Wave PDE Instability, and Routh–Hurwitz Converse -/

/-- Whenever $d_1 > 0$, $k > 0$, and $d_1 k^2 < d_3 + \overline{c} d_2 / \delta$, the cubic
`charPoly1D` admits a strictly positive real root. -/
theorem exists_pos_real_root_charPoly1D_of_lt {d₁ d₂ d₃ cBar δ k : ℝ}
    (hd₁ : 0 < d₁) (hk : 0 < k) (hk_lt : d₁ * k ^ 2 < d₃ + cBar * d₂ / δ) :
    ∃ lam > 0, (charPoly1D d₁ d₂ d₃ cBar δ k).eval lam = 0 := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hd1k2 : 0 < d₁ * k ^ 2 := mul_pos hd₁ hk2
  have heval0 : (charPoly1D d₁ d₂ d₃ cBar δ k).eval 0 < 0 := by
    rw [eval_charPoly1D]; nlinarith
  let L : ℝ := |d₃| + |cBar * d₂ / δ| + 1
  have hL_pos : 0 < L := by positivity
  have hevalL : 0 < (charPoly1D d₁ d₂ d₃ cBar δ k).eval L := by
    rw [eval_charPoly1D_factored]
    have h1 : |cBar * d₂ / δ| + 1 < L + d₁ * k ^ 2 - d₃ := by
      dsimp [L]; linarith [le_abs_self d₃]
    have h2 : k ^ 2 < L ^ 2 + L + k ^ 2 := by nlinarith [sq_pos_of_pos hL_pos]
    have hmul : (|cBar * d₂ / δ| + 1) * k ^ 2 <
        (L + d₁ * k ^ 2 - d₃) * (L ^ 2 + L + k ^ 2) :=
      mul_lt_mul h1 h2.le hk2 (by linarith [abs_nonneg (cBar * d₂ / δ)])
    nlinarith [le_abs_self (cBar * d₂ / δ)]
  obtain ⟨lam, ⟨hlam_nonneg, _⟩, hlam_root⟩ := intermediate_value_Icc hL_pos.le
    (charPoly1D d₁ d₂ d₃ cBar δ k).continuous.continuousOn ⟨heval0.le, hevalL.le⟩
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    exact heval0.ne hlam_root
  exact ⟨lam, lt_of_le_of_ne hlam_nonneg hlam_ne.symm, hlam_root⟩

/-- Whenever $d_1 > 0$, $k > 0$, and $d_1 k^2 < d_3 + \overline{c} d_2 / \delta$, the spectral
abscissa $R(k)$ is strictly positive. -/
theorem maxRealRoot1D_pos_of_lt {d₁ d₂ d₃ cBar δ k : ℝ}
    (hd₁ : 0 < d₁) (hk : 0 < k) (hk_lt : d₁ * k ^ 2 < d₃ + cBar * d₂ / δ) :
    0 < maxRealRoot1D d₁ d₂ d₃ cBar δ k := by
  obtain ⟨lam, hlam_pos, hlam_eval⟩ := exists_pos_real_root_charPoly1D_of_lt hd₁ hk hk_lt
  exact lt_of_lt_of_le hlam_pos (real_root_le_maxRealRoot1D hlam_eval)

/-- Sharp lower-threshold Fourier instability: whenever $d_1 > 0$ and
$d_3 > -\overline{c} d_2 / \delta$, there exists a domain length $\ell > 0$ with
$R(2\pi / \ell) > 0$. -/
theorem exists_domain_fourier_unstable_of_gt_threshold {d₁ d₂ d₃ cBar δ : ℝ}
    (hd₁ : 0 < d₁) (hd₃_lb : -(cBar * d₂ / δ) < d₃) :
    ∃ ℓ > 0, 0 < maxRealRoot1D d₁ d₂ d₃ cBar δ (2 * Real.pi / ℓ) := by
  have hη : 0 < d₃ + cBar * d₂ / δ := by linarith
  let k : ℝ := Real.sqrt ((d₃ + cBar * d₂ / δ) / (2 * d₁))
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (div_pos hη (by positivity))
  have hk_sq : k ^ 2 = (d₃ + cBar * d₂ / δ) / (2 * d₁) :=
    Real.sq_sqrt (div_pos hη (by positivity)).le
  have hk_lt : d₁ * k ^ 2 < d₃ + cBar * d₂ / δ := by
    rw [hk_sq]
    have hsimp : d₁ * ((d₃ + cBar * d₂ / δ) / (2 * d₁)) = (d₃ + cBar * d₂ / δ) / 2 := by
      field_simp [hd₁.ne']
    linarith
  let ℓ : ℝ := 2 * Real.pi / k
  have hℓ_pos : 0 < ℓ := div_pos Real.two_pi_pos hk_pos
  have hk_eq : 2 * Real.pi / ℓ = k := by
    dsimp [ℓ]; field_simp [hk_pos.ne', Real.two_pi_pos.ne']
  exact ⟨ℓ, hℓ_pos, hk_eq.symm ▸ maxRealRoot1D_pos_of_lt hd₁ hk_pos hk_lt⟩

/-- Fourier-mode instability of a constant 1D steady state: whenever $d_1 > 0$, $\delta > 0$, and
the linearized net chemical rate $d_3 = 2 \overline{\psi} f'(\overline{c}) - d_2$ exceeds
$-\overline{c} d_2 / \delta$ (in particular under the two-sided window of Eq. (19)),
there exists a domain length $\ell > 0$ at which $R(2\pi / \ell) > 0$ and `stabilityMatrix1D` has
a strictly unstable eigenvalue. -/
theorem prop2_exists_domain_fourier_unstable {d₁ d₂ cBar ψBar δ : ℝ} {f : ℝ → ℝ}
    (hd₁ : 0 < d₁) (hδ : 0 < δ)
    (hst : IsConstSteadyState1D d₂ f cBar ψBar)
    (hd₃_lb : -(cBar * d₂ / δ) < linearizedChemRate (2 * ψBar) d₂ f cBar) :
    ∃ ℓ > 0,
      0 < maxRealRoot1D d₁ d₂ (linearizedChemRate (2 * ψBar) d₂ f cBar) cBar δ
          (2 * Real.pi / ℓ) ∧
        ∃ z : ℂ,
          (stabilityMatrix1D d₁ (linearizedChemRate (2 * ψBar) d₂ f cBar) (f cBar) ψBar δ
            (2 * Real.pi / ℓ)).charpoly.eval z = 0 ∧ 0 < z.re := by
  obtain ⟨ℓ, hℓ_pos, hR_pos⟩ :=
    exists_domain_fourier_unstable_of_gt_threshold hd₁ hd₃_lb
  obtain ⟨z, hz_aeval, hz_re⟩ := exists_root_re_eq_maxRealRoot1D d₁ d₂
    (linearizedChemRate (2 * ψBar) d₂ f cBar) cBar δ (2 * Real.pi / ℓ)
  refine ⟨ℓ, hℓ_pos, hR_pos, z, ?_, hz_re.symm ▸ hR_pos⟩
  rw [charpoly_stabilityMatrix1D hδ.ne' hst, eval_map_algebraMap]
  exact hz_aeval

private noncomputable def planeWave1D (lam k α β₁ x t : ℝ) : ℝ :=
  Real.exp (lam * t) * (α * Real.cos (k * x) + β₁ * Real.sin (k * x))

private theorem contDiff_uncurry_planeWave1D (lam k α β₁ : ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (Function.uncurry (planeWave1D lam k α β₁)) := by
  have h : Function.uncurry (planeWave1D lam k α β₁) =
      fun p : ℝ × ℝ ↦ Real.exp (lam * p.2) * (α * Real.cos (k * p.1) + β₁ * Real.sin (k * p.1)) :=
    rfl
  rw [h]; fun_prop

private theorem partialT1D_planeWave1D (lam k α β₁ x t : ℝ) :
    partialT1D (planeWave1D lam k α β₁) x t =
      lam * Real.exp (lam * t) * (α * Real.cos (k * x) + β₁ * Real.sin (k * x)) := by
  rw [partialT1D_apply]
  have hd : HasDerivAt (fun s : ℝ ↦ planeWave1D lam k α β₁ x s)
      (lam * Real.exp (lam * t) * (α * Real.cos (k * x) + β₁ * Real.sin (k * x))) t := by
    dsimp [planeWave1D]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t :=
      Real.hasDerivAt_exp (lam * t) |>.comp t ((hasDerivAt_id t).const_mul lam) |>.congr_deriv
        (by ring)
    simpa only [mul_assoc, mul_left_comm lam] using
      hexp.mul_const (α * Real.cos (k * x) + β₁ * Real.sin (k * x))
  exact hd.deriv

private theorem partialX1D_planeWave1D (lam k α β₁ x t : ℝ) :
    partialX1D (planeWave1D lam k α β₁) x t =
      Real.exp (lam * t) * (-α * k * Real.sin (k * x) + β₁ * k * Real.cos (k * x)) := by
  rw [partialX1D_apply]
  have hd : HasDerivAt (fun y : ℝ ↦ planeWave1D lam k α β₁ y t)
      (Real.exp (lam * t) * (-α * k * Real.sin (k * x) + β₁ * k * Real.cos (k * x))) x := by
    dsimp [planeWave1D]
    have hcos : HasDerivAt (fun y : ℝ ↦ α * Real.cos (k * y)) (-α * k * Real.sin (k * x)) x := by
      have hc := (Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)
      convert hc.const_mul α using 1 <;> [rfl; ring]
    have hsin : HasDerivAt (fun y : ℝ ↦ β₁ * Real.sin (k * y)) (β₁ * k * Real.cos (k * x)) x := by
      have hs := (Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)
      convert hs.const_mul β₁ using 1 <;> [rfl; ring]
    exact (hcos.add hsin).const_mul (Real.exp (lam * t))
  exact hd.deriv

private theorem partialXX1D_planeWave1D (lam k α β₁ x t : ℝ) :
    partialXX1D (planeWave1D lam k α β₁) x t =
      -k ^ 2 * Real.exp (lam * t) * (α * Real.cos (k * x) + β₁ * Real.sin (k * x)) := by
  simp only [partialXX1D_def]
  have hfun : (fun y : ℝ ↦ partialX1D (planeWave1D lam k α β₁) y t) =
      fun y ↦ planeWave1D lam k (β₁ * k) (-α * k) y t := by
    ext y; rw [partialX1D_planeWave1D]; dsimp [planeWave1D]; ring
  rw [hfun, ← partialX1D_apply, partialX1D_planeWave1D]; ring

/-- Linearized PDE instability of a constant 1D steady state: whenever $d_1 > 0$, $\delta > 0$, and
$d_3 = 2 \overline{\psi} f'(\overline{c}) - d_2 > -\overline{c} d_2 / \delta$ (in particular under
the two-sided window of Eq. (19)), there exist a domain length $\ell > 0$, an
exponential growth rate $\mathrm{lam} > 0$, and smooth, $\ell$-periodic, spatially non-constant
real perturbations $(b, a^+, a^-)$ solving `IsLinearizedSol1D` and growing unboundedly as
$t \to \infty$. -/
theorem prop2_exists_domain_linearized_pde_unstable {d₁ d₂ cBar ψBar δ : ℝ} {f : ℝ → ℝ}
    (hd₁ : 0 < d₁) (hδ : 0 < δ)
    (hst : IsConstSteadyState1D d₂ f cBar ψBar)
    (hd₃_lb : -(cBar * d₂ / δ) < linearizedChemRate (2 * ψBar) d₂ f cBar) :
    ∃ (ℓ lam : ℝ) (b aPos aNeg : ℝ → ℝ → ℝ),
      0 < ℓ ∧ 0 < lam ∧
        IsLinearizedSol1D d₁ (linearizedChemRate (2 * ψBar) d₂ f cBar) (f cBar) ψBar δ
          b aPos aNeg ∧
        IsSpatiallyPeriodic1D ℓ b ∧ IsSpatiallyPeriodic1D ℓ aPos ∧
        IsSpatiallyPeriodic1D ℓ aNeg ∧
        (∃ x₁ x₂, b x₁ 0 ≠ b x₂ 0) ∧
        Tendsto (fun t ↦ b 0 t) atTop atTop := by
  let d₃ : ℝ := linearizedChemRate (2 * ψBar) d₂ f cBar
  have hη : 0 < d₃ + cBar * d₂ / δ := by linarith
  let k : ℝ := Real.sqrt ((d₃ + cBar * d₂ / δ) / (2 * d₁))
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (div_pos hη (by positivity))
  have hk_sq : k ^ 2 = (d₃ + cBar * d₂ / δ) / (2 * d₁) :=
    Real.sq_sqrt (div_pos hη (by positivity)).le
  have hk_lt : d₁ * k ^ 2 < d₃ + cBar * d₂ / δ := by
    rw [hk_sq]
    have hsimp : d₁ * ((d₃ + cBar * d₂ / δ) / (2 * d₁)) = (d₃ + cBar * d₂ / δ) / 2 := by
      field_simp [hd₁.ne']
    linarith
  obtain ⟨lam, hlam_pos, hlam_eval⟩ := exists_pos_real_root_charPoly1D_of_lt hd₁ hk_pos hk_lt
  have hfac : (lam + d₁ * k ^ 2 - d₃) * (lam ^ 2 + lam + k ^ 2) = k ^ 2 * (cBar * d₂ / δ) := by
    linarith [eval_charPoly1D_factored d₁ d₂ d₃ cBar δ k lam, hlam_eval]
  let D : ℝ := lam ^ 2 + lam + k ^ 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let α : ℝ := (ψBar * k ^ 2 / δ) / D
  let β₁ : ℝ := -(lam * ψBar * k / δ) / D
  let ℓ : ℝ := 2 * Real.pi / k
  have hℓ_pos : 0 < ℓ := div_pos Real.two_pi_pos hk_pos
  have hkℓ : k * ℓ = 2 * Real.pi := by dsimp [ℓ]; field_simp [hk_pos.ne']
  let b : ℝ → ℝ → ℝ := planeWave1D lam k 1 0
  let aPos : ℝ → ℝ → ℝ := planeWave1D lam k α β₁
  let aNeg : ℝ → ℝ → ℝ := planeWave1D lam k α (-β₁)
  have hst_eq : d₂ * cBar = f cBar * (2 * ψBar) := isConstSteadyState1D_iff.mp hst
  have hcos_rel : lam * α = -β₁ * k := by dsimp [α, β₁]; field_simp [hD_pos.ne', hδ.ne']
  have hsin_rel : lam * β₁ = α * k - β₁ - ψBar * k / δ := by
    dsimp [α, β₁, D]; field_simp [hD_pos.ne', hδ.ne']; ring
  have hb_rel : lam = -d₁ * k ^ 2 + d₃ + f cBar * (2 * α) := by
    have h2α : f cBar * (2 * α) = k ^ 2 * (cBar * d₂ / δ) / D := by
      dsimp [α]
      rw [show f cBar * (2 * (ψBar * k ^ 2 / δ / D)) =
        (f cBar * (2 * ψBar)) * k ^ 2 / δ / D by ring, ← hst_eq]
      ring
    rw [h2α]
    have hdiv : lam + d₁ * k ^ 2 - d₃ = k ^ 2 * (cBar * d₂ / δ) / D :=
      (eq_div_iff hD_pos.ne').mpr hfac
    linarith
  have hper (A B : ℝ) : IsSpatiallyPeriodic1D ℓ (planeWave1D lam k A B) := by
    rw [isSpatiallyPeriodic1D_iff]; intro x t; dsimp [planeWave1D]
    have hkx : k * (x + ℓ) = k * x + 2 * Real.pi := by linear_combination hkℓ
    rw [hkx, Real.cos_add_two_pi, Real.sin_add_two_pi]
  refine ⟨ℓ, lam, b, aPos, aNeg, hℓ_pos, hlam_pos, ?_, hper 1 0, hper α β₁, hper α (-β₁), ?_, ?_⟩
  · rw [isLinearizedSol1D_iff]
    refine ⟨contDiff_uncurry_planeWave1D lam k 1 0 2, contDiff_uncurry_planeWave1D lam k α β₁ 1,
      contDiff_uncurry_planeWave1D lam k α (-β₁) 1, fun x t ↦ ?_, fun x t ↦ ?_, fun x t ↦ ?_⟩
    · dsimp [b, aPos, aNeg]
      rw [partialT1D_planeWave1D, partialXX1D_planeWave1D]
      dsimp [planeWave1D]
      linear_combination Real.exp (lam * t) * Real.cos (k * x) * hb_rel
    · dsimp [b, aPos, aNeg]
      rw [partialT1D_planeWave1D, partialX1D_planeWave1D, partialX1D_planeWave1D]
      dsimp [planeWave1D]
      linear_combination Real.exp (lam * t) * Real.cos (k * x) * hcos_rel +
        Real.exp (lam * t) * Real.sin (k * x) * hsin_rel
    · dsimp [b, aPos, aNeg]
      rw [partialT1D_planeWave1D, partialX1D_planeWave1D, partialX1D_planeWave1D]
      dsimp [planeWave1D]
      linear_combination Real.exp (lam * t) * Real.cos (k * x) * hcos_rel -
        Real.exp (lam * t) * Real.sin (k * x) * hsin_rel
  · refine ⟨0, ℓ / 2, ?_⟩
    dsimp [b, planeWave1D]
    have hkℓ2 : k * (ℓ / 2) = Real.pi := by linarith [hkℓ]
    rw [mul_zero, mul_zero, Real.exp_zero, Real.cos_zero, hkℓ2, Real.cos_pi]
    norm_num
  · have hb0 : (fun t : ℝ ↦ b 0 t) = fun t ↦ Real.exp (lam * t) := by
      ext t; simp [b, planeWave1D]
    rw [hb0]
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop' hlam_pos)

/-- Sharp Routh–Hurwitz converse: when $d_1 > 0$, $d_2 \ge 0$, $\overline{c} \ge 0$, $\delta > 0$,
and $d_3 \le -\overline{c} d_2 / \delta$, every nonzero wavenumber $k \neq 0$ satisfies
$R(k) < 0$. -/
theorem maxRealRoot1D_neg_of_le_threshold {d₁ d₂ d₃ cBar δ k : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 ≤ d₂) (hcBar : 0 ≤ cBar) (hδ : 0 < δ)
    (hd₃ : d₃ ≤ -(cBar * d₂ / δ)) (hk : k ≠ 0) :
    maxRealRoot1D d₁ d₂ d₃ cBar δ k < 0 := by
  have hγ : 0 ≤ cBar * d₂ / δ := div_nonneg (mul_nonneg hcBar hd₂) hδ.le
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hd1k2 : 0 < d₁ * k ^ 2 := mul_pos hd₁ hk2
  have hd3_nonpos : d₃ ≤ 0 := by linarith
  rw [maxRealRoot1D_lt_iff_routhHurwitz, eval_charPoly1D]
  refine ⟨by linarith, by nlinarith, by nlinarith, ?_⟩
  have hid : (3 * (0 : ℝ) + (d₁ * k ^ 2 - d₃ + 1)) *
        (3 * (0 : ℝ) ^ 2 + 2 * (d₁ * k ^ 2 - d₃ + 1) * 0 + ((d₁ + 1) * k ^ 2 - d₃)) -
      ((0 : ℝ) ^ 3 + (d₁ * k ^ 2 - d₃ + 1) * 0 ^ 2 + ((d₁ + 1) * k ^ 2 - d₃) * 0 +
        k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ)) =
      (d₁ * k ^ 2 - d₃) * (d₁ * k ^ 2 - d₃ + 1) + k ^ 2 * (1 + cBar * d₂ / δ) := by ring
  have hpos : 0 <
      (d₁ * k ^ 2 - d₃) * (d₁ * k ^ 2 - d₃ + 1) + k ^ 2 * (1 + cBar * d₂ / δ) := by
    nlinarith
  linarith

/-! ### Implicit-Function Smoothness and Second Derivative of $R(k)$ at $k = 0$ -/

private noncomputable def charEval2D (d₁ d₂ d₃ cBar δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (charPoly1D d₁ d₂ d₃ cBar δ p.1).eval p.2

private theorem contDiff_charEval2D (d₁ d₂ d₃ cBar δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (charEval2D d₁ d₂ d₃ cBar δ) := by
  have h : charEval2D d₁ d₂ d₃ cBar δ = fun p : ℝ × ℝ ↦
      p.2 ^ 3 + (d₁ * p.1 ^ 2 - d₃ + 1) * p.2 ^ 2 +
        ((d₁ + 1) * p.1 ^ 2 - d₃) * p.2 + p.1 ^ 2 * (d₁ * p.1 ^ 2 - d₃ - cBar * d₂ / δ) := by
    ext p; exact eval_charPoly1D d₁ d₂ d₃ cBar δ p.1 p.2
  rw [h]; fun_prop

private theorem isInvertible_partial_charEval2D {d₁ d₂ d₃ cBar δ r₀ : ℝ}
    (hD₀ : 3 * r₀ ^ 2 + 2 * (1 - d₃) * r₀ - d₃ ≠ 0) :
    (fderiv ℝ (charEval2D d₁ d₂ d₃ cBar δ) (0, r₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let F := charEval2D d₁ d₂ d₃ cBar δ
  let D₀ : ℝ := 3 * r₀ ^ 2 + 2 * (1 - d₃) * r₀ - d₃
  have hdf : DifferentiableAt ℝ F (0, r₀) :=
    ((contDiff_charEval2D d₁ d₂ d₃ cBar δ).contDiffAt).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun y : ℝ ↦ F (0, y))
      (fderiv ℝ F (0, r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) r₀ :=
    hdf.hasFDerivAt.comp r₀ (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
  have hg_eq : (fun y : ℝ ↦ F (0, y)) = fun y ↦ y ^ 3 + (1 - d₃) * y ^ 2 - d₃ * y := by
    ext y; dsimp [F, charEval2D]; rw [eval_charPoly1D]; ring
  have hg_deriv : HasDerivAt (fun y : ℝ ↦ F (0, y)) D₀ r₀ := by
    rw [hg_eq]
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * r₀ ^ 2) r₀ := by
      simpa using (hasDerivAt_pow 3 r₀)
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 - d₃) * y ^ 2) ((1 - d₃) * (2 * r₀)) r₀ := by
      simpa [pow_one] using ((hasDerivAt_pow 2 r₀).const_mul (1 - d₃))
    have h3 : HasDerivAt (fun y : ℝ ↦ d₃ * y) d₃ r₀ := by
      simpa using ((hasDerivAt_id r₀).const_mul d₃)
    exact ((h1.add h2).sub h3).congr_deriv (by dsimp [D₀]; ring)
  have heq : fderiv ℝ F (0, r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) D₀ :=
    hcomp.unique hg_deriv.hasFDerivAt
  rw [heq]
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) D₀⁻¹) ?_ ?_
  · ext; dsimp [D₀]; simp [inv_mul_cancel₀ hD₀]
  · ext; dsimp [D₀]; simp [mul_inv_cancel₀ hD₀]

private theorem re_le_of_shifted_quadratic_pos {P Q r : ℝ} (hP : 0 < P) (hQ : 0 < Q) {z : ℂ}
    (hz : (z - (r : ℂ)) ^ 2 + (P : ℂ) * (z - (r : ℂ)) + (Q : ℂ) = 0) :
    z.re ≤ r := by
  set w : ℂ := z - (r : ℂ)
  have hw_re : w.re = z.re - r := by simp [w]
  have him : (2 * w.re + P) * w.im = 0 := by
    have h := congrArg Complex.im hz
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im] at h
    linarith
  rcases mul_eq_zero.mp him with hlin | hy0
  · linarith
  · have hre : w.re ^ 2 + P * w.re + Q = 0 := by
      have h := congrArg Complex.re hz
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, hy0] at h
      linarith
    by_contra hgt; push Not at hgt
    have hw_pos : 0 < w.re := by linarith
    nlinarith

private theorem implicit_branch_maxRealRoot1D {d₁ d₂ d₃ cBar δ r₀ : ℝ}
    (hr₀_root : (charPoly1D d₁ d₂ d₃ cBar δ 0).eval r₀ = 0)
    (hP₀ : 0 < 1 - d₃ + 3 * r₀)
    (hD₀ : 0 < 3 * r₀ ^ 2 + 2 * (1 - d₃) * r₀ - d₃) :
    ContDiffAt ℝ (⊤ : ℕ∞) (maxRealRoot1D d₁ d₂ d₃ cBar δ) 0 ∧
      deriv (maxRealRoot1D d₁ d₂ d₃ cBar δ) 0 = 0 ∧
      deriv (deriv (maxRealRoot1D d₁ d₂ d₃ cBar δ)) 0 =
        2 * (d₃ + cBar * d₂ / δ - d₁ * r₀ ^ 2 - (d₁ + 1) * r₀) /
          (3 * r₀ ^ 2 + 2 * (1 - d₃) * r₀ - d₃) := by
  let cdf := (contDiff_charEval2D d₁ d₂ d₃ cBar δ).contDiffAt (x := (0, r₀))
  have hInv := isInvertible_partial_charEval2D (d₁ := d₁) (d₂ := d₂) (cBar := cBar) (δ := δ)
    hD₀.ne'
  let ψ : ℝ → ℝ := cdf.implicitFunction (by simp) hInv
  have hψ0 : ψ 0 = r₀ := cdf.implicitFunction_apply_self (by simp) hInv
  have hψ_smooth : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0 := cdf.contDiffAt_implicitFunction (by simp) hInv
  have hψ_eval : ∀ᶠ k : ℝ in 𝓝 0, (charPoly1D d₁ d₂ d₃ cBar δ k).eval (ψ k) = 0 := by
    filter_upwards [cdf.eventually_apply_implicitFunction (by simp) hInv] with k hk
    simpa only [charEval2D, hr₀_root] using hk
  have hψ_cont : ContinuousAt ψ 0 := hψ_smooth.continuousAt
  let P : ℝ → ℝ := fun k ↦ (d₁ * k ^ 2 - d₃ + 1) + 3 * ψ k
  let Q : ℝ → ℝ := fun k ↦
    3 * ψ k ^ 2 + 2 * (d₁ * k ^ 2 - d₃ + 1) * ψ k + ((d₁ + 1) * k ^ 2 - d₃)
  have hP_cont : ContinuousAt P 0 := by
    dsimp [P]; exact (by fun_prop : ContinuousAt (fun k : ℝ ↦ d₁ * k ^ 2 - d₃ + 1) 0).add
      (continuousAt_const.mul hψ_cont)
  have hQ_cont : ContinuousAt Q 0 := by
    dsimp [Q]
    exact (((hψ_cont.pow 2).const_mul 3).add
      (((by fun_prop : ContinuousAt (fun k : ℝ ↦ 2 * (d₁ * k ^ 2 - d₃ + 1)) 0)).mul hψ_cont)).add
      (by fun_prop : ContinuousAt (fun k : ℝ ↦ (d₁ + 1) * k ^ 2 - d₃) 0)
  have hP0_eq : P 0 = 1 - d₃ + 3 * r₀ := by dsimp [P]; rw [hψ0]; ring
  have hQ0_eq : Q 0 = 3 * r₀ ^ 2 + 2 * (1 - d₃) * r₀ - d₃ := by dsimp [Q]; rw [hψ0]; ring
  have hP_pos : ∀ᶠ k : ℝ in 𝓝 0, 0 < P k :=
    hP_cont.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds (hP0_eq ▸ hP₀))
  have hQ_pos : ∀ᶠ k : ℝ in 𝓝 0, 0 < Q k :=
    hQ_cont.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds (hQ0_eq ▸ hD₀))
  have hR_eq_ψ : maxRealRoot1D d₁ d₂ d₃ cBar δ =ᶠ[𝓝 0] ψ := by
    filter_upwards [hψ_eval, hP_pos, hQ_pos] with k hk_eval hkP hkQ
    apply le_antisymm
    · rw [maxRealRoot1D_le_iff]; intro z hz
      have hψC : (ψ k : ℂ) ^ 3 + ((d₁ * k ^ 2 - d₃ + 1 : ℝ) : ℂ) * (ψ k : ℂ) ^ 2 +
          (((d₁ + 1) * k ^ 2 - d₃ : ℝ) : ℂ) * (ψ k : ℂ) +
          ((k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ) : ℝ) : ℂ) = 0 := by
        rw [eval_charPoly1D] at hk_eval; exact_mod_cast hk_eval
      rw [aeval_charPoly1D, Polynomial.cubic_factor_of_root hψC z, mul_eq_zero] at hz
      rcases hz with hlin | hquad
      · simp [sub_eq_zero.mp hlin]
      · have hshift : (z - (ψ k : ℂ)) ^ 2 + (P k : ℂ) * (z - (ψ k : ℂ)) + (Q k : ℂ) = 0 := by
          dsimp [P, Q]; push_cast at hquad ⊢; linear_combination hquad
        exact re_le_of_shifted_quadratic_pos hkP hkQ hshift
    · exact real_root_le_maxRealRoot1D hk_eval
  have hR_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (maxRealRoot1D d₁ d₂ d₃ cBar δ) 0 :=
    hψ_smooth.congr_of_eventuallyEq hR_eq_ψ
  have hC3 : ContDiffAt ℝ 3 ψ 0 := hψ_smooth.of_le (by simp)
  have hC2_dψ : ContDiffAt ℝ 2 (deriv ψ) 0 := hC3.derivWithin (by norm_num)
  have hdψ_diff0 : HasDerivAt (deriv ψ) (deriv (deriv ψ) 0) 0 :=
    ((hC2_dψ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero).hasDerivAt
  have hψ_diff_ev : ∀ᶠ k : ℝ in 𝓝 0, HasDerivAt ψ (deriv ψ k) k := by
    filter_upwards [hC3.eventually (by simp)] with k hk
    exact ((hk.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).differentiableAt one_ne_zero).hasDerivAt
  let Φ : ℝ → ℝ := fun k ↦ (charPoly1D d₁ d₂ d₃ cBar δ k).eval (ψ k)
  let B : ℝ → ℝ := fun k ↦
    d₁ * ψ k ^ 2 + (d₁ + 1) * ψ k + 2 * d₁ * k ^ 2 - (d₃ + cBar * d₂ / δ)
  let Φ₁ : ℝ → ℝ := fun k ↦ Q k * deriv ψ k + 2 * k * B k
  have hΦ_zero : ∀ᶠ k : ℝ in 𝓝 0, Φ k = 0 := hψ_eval
  have hΦ₁_eq : deriv Φ =ᶠ[𝓝 0] Φ₁ := by
    filter_upwards [hψ_diff_ev] with k hdψk
    have hd1 : HasDerivAt (fun s : ℝ ↦ ψ s ^ 3) (3 * ψ k ^ 2 * deriv ψ k) k :=
      ((hasDerivAt_pow 3 (ψ k)).comp k hdψk).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (d₁ * s ^ 2 - d₃ + 1) * ψ s ^ 2)
        ((2 * d₁ * k) * ψ k ^ 2 + (d₁ * k ^ 2 - d₃ + 1) * (2 * ψ k * deriv ψ k)) k := by
      have hk_part : HasDerivAt (fun s : ℝ ↦ d₁ * s ^ 2 - d₃ + 1) (2 * d₁ * k) k := by
        have hs2 : HasDerivAt (fun s : ℝ ↦ d₁ * s ^ 2) (d₁ * (2 * k)) k := by
          simpa [pow_one] using (hasDerivAt_pow 2 k).const_mul d₁
        exact ((hs2.sub_const d₃).add_const 1).congr_deriv (by ring)
      have hψ_part : HasDerivAt (fun s : ℝ ↦ ψ s ^ 2) (2 * ψ k * deriv ψ k) k :=
        ((hasDerivAt_pow 2 (ψ k)).comp k hdψk).congr_deriv (by ring)
      exact hk_part.mul hψ_part
    have hd3 : HasDerivAt (fun s : ℝ ↦ ((d₁ + 1) * s ^ 2 - d₃) * ψ s)
        ((2 * (d₁ + 1) * k) * ψ k + ((d₁ + 1) * k ^ 2 - d₃) * deriv ψ k) k := by
      have hk_part : HasDerivAt (fun s : ℝ ↦ (d₁ + 1) * s ^ 2 - d₃) (2 * (d₁ + 1) * k) k := by
        have hs2 : HasDerivAt (fun s : ℝ ↦ (d₁ + 1) * s ^ 2) ((d₁ + 1) * (2 * k)) k := by
          simpa [pow_one] using (hasDerivAt_pow 2 k).const_mul (d₁ + 1)
        exact (hs2.sub_const d₃).congr_deriv (by ring)
      exact hk_part.mul hdψk
    have hd4 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (d₁ * s ^ 2 - d₃ - cBar * d₂ / δ))
        (4 * d₁ * k ^ 3 - 2 * k * (d₃ + cBar * d₂ / δ)) k := by
      have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * k) k := by
        simpa [pow_one] using hasDerivAt_pow 2 k
      have hr : HasDerivAt (fun s : ℝ ↦ d₁ * s ^ 2 - d₃ - cBar * d₂ / δ) (2 * d₁ * k) k := by
        exact (((hs2.const_mul d₁).sub_const d₃).sub_const (cBar * d₂ / δ)).congr_deriv (by ring)
      exact (hs2.mul hr).congr_deriv (by ring)
    have hΦ_eq : Φ = fun s : ℝ ↦
        ψ s ^ 3 + (d₁ * s ^ 2 - d₃ + 1) * ψ s ^ 2 +
          ((d₁ + 1) * s ^ 2 - d₃) * ψ s + s ^ 2 * (d₁ * s ^ 2 - d₃ - cBar * d₂ / δ) := by
      ext s; exact eval_charPoly1D d₁ d₂ d₃ cBar δ s (ψ s)
    rw [hΦ_eq]
    exact ((((hd1.add hd2).add hd3).add hd4).congr_deriv (by dsimp [Φ₁, Q, B]; ring)).deriv
  have hΦ₁_zero : ∀ᶠ k : ℝ in 𝓝 0, Φ₁ k = 0 := by
    have hd0 : deriv Φ =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) :=
      (Filter.EventuallyEq.deriv hΦ_zero).trans (Eventually.of_forall fun _ ↦ deriv_const _ (0 : ℝ))
    exact hΦ₁_eq.symm.trans hd0
  have hψ'0 : deriv ψ 0 = 0 := by
    have h0 : Φ₁ 0 = 0 := hΦ₁_zero.self_of_nhds
    dsimp [Φ₁] at h0
    rw [hQ0_eq] at h0
    rcases mul_eq_zero.mp (by linarith : (3 * r₀ ^ 2 + 2 * (1 - d₃) * r₀ - d₃) * deriv ψ 0 = 0)
      with hbad | hok
    · exact absurd hbad hD₀.ne'
    · exact hok
  have hψ_diff0 : HasDerivAt ψ 0 0 := (hψ_diff_ev.self_of_nhds).congr_deriv hψ'0
  have hQ_diff0 : DifferentiableAt ℝ Q 0 := by
    dsimp [Q]
    have h1 : DifferentiableAt ℝ (fun k : ℝ ↦ 3 * ψ k ^ 2) 0 :=
      (((hasDerivAt_pow 2 (ψ 0)).comp 0 hψ_diff0).const_mul 3).differentiableAt
    have h2 : DifferentiableAt ℝ (fun k : ℝ ↦ 2 * (d₁ * k ^ 2 - d₃ + 1) * ψ k) 0 :=
      ((by fun_prop : DifferentiableAt ℝ (fun k : ℝ ↦ 2 * (d₁ * k ^ 2 - d₃ + 1)) 0).mul
        hψ_diff0.differentiableAt)
    exact (h1.add h2).add (by fun_prop)
  have hB_diff0 : DifferentiableAt ℝ B 0 := by
    dsimp [B]
    have h1 : DifferentiableAt ℝ (fun k : ℝ ↦ d₁ * ψ k ^ 2) 0 :=
      (((hasDerivAt_pow 2 (ψ 0)).comp 0 hψ_diff0).const_mul d₁).differentiableAt
    have h2 : DifferentiableAt ℝ (fun k : ℝ ↦ (d₁ + 1) * ψ k) 0 :=
      (hψ_diff0.const_mul (d₁ + 1)).differentiableAt
    exact ((h1.add h2).add (by fun_prop)).sub (differentiableAt_const _)
  have hΦ₁_deriv0 : HasDerivAt Φ₁
      (Q 0 * deriv (deriv ψ) 0 + 2 * B 0) 0 := by
    have hterm1 : HasDerivAt (fun k : ℝ ↦ Q k * deriv ψ k) (Q 0 * deriv (deriv ψ) 0) 0 := by
      convert hQ_diff0.hasDerivAt.mul hdψ_diff0 using 1
      simp [hψ'0]
    have hterm2 : HasDerivAt (fun k : ℝ ↦ 2 * k * B k) (2 * B 0) 0 := by
      have h2k : HasDerivAt (fun k : ℝ ↦ 2 * k) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      convert h2k.mul hB_diff0.hasDerivAt using 1
      simp
    exact hterm1.add hterm2
  have hΦ₁'_zero : deriv Φ₁ 0 = 0 := by
    have hd : deriv Φ₁ =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) :=
      (Filter.EventuallyEq.deriv hΦ₁_zero).trans
        (Eventually.of_forall fun _ ↦ deriv_const _ (0 : ℝ))
    exact hd.self_of_nhds
  have hlin_eq : Q 0 * deriv (deriv ψ) 0 + 2 * B 0 = 0 := by
    rw [← hΦ₁_deriv0.deriv, hΦ₁'_zero]
  have hψ''0 : deriv (deriv ψ) 0 =
      2 * (d₃ + cBar * d₂ / δ - d₁ * r₀ ^ 2 - (d₁ + 1) * r₀) /
        (3 * r₀ ^ 2 + 2 * (1 - d₃) * r₀ - d₃) := by
    have hB0 : B 0 = d₁ * r₀ ^ 2 + (d₁ + 1) * r₀ - (d₃ + cBar * d₂ / δ) := by
      dsimp [B]; rw [hψ0]; ring
    rw [hQ0_eq, hB0] at hlin_eq
    rw [eq_div_iff hD₀.ne']
    linarith
  have hdR_eq : deriv (maxRealRoot1D d₁ d₂ d₃ cBar δ) =ᶠ[𝓝 0] deriv ψ := hR_eq_ψ.deriv
  exact ⟨hR_smooth, hdR_eq.self_of_nhds.trans hψ'0, hdR_eq.deriv.self_of_nhds.trans hψ''0⟩

/-- When $d_3 > 0$, the spectral abscissa $R(k)$ is $C^\infty$ in a neighborhood of $k = 0$, has
critical point $R'(0) = 0$, and satisfies
$R''(0) = 2(\overline{c} d_2 / \delta - d_1 d_3^2 - d_1 d_3) / (d_3^2 + d_3)$. -/
theorem contDiffAt_and_second_deriv_maxRealRoot1D_of_pos {d₁ d₂ d₃ cBar δ : ℝ} (hd₃ : 0 < d₃) :
    ContDiffAt ℝ (⊤ : ℕ∞) (maxRealRoot1D d₁ d₂ d₃ cBar δ) 0 ∧
      deriv (maxRealRoot1D d₁ d₂ d₃ cBar δ) 0 = 0 ∧
      deriv (deriv (maxRealRoot1D d₁ d₂ d₃ cBar δ)) 0 =
        2 * (cBar * d₂ / δ - d₁ * d₃ ^ 2 - d₁ * d₃) / (d₃ ^ 2 + d₃) := by
  have hr₀ : (charPoly1D d₁ d₂ d₃ cBar δ 0).eval d₃ = 0 := by rw [eval_charPoly1D]; ring
  have hP₀ : 0 < 1 - d₃ + 3 * d₃ := by linarith
  have hD₀ : 0 < 3 * d₃ ^ 2 + 2 * (1 - d₃) * d₃ - d₃ := by
    have hid : 3 * d₃ ^ 2 + 2 * (1 - d₃) * d₃ - d₃ = d₃ ^ 2 + d₃ := by ring
    rw [hid]; positivity
  obtain ⟨hs, hd1, hd2⟩ := implicit_branch_maxRealRoot1D hr₀ hP₀ hD₀
  refine ⟨hs, hd1, hd2.trans ?_⟩
  congr 1 <;> ring

/-- When $d_3 < 0$, the spectral abscissa $R(k)$ is $C^\infty$ in a neighborhood of $k = 0$, has
critical point $R'(0) = 0$, and satisfies
$R''(0) = 2(d_3 + \overline{c} d_2 / \delta) / (-d_3)$. -/
theorem contDiffAt_and_second_deriv_maxRealRoot1D_of_neg {d₁ d₂ d₃ cBar δ : ℝ} (hd₃ : d₃ < 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (maxRealRoot1D d₁ d₂ d₃ cBar δ) 0 ∧
      deriv (maxRealRoot1D d₁ d₂ d₃ cBar δ) 0 = 0 ∧
      deriv (deriv (maxRealRoot1D d₁ d₂ d₃ cBar δ)) 0 =
        2 * (d₃ + cBar * d₂ / δ) / (-d₃) := by
  have hr₀ : (charPoly1D d₁ d₂ d₃ cBar δ 0).eval 0 = 0 := by rw [eval_charPoly1D]; ring
  have hP₀ : 0 < 1 - d₃ + 3 * 0 := by linarith
  have hD₀ : 0 < 3 * (0 : ℝ) ^ 2 + 2 * (1 - d₃) * 0 - d₃ := by linarith
  obtain ⟨hs, hd1, hd2⟩ := implicit_branch_maxRealRoot1D hr₀ hP₀ hD₀
  refine ⟨hs, hd1, hd2.trans ?_⟩
  congr 1 <;> ring

/-! ### Repaired Positive Most-Unstable Wavenumber Theorem and Counterexample -/

private theorem exists_pos_gt_of_deriv_zero_deriv2_pos {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g 0) (hd1 : deriv g 0 = 0)
    (hd2 : 0 < deriv (deriv g) 0) :
    ∃ k₁ > 0, g 0 < g k₁ := by
  have hC2 : ContDiffAt ℝ 2 g 0 := hg.of_le (by simp)
  have hdiff_ev : ∀ᶠ x : ℝ in 𝓝 0, DifferentiableAt ℝ g x := by
    filter_upwards [hC2.eventually (by simp)] with x hx
    exact (hx.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  have hd2_at : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (((hC2.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))).differentiableAt
      one_ne_zero).hasDerivAt
  have hslope : Tendsto (fun x : ℝ ↦ (deriv g x - deriv g 0) / (x - 0))
      (𝓝[≠] 0) (𝓝 (deriv (deriv g) 0)) := by
    rwa [hasDerivAt_iff_tendsto_slope, funext (slope_def_field (deriv g) 0)] at hd2_at
  have hpos_nhds : ∀ᶠ x : ℝ in 𝓝[≠] 0, 0 < (deriv g x - deriv g 0) / (x - 0) :=
    hslope.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hd2)
  rw [eventually_nhdsWithin_iff] at hpos_nhds
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff_ev.and hpos_nhds)
  let k₁ : ℝ := ε / 2
  have hk₁_pos : 0 < k₁ := half_pos hε_pos
  have hsub : ∀ x ∈ Set.Icc 0 k₁, x ∈ Metric.ball (0 : ℝ) ε := by
    intro x ⟨hx0, hxk₁⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx0]
    dsimp [k₁] at hxk₁; linarith
  have hcont : ContinuousOn g (Set.Icc 0 k₁) := fun x hx ↦
    (hε_ball x (hsub x hx)).1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 k₁) := fun x hx ↦
    (hε_ball x (hsub x ⟨hx.1.le, hx.2.le⟩)).1.differentiableWithinAt
  obtain ⟨c, ⟨hc_pos, hck₁⟩, hc_mvt⟩ := exists_deriv_eq_slope g hk₁_pos hcont hdiff
  have hc_slope_pos : 0 < (deriv g c - deriv g 0) / (c - 0) :=
    (hε_ball c (hsub c ⟨hc_pos.le, hck₁.le⟩)).2 hc_pos.ne'
  rw [hd1, sub_zero, sub_zero, div_pos_iff_of_pos_right hc_pos] at hc_slope_pos
  rw [sub_zero, eq_div_iff hk₁_pos.ne'] at hc_mvt
  refine ⟨k₁, hk₁_pos, ?_⟩
  nlinarith

/-- Sharp repaired existence theorem for a positive most-unstable wavenumber $k_u > 0$: whenever
$d_1 > 0$, $\delta > 0$, and
$-\overline{c} d_2 / \delta < d_3 < (-1 + \sqrt{1 + 4 \overline{c} d_2 / (d_1 \delta)}) / 2$,
the spectral abscissa $R(k)$ attains its global maximum over $[0, \infty)$ at some $k_u > 0$ with
$R(k_u) > R(0) \ge 0$, and every domain length $\ell > 2\pi / k_u$ satisfies $2\pi / \ell < k_u$. -/
theorem prop2_repaired_most_unstable_wavenumber {d₁ d₂ d₃ cBar δ : ℝ}
    (hd₁ : 0 < d₁) (hδ : 0 < δ)
    (hd₃_lb : -(cBar * d₂ / δ) < d₃)
    (hd₃_ub : d₃ < (-1 + Real.sqrt (1 + 4 * cBar * d₂ / (d₁ * δ))) / 2) :
    ∃ ku > 0,
      IsMaxOn (maxRealRoot1D d₁ d₂ d₃ cBar δ) (Set.Ici 0) ku ∧
        maxRealRoot1D d₁ d₂ d₃ cBar δ 0 < maxRealRoot1D d₁ d₂ d₃ cBar δ ku ∧
        0 < maxRealRoot1D d₁ d₂ d₃ cBar δ ku ∧
        ∀ ℓ > 2 * Real.pi / ku, 2 * Real.pi / ℓ < ku := by
  let R : ℝ → ℝ := maxRealRoot1D d₁ d₂ d₃ cBar δ
  have hR0_nonneg : 0 ≤ R 0 := by simp [R]
  have hex_k₁ : ∃ k₁ > 0, R 0 < R k₁ := by
    rcases le_or_gt d₃ 0 with hd₃_le | hd₃_pos
    · have hR0_zero : R 0 = 0 := by simp [R, max_eq_left hd₃_le]
      have hη : 0 < d₃ + cBar * d₂ / δ := by linarith
      let k₁ : ℝ := Real.sqrt ((d₃ + cBar * d₂ / δ) / (2 * d₁))
      have hk₁_pos : 0 < k₁ := Real.sqrt_pos.mpr (div_pos hη (by positivity))
      have hk₁_lt : d₁ * k₁ ^ 2 < d₃ + cBar * d₂ / δ := by
        have hsq : k₁ ^ 2 = (d₃ + cBar * d₂ / δ) / (2 * d₁) :=
          Real.sq_sqrt (div_pos hη (by positivity)).le
        rw [hsq]
        have hsimp : d₁ * ((d₃ + cBar * d₂ / δ) / (2 * d₁)) = (d₃ + cBar * d₂ / δ) / 2 := by
          field_simp [hd₁.ne']
        linarith
      exact ⟨k₁, hk₁_pos, hR0_zero.symm ▸ maxRealRoot1D_pos_of_lt hd₁ hk₁_pos hk₁_lt⟩
    · obtain ⟨hs, hd1_zero, hd2_eq⟩ := contDiffAt_and_second_deriv_maxRealRoot1D_of_pos
        (d₁ := d₁) (d₂ := d₂) (cBar := cBar) (δ := δ) hd₃_pos
      have hd2_pos : 0 < deriv (deriv R) 0 := by
        let S : ℝ := Real.sqrt (1 + 4 * cBar * d₂ / (d₁ * δ))
        have hS_gt1 : 1 < S := by dsimp [S]; linarith
        have hrad_pos : 0 < 1 + 4 * cBar * d₂ / (d₁ * δ) := by
          by_contra hnp
          have h0 : S = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hnp)
          linarith
        have hS_sq : S ^ 2 = 1 + 4 * cBar * d₂ / (d₁ * δ) := Real.sq_sqrt hrad_pos.le
        have h2d3_lt : 2 * d₃ + 1 < S := by dsimp [S]; linarith
        have hsq_lt : (2 * d₃ + 1) ^ 2 < S ^ 2 :=
          pow_lt_pow_left₀ h2d3_lt (by positivity) (by decide)
        rw [hS_sq] at hsq_lt
        have hmul_d1 : d₁ * ((2 * d₃ + 1) ^ 2 - 1) < d₁ * (4 * cBar * d₂ / (d₁ * δ)) :=
          mul_lt_mul_of_pos_left (by linarith) hd₁
        have hrhs : d₁ * (4 * cBar * d₂ / (d₁ * δ)) = 4 * (cBar * d₂ / δ) := by
          field_simp [hd₁.ne', hδ.ne']
        have hnum_pos : 0 < 2 * (cBar * d₂ / δ - d₁ * d₃ ^ 2 - d₁ * d₃) := by
          rw [hrhs] at hmul_d1; nlinarith
        dsimp [R]; rw [hd2_eq]
        exact div_pos hnum_pos (by positivity)
      exact exists_pos_gt_of_deriv_zero_deriv2_pos hs hd1_zero hd2_pos
  obtain ⟨k₁, hk₁_pos, hk₁_gt⟩ := hex_k₁
  have hR_k₁_pos : 0 < R k₁ := lt_of_le_of_lt hR0_nonneg hk₁_gt
  have hev_neg : ∀ᶠ k : ℝ in atTop, R k < 0 :=
    (prop1_tendsto_maxRealRoot1D hd₁).eventually
      (isOpen_lt continuous_id continuous_const |>.mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_neg
  let K : ℝ := max K₀ k₁
  have hk₁_le_K : k₁ ≤ K := le_max_right K₀ k₁
  have hK_pos : 0 < K := lt_of_lt_of_le hk₁_pos hk₁_le_K
  obtain ⟨ku, ⟨hku_nonneg, hku_le_K⟩, hku_max_Icc⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, hK_pos.le⟩ (continuous_maxRealRoot1D d₁ d₂ d₃ cBar δ).continuousOn
  have hRk₁_le : R k₁ ≤ R ku := hku_max_Icc ⟨hk₁_pos.le, hk₁_le_K⟩
  have hR0_lt_ku : R 0 < R ku := lt_of_lt_of_le hk₁_gt hRk₁_le
  have hku_pos : 0 < ku := lt_of_le_of_ne hku_nonneg fun h0 ↦
    (h0 ▸ hR0_lt_ku).ne rfl
  have hku_max_Ici : IsMaxOn R (Set.Ici 0) ku := by
    intro k hk_nonneg
    rcases le_or_gt k K with hk_le | hk_gt
    · exact hku_max_Icc ⟨hk_nonneg, hk_le⟩
    · exact (hK₀ k ((le_max_left K₀ k₁).trans hk_gt.le)).le.trans
        (lt_of_le_of_lt hR0_nonneg hR0_lt_ku).le
  refine ⟨ku, hku_pos, hku_max_Ici, hR0_lt_ku, lt_of_le_of_lt hR0_nonneg hR0_lt_ku,
    fun ℓ hℓ ↦ ?_⟩
  have hℓ_pos : 0 < ℓ := lt_trans (div_pos Real.two_pi_pos hku_pos) hℓ
  rw [div_lt_iff₀ hℓ_pos]
  exact (div_lt_iff₀ hku_pos).mp hℓ |>.trans_eq (mul_comm ℓ ku)

/-- Concrete smooth steady-state counterexample to the unamended positive-curvature and positive
maximizer claim: with $d_1 = d_2 = \overline{c} = \delta = 1$, $\overline{\psi} = 1 / 2$, and
$f(c) = c^2$, the linearized rate is $d_3 = 1$, which satisfies the unamended two-sided bound
$-1 < 1 < (1 + \sqrt{5}) / 2$, yet $R''(0) = -1 < 0$, $R(k) < R(0) = 1$ for every $k > 0$, and
$R$ admits no global maximum on $(0, \infty)$. -/
theorem prop2_second_deriv_and_maximizer_counterexample :
    let f : ℝ → ℝ := fun c ↦ c ^ 2
    0 < f 1 ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      IsConstSteadyState1D 1 f 1 (1 / 2) ∧
      linearizedChemRate (2 * (1 / 2)) 1 f 1 = 1 ∧
      (-(1 * 1 / 1 : ℝ) < 1 ∧
        (1 : ℝ) < (1 / (2 * 1)) * (1 + Real.sqrt (1 + 4 * 1 * 1 * 1 / 1))) ∧
      deriv (deriv (maxRealRoot1D 1 1 1 1 1)) 0 = -1 ∧
      (∀ k > 0, maxRealRoot1D 1 1 1 1 1 k < maxRealRoot1D 1 1 1 1 1 0) ∧
      ¬ ∃ ku > 0, IsMaxOn (maxRealRoot1D 1 1 1 1 1) (Set.Ioi 0) ku := by
  intro f
  have hf_deriv : deriv f 1 = 2 := by
    have hd : HasDerivAt (fun c : ℝ ↦ c ^ 2) (2 * (1 : ℝ)) 1 := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    simpa only [f, mul_one] using hd.deriv
  have hd3_val : linearizedChemRate (2 * (1 / 2)) 1 f 1 = 1 := by
    rw [linearizedChemRate_apply, hf_deriv]; norm_num
  have hsqrt5 : (1 : ℝ) < Real.sqrt (1 + 4 * 1 * 1 * 1 / 1) := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hd2_val : deriv (deriv (maxRealRoot1D 1 1 1 1 1)) 0 = -1 := by
    rw [(contDiffAt_and_second_deriv_maxRealRoot1D_of_pos
      (d₁ := 1) (d₂ := 1) (cBar := 1) (δ := 1) zero_lt_one).2.2]
    norm_num
  have hlt_zero : ∀ k > 0, maxRealRoot1D 1 1 1 1 1 k < maxRealRoot1D 1 1 1 1 1 0 := by
    intro k hk
    have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
    rw [maxRealRoot1D_zero, max_eq_right zero_le_one, maxRealRoot1D_lt_iff_routhHurwitz,
      eval_charPoly1D]
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  have hno_max : ¬ ∃ ku > 0, IsMaxOn (maxRealRoot1D 1 1 1 1 1) (Set.Ioi 0) ku := by
    rintro ⟨ku, hku_pos, hmax⟩
    have hlt : maxRealRoot1D 1 1 1 1 1 ku < maxRealRoot1D 1 1 1 1 1 0 := hlt_zero ku hku_pos
    have hopen : IsOpen {k : ℝ | maxRealRoot1D 1 1 1 1 1 ku < maxRealRoot1D 1 1 1 1 1 k} :=
      isOpen_lt continuous_const (continuous_maxRealRoot1D 1 1 1 1 1)
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 hlt
    have hk'_pos : 0 < ε / 2 := half_pos hε_pos
    have hk'_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hk'_pos]; linarith
    exact lt_irrefl _ (lt_of_lt_of_le (hball hk'_mem) (hmax hk'_pos))
  refine ⟨by dsimp [f]; norm_num, by dsimp [f]; fun_prop, ?_, hd3_val,
    ⟨by norm_num, by linarith⟩, hd2_val, hlt_zero, hno_max⟩
  rw [isConstSteadyState1D_iff]; dsimp [f]; norm_num

end Papers.arxiv_2009_03221
