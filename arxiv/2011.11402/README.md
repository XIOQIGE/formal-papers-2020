# Formalization of *The linear and nonlinear instability of the Akhmediev breather* (`arXiv:2011.11402`)

Lean 4 formalization of P. G. Grinevich and P. M. Santini, *"The linear and nonlinear instability
of the Akhmediev breather"* (`arXiv:2011.11402`, *Nonlinearity* (2021), DOI
`10.1088/1361-6544/ac3143`).

## Scope & Verification Summary

- **Axioms**: Every theorem in this formalization is proved under the standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers**: Focusing cubic NLS solutions are stated directly on
  `TauCeti.IsNLSSolution 2 id` ($i u_t + u_{xx} + 2|u|^2 u = 0$) and the background-shifted form
  `TauCeti.IsNLSSolution 2 (fun s ↦ s - 1)` ($i u_t + u_{xx} + 2(|u|^2 - 1)u = 0$), together with
  reusable integrable-PDE modules in `PaperLib.Analysis.PDE`.
- **Linear instability (§3)**: Rather than relying on computer-algebra verification (Remark at
  lines 654–656), the formalization proves directly from the 1-fold Zakharov–Shabat Darboux
  transformation, AKNS squared-eigenfunction pairings, and $D_\mu$-jets that the closed-form
  periodic symmetries (52), (55), (58), and (60)
  satisfy the exact linearized focusing cubic NLS equation around the Akhmediev breathers
  (29) and (57) and exhibit bidirectional $\Theta(e^{\sigma|t|})$ exponential
  blow-up as $t \to \pm\infty$.
- **Nonlinear instability & FPUT recurrence (§§1, 2, 4, 5)**: Formalizes the Stokes modulation
  spectrum, periodic Zakharov–Shabat monodromy and gap splitting (9), leading-order
  multi-breather FPUT recurrence and uniform asymptotic linearization, the exact period-$L$
  Akhmediev breather Fourier series, large-$T$ ($\delta = e^{-\sigma T} \ll 1$) asymptotics,
  perturbed Cauchy-data gap parameters, double-scaling FPUT recurrence limits, and the timescale
  hierarchy $O(\ln(\delta/\varepsilon)) < O(\ln(1/(\varepsilon\delta))) < O(\ln(1/\varepsilon^2))$.
- **Numerical figures (§5, Figure 1)**: The four panels of Figure 1
  (`akhm_instability_last_03Dec.tex:784-792`) are numerical plots at $L = 6$, which carry no
  additional theorem obligations; their analytic parameter regime ($L = 6 \in (\pi, 2\pi)$) is
  instantiated by the non-vacuity witnesses `figureOne_L6_witness`,
  `figureOne_L6_perturbed_witness`, and `linear_instability_L6_witness`.
- **Source notes**: Four repairable discrepancies in the source LaTeX (mode count at $L = \pi$,
  missing factor of $2$ in $\sinh(2\theta)/\cosh(2\theta)$ in eqs. (39)–(40), misprinted
  $\cos(kx)$ in eq. (40), and a sign error in eq. (54) for $\mathrm{Sym}_2$) are formally
  disproved with explicit counterexamples and sharply repaired; see
  [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2011_11402`)

- `Papers/arxiv_2011_11402.lean` — Top-level umbrella re-exporting all nine paper modules.
- `Papers/arxiv_2011_11402/ModulationSpectrum.lean` — Stokes-background modulation instability,
  periodic Zakharov–Shabat monodromy on $\Gamma_0$, modal angles, double-point spectral gap
  splitting, and `miGrowthRate_periodicWavenumber_pi_erratum` (§1).
- `Papers/arxiv_2011_11402/QualitativeRecurrence.lean` — Spectral gap parameters
  (10), leading-order multi-breather FPUT recurrence profile and bounds, and
  uniform asymptotic linearization around the Akhmediev breather (§§1–2).
- `Papers/arxiv_2011_11402/DarbouxEigenfunctions.lean` — Real-$\mu$ spectral curve, plane-wave
  seeds, Darboux Akhmediev breather (29), neutral symmetries (32), corrected
  $D_\mu$-jets with `abProj_single_theta_erratum` and `abChiPlus₂_cos_erratum`, branch-point
  eigenfunctions (41)–(44), and parametric linearization bridge (§§3.1–3.2).
- `Papers/arxiv_2011_11402/ClosedFormSymmetries.lean` — Closed-form symmetry denominators,
  spatially even Akhmediev breather (57), closed-form symmetries
  (52)–(60), spatial periodicity, parity, time-conjugation, and
  quarter-period shift reductions (§3.2).
- `Papers/arxiv_2011_11402/SymmetryConstruction.lean` — Chosen symmetries (46),
  $t = 0$ secular-coefficient identities (49)–(50), exact Darboux-to-closed-form proofs
  `abSym1Darboux_eq_abSym1Closed` and `abSym2Darboux_eq_abSym2Closed`,
  `abSym2Printed_not_periodic_erratum`, and linearized NLS PDE theorems (§3.2).
- `Papers/arxiv_2011_11402/SymmetryAsymptotics.lean` — Exact bidirectional
  $\Theta(e^{\sigma|t|})$ asymptotics, global $O(e^{\sigma|t|})$ upper bounds, and
  saturation-regime blow-up for `abOddSym1`, `abEvenSym2`, `abSym1Closed`, and `abSym2Closed`
  (§3.2).
- `Papers/arxiv_2011_11402/LinearInstability.lean` — Headline linear-instability theorems
  (`linear_instability_abDarbouxProfile`, `linear_instability_abEvenProfile`,
  `linear_instability_saturation_regime`, `linear_instability_L6_witness`) (§3).
- `Papers/arxiv_2011_11402/NonlinearInstability.lean` — Large-$T$ ($\delta = e^{-\sigma T}$)
  initial-time Fourier coefficient asymptotics and unperturbed spectral gap parameters (§4).
- `Papers/arxiv_2011_11402/PerturbedRecurrence.lean` — Period-$L$ Akhmediev breather Fourier
  series, perturbed Cauchy data and gap parameters, perturbed FPUT recurrence and double-scaling
  limits, timescale hierarchy, and Figure 1 $L = 6$ witnesses (§§4–5).

### Supporting Integrable-PDE Modules (`namespace PDE`)

- `PaperLib/Analysis/PDE/AkhmedievBreather.lean` — General Akhmediev breather profile,
  denominator positivity, smoothness, periodicity, peak amplification, focusing cubic NLS
  solution, and homoclinic asymptotics.
- `PaperLib/Analysis/PDE/AkhmedievFourier.lean` — Trigonometric resolvent Poisson–Laurent
  series and exact interval Fourier expansion of the Akhmediev breather.
- `PaperLib/Analysis/PDE/ZeroCurvatureNLS.lean` — Linearized focusing cubic NLS equations,
  phase-gauge and symmetry invariances, Zakharov–Shabat Lax pair, and zero-curvature equivalences.
- `PaperLib/Analysis/PDE/SquaredEigenfunctionsNLS.lean` — Zakharov–Shabat Lax eigenfunctions,
  monodromy trace conservation, and AKNS squared-eigenfunction pairings solving linearized NLS.
- `PaperLib/Analysis/PDE/DarbouxNLS.lean` — Matveev–Salle 1-fold Zakharov–Shabat Darboux
  transformation and Lax/NLS covariance.

## Source & Attribution

- **Title**: *The linear and nonlinear instability of the Akhmediev breather*
- **Author(s)**: P G Grinevich, P M Santini
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2011.11402 (`arXiv:2011.11402`); DOI: https://doi.org/10.1088/1361-6544/ac3143; *Nonlinearity* (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: P. G. Grinevich and P. M. Santini, *"The linear and nonlinear instability of the Akhmediev
breather"* (`arXiv:2011.11402`, `akhm_instability_last_03Dec.tex`,
*Nonlinearity* (2021), DOI `10.1088/1361-6544/ac3143`).

All counterexample and repair theorems below are formally proved under the standard Lean axioms.

### 1. Boundary mode count at integer multiples of $\pi$ (eq. (3))

- **Location**: `akhm_instability_last_03Dec.tex:98-102` (`arXiv:2011.11402`).
- **Source claim**: Under the instability condition $0 < |k| < 2$ for periodic wavenumbers
  $k_j = 2\pi j / L$, the text states that there are *"exactly $N = \lfloor L / \pi \rfloor$"*
  unstable modes.
- **Discrepancy**: When $L$ is a positive integer multiple of $\pi$ (in particular $L = \pi$),
  the top index $j = L / \pi$ satisfies $k_j = 2$, where the growth rate $\sigma_j = k_j \sqrt{4 - k_j^2}$
  vanishes; thus the exact count of unstable modes is $\lceil L / \pi \rceil - 1$, which differs
  from $\lfloor L / \pi \rfloor$ by $1$ at $L \in \pi \mathbb{Z}_{>0}$.
- **Formal counterexample**: `Papers.arxiv_2011_11402.miGrowthRate_periodicWavenumber_pi_erratum`
  in `Papers/arxiv_2011_11402/ModulationSpectrum.lean` proves that at $L = \pi$,
  $\lfloor L / \pi \rfloor = 1$ while no positive mode $j$ has positive growth rate.
- **Repair**: `Papers.arxiv_2011_11402.miGrowthRate_periodicWavenumber_pos_iff` characterizes
  instability for all $L > 0$ as $1 \le j$ and $j < L / \pi$, and
  `Papers.arxiv_2011_11402.card_filter_miGrowthRate_periodicWavenumber_pos` proves the count
  equals $\lfloor L / \pi \rfloor$ whenever $L / \pi \notin \mathbb{Z}$ (including the paper's
  standing single-mode regime $\pi < L < 2\pi$).

### 2. Missing factor of $2$ in $\sinh(2\theta)$ / $\cosh(2\theta)$ in the $D_\mu$-jets

- **Location**: `akhm_instability_last_03Dec.tex:405-419` (`arXiv:2011.11402`).
- **Source claim**: Equation (39) (`.tex` lines 405–413) for the $\mu$-derivatives of the Darboux projections
  and Equation (40) (`.tex` lines 414–421) for $\vec\chi_-^{(1)}$ and $\vec\chi_+^{(1)}$ print
  $\sinh(\theta)$ and $\cosh(\theta)$ in place of $\sinh(2\theta)$ and $\cosh(2\theta)$.
- **Discrepancy**: Expanding the bilinear products $2 q_1 q_2$ and $q_2 r_1 + q_1 r_2$ from
  $e^{\pm\theta}$ produces exponentials $e^{\pm 2\theta}$, so the true derivatives involve
  $\sinh(2\theta)$ and $\cosh(2\theta)$.
- **Formal counterexample**: `Papers.arxiv_2011_11402.abProj_single_theta_erratum` in
  `Papers/arxiv_2011_11402/DarbouxEigenfunctions.lean` proves that at $\phi = \pi / 4$, $x = 0$,
  and $t = 1$, the literal printed expression $2 (1 + \sinh(\theta) / \lambda_1)$ differs from
  the actual $\mu$-derivative `abProjMinus₁`.
- **Repair**: `Papers.arxiv_2011_11402.hasDerivAt_abProjMinus_cos`,
  `Papers.arxiv_2011_11402.hasDerivAt_abProjPlus_cos`,
  `Papers.arxiv_2011_11402.iteratedDeriv_two_abProjPlus_cos`,
  `Papers.arxiv_2011_11402.hasDerivAt_abChiMinus_cos`, and
  `Papers.arxiv_2011_11402.hasDerivAt_abChiPlus_cos` establish the exact derivatives with
  $\sinh(2\theta)$ and $\cosh(2\theta)$.

### 3. Misprinted $\cos(kx)$ in place of $\cosh(2\theta)$ in $\vec\chi_+^{(2)}$ (and evaluation-point / notation typos)

- **Location**: `akhm_instability_last_03Dec.tex:420` (and minor typos at lines `491` and `539`,
  `arXiv:2011.11402`).
- **Source claim**: Equation (40) (`.tex` line 420) prints $\cos(kx)$ inside the $\vec q$-conjugate term of
  $\vec\chi_+^{(2)}$, where the true second derivative carries $\cosh(2\theta)$. (Separately, line
  `491` writes $\lambda = \lambda_1$ for the branch-point symmetry evaluated at $\mu = 0$, i.e.,
  $\lambda = i$, and line `539` writes $\langle \phi_+^{(1)}, \phi_-^{(0)} \rangle_+$ for
  $\langle \tilde\phi^{(1)}, \tilde\phi^{(0)} \rangle_+$ from line `492`.)
- **Formal counterexample**: `Papers.arxiv_2011_11402.abChiPlus₂_cos_erratum` in
  `Papers/arxiv_2011_11402/DarbouxEigenfunctions.lean` proves that at $\phi = \pi / 4$, $x = 0$,
  and $t = 1$, replacing $\cosh(2\theta)$ by $\cos(kx)$ changes $\vec\chi_+^{(2)}$.
- **Repair**: `Papers.arxiv_2011_11402.iteratedDeriv_two_abChiPlus_cos` proves the exact second
  $D_\mu$-jet with $\cosh(2\theta)$, and
  `Papers.arxiv_2011_11402.hasDerivAt_abBranchDressed_zero` /
  `Papers.arxiv_2011_11402.deriv_aknsPairPlus_abBranchDressed_zero` evaluate the branch-point
  symmetry at $\mu = 0$ ($\lambda = i$), matching (52) identically via
  `Papers.arxiv_2011_11402.abSym1Darboux_eq_abSym1Closed`.

### 4. Sign error in the linear combination defining $\mathrm{Sym}_2$ (eq. (54))

- **Location**: `akhm_instability_last_03Dec.tex:571-572` (`arXiv:2011.11402`).
- **Source claim**: Equation (54) (`.tex` lines 570–573) states that the $x$-periodic symmetry (55)
  is given by
  $$2 l_0^2 \left( \langle \chi_+^{(2)}, \chi_-^{(0)} \rangle_- + 2 \langle \chi_+^{(1)}, \chi_-^{(1)} \rangle_- - \frac{2 m_0}{l_0^2} \langle \chi_+^{(1)}, \chi_-^{(0)} \rangle_- \right).$$
- **Discrepancy**: From eq. (50) (`.tex` lines 529–530) and $\lambda_1 = i l_0$ (so $\lambda_1^2 = -l_0^2$), the
  secular $x$-coefficients of $\langle \chi_+^{(2)}, \chi_-^{(0)} \rangle_- + 2\langle \chi_+^{(1)}, \chi_-^{(1)} \rangle_-$
  and $\langle \chi_+^{(1)}, \chi_-^{(0)} \rangle_-$ have opposite signs, so subtracting
  $\frac{2 m_0}{l_0^2} \langle \chi_+^{(1)}, \chi_-^{(0)} \rangle_-$ doubles the secular $x$-term
  instead of canceling it and destroys spatial periodicity.
- **Formal counterexample**: `Papers.arxiv_2011_11402.abSym2Printed_not_periodic_erratum` in
  `Papers/arxiv_2011_11402/SymmetryConstruction.lean` proves that at $\phi = \pi / 4$ and $t = 0$,
  the literal printed combination `abSym2Printed` is not $(\pi / \cos(\pi / 4))$-periodic in $x$.
- **Repair**: Changing the interior sign to $+$ and the overall factor to $-2 l_0^2$ defines
  `Papers.arxiv_2011_11402.abSym2Darboux`, which cancels the secular $x$-dependence identically
  and agrees pointwise with the printed closed-form expression (55) / (56)
  for all $0 < \phi < \pi / 2$ and $(t, x) \in \mathbb{R}^2$
  (`Papers.arxiv_2011_11402.abSym2Darboux_eq_abSym2Closed`).
