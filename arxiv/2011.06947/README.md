# Topological aspects of periodically driven non-Hermitian Su-Schrieffer-Heeger model

Lean 4 formalization of the analytical results in Vivek M. Vyas and Dibyendu Roy,
*Topological aspects of periodically driven non-Hermitian Su-Schrieffer-Heeger model*
(`arXiv:2011.06947v3`, Phys. Rev. B 103, 075441 (2021)).

## Source & Attribution

- **Title**: *Topological aspects of periodically driven non-Hermitian Su-Schrieffer-Heeger model*
- **Author(s)**: Vivek M. Vyas, Dibyendu Roy
- **Copyright**: Copyright © 2020–2025 Vivek M. Vyas, Dibyendu Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.06947 (`arXiv:2011.06947v3`); DOI: https://doi.org/10.1103/PhysRevB.103.075441; Phys. Rev. B 103, 075441 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers every analytical definition, identity,
  asymptotic limit, and phase-classification result in `DrivenNonHerSSH7.tex` (`arXiv:2011.06947v3`),
  including Sections 2, 2.1, 2.2, 3, and the Appendix.
- **Scope boundary**: Purely numerical eigenvalue plots (Figs. 2–3 and Figs. 5–8) and the
  qualitative numerical observations at intermediate driving frequencies ($\Omega \approx v, w$,
  where the authors note that an analytical solution is intractable) are not restated as formal
  theorems. Minor statement adjustments, exact limiting prefactors, and convention choices are
  documented collegially in `## Formalization Notes` below.

## Formalization Notes

Formalization notes comparing compiled equations in `DrivenNonHerSSH7.tex` (`arXiv:2011.06947v3`)
with the exact mathematical identities proved in Lean 4 under standard Lean axioms.

### 1. Kronecker delta factor on $v$ in the off-diagonal Floquet–Bloch blocks (Section 3, Eq. (30))

- **Source location**: `DrivenNonHerSSH7.tex`, Section 3, Eq. (30) (lines 304–310).
- **Note**: In Eq. (30), the $(m', m)$ Sambe–Fourier matrix elements of the Floquet–Bloch
  operator $\mathcal{H}_k(t) = \mathcal{T}(-k) H_D(t) \mathcal{T}(k) - i\partial_t$ are written as
  $$[\mathcal{H}_{m',m}(k)] = \begin{pmatrix} -m'\Omega \delta_{m',m} & v + w e^{ik} J_{m-m'}(A_0) \\ v + w e^{-ik+\theta} J_{m'-m}(A_0) & -m'\Omega \delta_{m',m} \end{pmatrix}.$$
  Because the intracell hopping amplitude $v$ is time-independent, its Sambe inner product between
  distinct Fourier harmonics $e^{-i m \Omega t}$ and $e^{-i m' \Omega t}$ is
  $$\frac{1}{T} \int_0^T e^{i(m' - m)\Omega t}\, v\, dt = v\,\delta_{m',m},$$
  which vanishes whenever $m' \ne m$. Thus the factor $\delta_{m',m}$ multiplying $v$ is omitted
  in Eq. (30). All subsequent equations in Section 3—in particular Eqs. (31)–(32) for the diagonal
  $m' = m$ high-frequency effective Hamiltonian $\mathcal{H}_0(k)$—are unaffected because
  $\delta_{m,m} = 1$.
- **Exact identity and witness in Lean**:
  - Exact Sambe matrix-element identity:
    `Papers.arxiv_2011_06947.sambe_floquetBloch_matrix_elements` (using
    `Papers.arxiv_2011_06947.floquetBlochBlock`, which multiplies `v` by
    `if m' = m then 1 else 0`).
  - Concrete witness for $v = 1, w = 0, \theta = 0, A_0 = 0, \Omega = 1, k = 0, m' = 0, m = 1$:
    `Papers.arxiv_2011_06947.floquetBlochBlock_off_diagonal_v_discrepancy` proves that the exact
    Sambe matrix entry is `0`, whereas the formula without $\delta_{m',m}$
    (`Papers.arxiv_2011_06947.floquetBlochBlockSource`) evaluates to `1`.

### 2. Parameter-dependent prefactors in the general large-$N$ determinant ratio (Section 2.2, Eqs. (21)–(23), and Appendix, Eqs. (40)–(41))

- **Source location**: `DrivenNonHerSSH7.tex`, Section 2.2, Eqs. (21)–(23) (lines 231–243), and
  Appendix, Eqs. (40)–(41) (lines 439–453).
- **Note**: For odd $N$ and general nonzero complex hoppings $v_1, v_2, w_1, w_2$ with
  $w_1 / v_2 = \rho_1 e^{i\phi_1}$ and $w_2 / v_1 = \rho_2 e^{i\phi_2}$, the exact determinant
  ratio of the $(N+1)$-dimer chain at $l = 1/N$ to the $N$-dimer periodic chain ($l = 1$) is
  $$r_N = -(v_1 v_2)\,\frac{1 - \frac{1}{N}\rho_1^{N+1} e^{i(N+1)\phi_1}}{1 + \rho_1^N e^{iN\phi_1}}\,\frac{1 - \frac{1}{N}\rho_2^{N+1} e^{i(N+1)\phi_2}}{1 + \rho_2^N e^{iN\phi_2}}.$$
  In Appendix Eqs. (40)–(41), the numerator powers $N + 1$ are approximated by $N$ (and the
  overall factor $v_1 v_2$ is dropped, mirroring the $v = 1$, small-$\theta$, $w \approx 1$
  approximation noted in Section 2.2, line 230). Retaining the exact $(N+1)$-versus-$N$ powers
  preserves the three universal large-$N$ scaling exponents $O(1)$, $O(N^{-2})$, and $O(N^{-1})$
  across the three phases while introducing exact parameter-dependent limiting prefactors along
  odd $N \to \infty$:
  - Trivial insulator ($\rho_1, \rho_2 < 1$): $r_N \to -(v_1 v_2)$ (versus $-1$ in Eq. (41)).
  - Non-trivial insulator ($\rho_1, \rho_2 > 1$): $N^2 r_N \to -(w_1 w_2)$ (versus $-1$ in
    Eqs. (22) and (41)).
  - Metallic phase ($\rho_1 < 1 < \rho_2$ or $\rho_2 < 1 < \rho_1$): $N r_N \to v_2 w_2$ or
    $N r_N \to v_1 w_1$, respectively (versus $+1$ in Eqs. (23) and (41)).
- **Formalization and witness in Lean**:
  - Both the simplified rational model (`Papers.arxiv_2011_06947.largeNRatioModel`, proved in
    `largeNRatioModel_trivial_insulator_tendsto`,
    `largeNRatioModel_nontrivial_insulator_tendsto`, and `largeNRatioModel_metallic_tendsto`) and
    the exact $(N+1)$-versus-$N$ matrix determinant ratio
    (`Papers.arxiv_2011_06947.detRatioLargeNGen`, proved in
    `detRatioLargeNGen_trivial_insulator_tendsto`,
    `detRatioLargeNGen_nontrivial_insulator_tendsto`,
    `detRatioLargeNGen_metallic_left_tendsto`, and `detRatioLargeNGen_metallic_right_tendsto`) are
    formalized.
  - Concrete witness at $v_1 = v_2 = 1, w_1 = 2, w_2 = 3$ ($\rho_1 = 2, \rho_2 = 3, \phi_1 = \phi_2 = 0$):
    `Papers.arxiv_2011_06947.detRatioLargeNGen_prefactor_vs_model_witness` proves that
    $N^2 r_N \to -6$ along odd $N$, whereas the simplified rational model converges to $-1 \ne -6$.

### 3. Absolute value on $\tilde{\kappa} = w J_0(A_0) / v$ for negative lobes of $J_0(A_0)$ (Section 3, lines 333–340)

- **Source location**: `DrivenNonHerSSH7.tex`, Section 3, lines 333–340.
- **Note**: In the high-frequency effective Hamiltonian $\mathcal{H}_0(k)$ (Eq. (32)), the
  intercell hopping is renormalized to $\tilde{w} = w J_0(A_0)$ with dimensionless ratio
  $\tilde{\kappa} = \tilde{w}/v$. Because $J_0(A_0)$ oscillates in sign as $A_0$ increases,
  $\tilde{w}$ and $\tilde{\kappa}$ take negative values on alternating lobes (for example past the
  first positive zero $j_{0,1} \approx 2.405$). Lines 333 and 339 state the phase inequalities
  without absolute values ($e^{-\theta} < \tilde{\kappa} < 1$, $\tilde{\kappa} > 1$, and
  $0 < \tilde{\kappa} < e^{-\theta}$), which apply directly on positive lobes of $J_0(A_0)$. Since
  negating $\tilde{w}$ shifts the Bloch Hamiltonian by $k \mapsto k + \pi$ without changing the
  band topology or quantized Pancharatnam–Zak phases, the exact phase boundaries across all
  driving amplitudes $A_0$ are governed by $|\tilde{\kappa}| = |w J_0(A_0)/v|$: trivial insulator
  for $|\tilde{\kappa}| < e^{-\theta}$, Möbius metal for $e^{-\theta} < |\tilde{\kappa}| < 1$, and
  non-trivial insulator for $|\tilde{\kappa}| > 1$.
- **Formalization and witness in Lean**:
  - `Papers.arxiv_2011_06947.classifyPhase`, `effFloquet_phase_characterization`,
    `effFloquet_zakPhase2Pi_trivialInsulator`, `effFloquet_zakPhase2Pi_nontrivialInsulator`,
    `effFloquet_zakPhase4Pi_mobiusMetal`, and `driving_amplitude_induces_all_three_phases` are all
    proved using $|w J_0(A_0)/v|$ for arbitrary signed real hoppings.
  - Concrete negative-lobe witness:
    `Papers.arxiv_2011_06947.effFloquet_negative_lobe_phase_witness` proves that for any
    $v > 0, \theta > 0$, there exist $w > 0, A_0 > 0$ with $J_0(A_0) < 0$ such that the signed
    ratio $\tilde{\kappa} = w J_0(A_0)/v = -2 < 0$ fails $1 < \tilde{\kappa}$, yet the effective
    Floquet system lies in the non-trivial insulator phase with $\gamma_+(2\pi) = \pi$.

### 4. Clarified conventions and finite-$N$ boundary details (Section 2 and Section 2.1)

- **Discrete Bloch Fourier sign convention (Section 2.1, Eqs. (3)–(4), lines 62–78 and 100)**:
  `Papers.arxiv_2011_06947.blochPlaneWave` uses the plane-wave phase $e^{+i k_j n}$ on unit cell
  $n \in \mathrm{Fin}\,N$, yielding unit-cell translation eigenvalue $e^{-i k_j}$
  (`cellShiftOp_mulVec_blochPlaneWave`) and real-space block action $H(-k_j)$
  (`sshHamiltonian_pbc_bloch_action`), equivalent to the manuscript's $e^{+i k_j}$ and $H(+k_j)$
  under the Brillouin-zone reflection $k_j \mapsto -k_j$.
- **Finite-$N$ open-boundary zero-mode kernel (Section 2, Eq. (2), line 56)**:
  For finite $N$ at $l = 0$, the exact determinant $\det H = (-1)^N v_1^N v_2^N$
  (`det_sshHamiltonianGen`) is nonzero whenever $v_1, v_2 \ne 0$. Exact zero eigenvalues for
  finite $N$ therefore occur in the fully dimerized limit $v_1 = v_2 = l = 0$, $w_1, w_2 \ne 0$,
  $N \ge 2$ (`obc_zero_mode_double_degeneracy`, proving that $|0, A\rangle$ and $|N - 1, B\rangle$
  span the exact two-dimensional kernel), whereas for nonzero $v$ the midgap modes approach zero
  asymptotically as $N \to \infty$ (Sections 2.2 and Appendix).
- **Periodic gauge condition for strict Zak-phase equality (Section 2.1, Eqs. (10)–(11), lines 124–152)**:
  `zakPhase2Pi_gauge_invariant` and `zakPhase4Pi_gauge_invariant` prove invariance modulo
  $2\pi\mathbb{Z}$ under arbitrary $C^1$ real gauge transformations $\Lambda$. The strict
  equalities $\gamma_\pm(2\pi) \in \{0, \pi\}$ and $\gamma(4\pi) = \pi$
  (`zakPhase2Pi_trivialInsulator`, `zakPhase2Pi_nontrivialInsulator`, `zakPhase4Pi_mobiusMetal`)
  hold for any periodic $C^1$ gauge $\lambda(L) = \lambda(0)$ (non-periodic gauges shift the
  strict value by an integer multiple of $2\pi$).

## Module Map

All declarations live in `namespace Papers.arxiv_2011_06947` across the four modules under
`Papers/arxiv_2011_06947/`:

- [`Papers/arxiv_2011_06947/Defs.lean`](Papers/arxiv_2011_06947/Defs.lean): Real-space general
  and specialized SSH Hamiltonians, chiral operator $\Sigma$, unit-cell translation operator
  $T(a)$, $k$-space Bloch Hamiltonian $H(k)$, complex energy bands $E_\pm(k)$, bi-orthonormal
  left/right eigenvectors $\Phi_\pm(k), \Psi_\pm(k)$, continuum and discrete bi-orthonormal
  Pancharatnam–Zak geometric phases $\gamma_\pm(2\pi)$ and $\gamma(4\pi)$, driven Hamiltonian
  $H_D(t)$, Sambe inner product, Floquet–Bloch Fourier blocks, and high-frequency effective
  Hamiltonian $\mathcal{H}_0(k)$.
- [`Papers/arxiv_2011_06947/RealSpaceDeterminant.lean`](Papers/arxiv_2011_06947/RealSpaceDeterminant.lean):
  - Chiral anticommutation $\{\Sigma, H\} = 0$, tracelessness $\mathrm{tr}(H) = 0$, spectral
    reflection $H\psi = E\psi \implies H(\Sigma\psi) = -E(\Sigma\psi)$, and double degeneracy of
    open-boundary zero modes in the dimerized limit (`chiralOp_anticomm_sshHamiltonianGen`,
    `eigenvector_chiral_neg`, `obc_zero_mode_double_degeneracy`).
  - Discrete translation invariance $[T(a), H] = 0$ at $l = 1$
    (`commute_cellShiftOp_sshHamiltonianGen_one`).
  - Exact characteristic determinants for all $N \ge 1$ and arbitrary complex hoppings
    (`det_sshHamiltonianGen`, `det_sshHamiltonian`).
  - Exact open-versus-periodic determinant ratios
    $r = \det H|_{\mathrm{OBC}, N+1} / \det H|_{\mathrm{PBC}, N}$ for odd $N$ and their asymptotic
    scalings across the trivial insulator ($r \to -1$), non-trivial insulator
    ($e^{N\theta}\kappa^{2N} r \to -1$), and Möbius metallic ($e^{N\theta}\kappa^N r \to -1$)
    regimes.
  - Large-$N$ open-boundary implementation ($l = 1/N$) and universal scaling across all three
    phases ($R_N \to -1$, $N^2 R_N \to -1$, and $N R_N \to +1$ for the simplified rational model,
    together with the exact complex prefactors $-(v_1 v_2)$, $-(w_1 w_2)$, $v_2 w_2$, and
    $v_1 w_1$ and witness `detRatioLargeNGen_prefactor_vs_model_witness`).
- [`Papers/arxiv_2011_06947/BlochGeometricPhase.lean`](Papers/arxiv_2011_06947/BlochGeometricPhase.lean):
  - $2\pi$-periodicity $H(k + 2\pi) = H(k)$, chiral symmetry $\{\sigma_z, H(k)\} = 0$, and
    discrete Bloch plane-wave block diagonalization of the periodic real-space Hamiltonian
    (`sshHamiltonian_pbc_bloch_action`).
  - Eigenvalue equations, bi-orthonormality $\Phi_\pm(k)\cdot\Psi_\pm(k) = 1$,
    $\Phi_\mp(k)\cdot\Psi_\pm(k) = 0$, and non-vanishing away from the critical boundaries.
  - Cylinder topology ($2\pi$-periodicity and uniform real-part band gap $\mathrm{Re}\,E(k) > 0$,
    `leftBlochVec_normSq_add_two_pi`, `rightBlochVec_normSq_add_two_pi`) in the two insulator
    phases versus Möbius strip topology ($E(k + 2\pi) = -E(k)$, $E(k + 4\pi) = E(k)$, gapless
    real-part merger at $k = \pi$, and eigenvector exchange $\Phi_\pm(0)\cdot\Psi_\pm(2\pi) = 0$)
    in the Möbius metallic phase $e^{-\theta} < |\kappa| < 1$.
  - Gauge invariance modulo $2\pi$ (`zakPhase2Pi_gauge_invariant`, `zakPhase4Pi_gauge_invariant`)
    and quantized bi-orthonormal Pancharatnam–Zak phases: $\gamma_\pm(2\pi) = 0$ for
    $|w| < v e^{-\theta}$, $\gamma_\pm(2\pi) = \pi$ for $|w| > v$, and $\gamma(4\pi) = \pi$ for
    $v e^{-\theta} < |w| < v$.
- [`Papers/arxiv_2011_06947/FloquetDriven.lean`](Papers/arxiv_2011_06947/FloquetDriven.lean):
  - Time-periodicity $H_D(t + 2\pi/\Omega) = H_D(t)$, spatial translation invariance
    $[T(a), H_D(t)] = 0$ at $l = 1$, and quasienergy integer-harmonic shifts
    $\varepsilon_\alpha(k) \mapsto \varepsilon_\alpha(k) + m\Omega$ under
    $u_\alpha(k,t) \mapsto e^{i m \Omega t} u_\alpha(k,t)$.
  - Exact Sambe–Fourier matrix elements $\langle\!\langle m' | \mathcal{H}_k(t) | m \rangle\!\rangle$
    expressed via Bessel functions $J_{m - m'}(A_0)$ and $J_{m' - m}(A_0)$
    (`sambe_floquetBloch_matrix_elements`) and the Eq. (30) off-diagonal witness
    (`floquetBlochBlock_off_diagonal_v_discrepancy`).
  - High-frequency diagonal block identification $\mathcal{H}_0(k) = H_{v, w J_0(A_0), \theta}(k)$,
    quantized driven geometric phases (`effFloquet_zakPhase2Pi_trivialInsulator`,
    `effFloquet_zakPhase2Pi_nontrivialInsulator`, `effFloquet_zakPhase4Pi_mobiusMetal`),
    driving-amplitude phase transitions (`driving_amplitude_induces_all_three_phases`), and
    negative-lobe phase witness (`effFloquet_negative_lobe_phase_witness`).
  - Low-frequency adiabatic regime: instantaneous Bloch Hamiltonian $H(k + A(\varphi))$ and
    invariance of the bi-orthonormal Pancharatnam–Zak geometric phases under wavevector shifts
    (`adiabatic_zakPhase_invariant`).
