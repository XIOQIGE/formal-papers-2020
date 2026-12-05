# Excitable Networks for Finite State Computation with Continuous Time Recurrent Neural Networks

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`)
of Peter Ashwin and Claire M. Postlethwaite, *"Excitable Networks for Finite State Computation with
Continuous Time Recurrent Neural Networks"* (`arXiv:2012.04129v1`, submitted 2020-12-07; compiled
TeX source `ctrnn_biocyb_resubmission.tex`).

## Scope & Results Formalized

All declarations live in `namespace Papers.arxiv_2012_04129` and are built directly on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Digraph V`, `Flow ℝ X`, `Flow.stableSet`,
`EuclideanSpace ℝ (Fin N)`, `Matrix (Fin N) (Fin N) ℝ`, `MeasureTheory.volume`):

1. **Admissible Directed Graphs & Excitable Networks (`Papers/arxiv-2012.04129/ExcitableNetwork.lean`)**
   - `HasNoDeltaCliques`, `IsAdmissibleGraph` (loopless, oriented, `Δ`-clique-free), `IsSinkFree`,
     and adjacency-matrix equivalences (`isLoopless_iff_adjMatrix`, `isOriented_iff_adjMatrix`,
     `hasNoDeltaCliques_iff_adjMatrix`).
   - `IsStableEquilibrium`, `HasExcitableConnection`, `connectionThreshold`,
     `connectionThreshold_nonneg`, `excitableNetwork` ($\Sigma_E$), forward invariance
     (`isForwardInvariant_excitableNetwork`), and directional / bidirectional / almost-complete
     graph realization (`IsRealisingNetwork`, `IsBidirectionalRealisingNetwork`,
     `not_isBidirectionalRealisingNetwork_of_nonedge_connection`, `IsAlmostCompleteRealisation`).

2. **CTRNN Model, Flows & Coordinate Transformation (`Papers/arxiv-2012.04129/CTRNN.lean`)**
   - Smooth logistic activation `phiS`, inverse `phiSInv`, and piecewise-affine activation `phiP`
     with full derivative, monotonicity, asymptotic, and Lipschitz APIs.
   - CTRNN weight matrices (`ctrnnWeight`, `ctrnnWeightEdge`), global Lipschitz flows (`ctrnnFlow`),
     and smooth coordinate transformation $J_i = \phi_S(y_i)$ to $(0, 1)^N$ (`ctrnnJField`,
     `hasDerivAt_phiS_ctrnn`, `ctrnnField_phiS_eq_zero_iff_ctrnnJField_eq_zero`).

3. **Main Realisation Theorem (`Papers/arxiv-2012.04129/MainTheorem.lean`)**
   - `theorem_main` (Theorem 1): for every admissible directed graph `G` on
     `Fin N` and every amplitude $0 < \delta < 1/2$, constructs explicit activation parameters
     $\varepsilon = \delta / 8$, $\theta = 1/2$ and a nonempty open parameter set
     `excitableParamOpen` $\subseteq \mathbb{R}^6$ around `defaultParams` such that every parameter
     tuple in `excitableParamOpen` realizes `G` as an excitable network of amplitude $\delta$
     around the linearly stable single-active equilibria `equilibriumVec G p k` (with
     `-ContinuousLinearMap.id` Fréchet derivative proved in `hasFDerivAt_ctrnnField_equilibriumVec`).

4. **Planar Non-Connection Property (`Papers/arxiv-2012.04129/PlanarNonConnection.lean`)**
   - `no_planar_connection_of_not_adj` (Appendix B.2): for $\theta = 1/2$
     and $0 < \delta < 1/4$, whenever $\neg G.\mathrm{Adj}\ k\ l$, no perturbation within distance
     $\delta$ in the $(y_k, y_l)$ coordinate plane leaves the basin of $\xi_k$.

5. **Two-Node Smooth-Activation Bifurcation Analysis (`Papers/arxiv-2012.04129/TwoNodeNullclines.lean`, `Papers/arxiv-2012.04129/TwoNodeNullclineInverses.lean`, `Papers/arxiv-2012.04129/SmoothSaddleNodeBounds.lean`, `Papers/arxiv-2012.04129/SmoothSaddleNode.lean`, `Papers/arxiv-2012.04129/SmoothBifurcationSmallEta.lean`, `Papers/arxiv-2012.04129/SmoothBifurcation.lean`)**
   - Nullcline monotonicity, asymptotic expansions of $x_-(\varepsilon)$, $x_+(\varepsilon)$, and
     $g(x_-(\varepsilon))$, and $O(\varepsilon^n)$ proximity of the upper-branch intersection
     `exists_J1_nullcline_xMinus_isBigO_pow` (Section 3.1).
   - `lemma_wpsn` (Lemma 1, Eq. (18)), `twoNodeJField_fderiv_det_eq_zero_iff`,
     and `lemma_wpsn_fderiv_det`: existence of the saddle-node parameter $w_p^{\mathrm{SN}}(\varepsilon)$
     with $w_p^{\mathrm{SN}}(\varepsilon) = \varepsilon \log \varepsilon + \theta - \varepsilon(1 + \log w_s) + \varepsilon^2 / w_s + O(\varepsilon^3)$ and vanishing 2D Fréchet Jacobian determinant.
   - `lemma_sneq` (Lemma 2) and `lemma_sneq_of_eta_le_sq`: existence of the equilibrium
     pair $(J_1^\pm, J_2^\pm)$ at $w_p = w_p^{\mathrm{SN}}(\varepsilon) - \eta$ with
     $J_2^\pm = \varepsilon / w_s \pm \sqrt{2 \eta \varepsilon} / w_s + O(\eta + \varepsilon^2)$
     (and $O(\varepsilon^2)$ when $\eta \le K \varepsilon^2$).

6. **Network Examples, Kirk–Silber Interior Equilibria & Conjecture 1 (`Papers/arxiv-2012.04129/ExamplesAndConjecture.lean`, `Papers/arxiv-2012.04129/KirkSilberEquilibria.lean`)**
   - Three-vertex cycle `threeCycleGraph` (Eq. (19), Section 3.2) and
     $\mathbb{Z}_3$-equivariance (`threeNodeField_cyclic_shift`).
   - Four-node Kirk–Silber network `kirkSilberGraph` (Eqs. (20)–(21),
     Section 3.3), interior nullcline characterizations (`kirkSilberSubsystemField_eq_zero_iff_nullclines`,
     `kirkSilberField_eq_zero_iff_nullclines`), 3D subsystem single-active and co-active interior
     equilibria (`exists_kirkSilber_sub3_singleActive_equilibria`,
     `exists_kirkSilber_sub3_coactive_equilibrium`), 4D single-active and vertex-3 saddle-node
     unfoldings (`exists_kirkSilber_singleActive_equilibria`,
     `exists_kirkSilber_vertex3_equilibria`), lifted `y`-coordinate CTRNN equilibria on
     `EuclideanSpace ℝ (Fin 4)` (`exists_kirkSilber_ctrnnField_equilibria`), and transverse
     suppression of co-active states when $w_s + \max(0, w_{p_3}) + w_t / 2 \le \theta$ with
     $w_t \le 0$ (`not_exists_kirkSilber_sub3_coactive_of_wt_lt`).
   - Concrete 16-edge ten-node sink-free admissible network `tenNodeGraph` (Figure 9,
     Section 3.4), explicit 5-cycle `tenNodeGraph_five_cycle`, and
     realization `tenNode_exists_realisingNetwork`.
   - Conjecture 1 (Section 4) formalized as the predicate
     `almostCompleteRealisationConjecture : Prop` (not assumed by any theorem in this module).

7. **Formalization notes & Counterexamples (`Papers/arxiv-2012.04129/ErrataCounterexamples.lean`, `Papers/arxiv-2012.04129/DiamondCounterexample.lean`, `## Formalization Notes`)**
   - Compiling counterexamples and boundary estimates documenting minor sign and remainder
     discrepancies in `arXiv:2012.04129v1` (`no_twoNode_equilibrium_above_wpSN`,
     `sneq_sublinear_eta_error_not_O_eps_sq`, `appendixB1_yl_deriv_bounds`), plus the explicit
     5-node off-plane CTRNN counterexample to Appendix A's bidirectional realization definition
     (`diamondCycleGraph`, `diamondPerturbedState`,
     `diamondCycleGraph_counterexample_bidirectional`).

## Verification

- Umbrella entry point: `Papers/arxiv-2012.04129.lean` (`Papers.arxiv_2012_04129`).
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
  `sorry`s and zero non-standard axioms.

## Formalization Notes

This document records minor typographical and asymptotic discrepancies identified during the
Lean 4 formalization (under standard Lean axioms) of Peter Ashwin and Claire M. Postlethwaite,
*"Excitable Networks for Finite State Computation with Continuous Time Recurrent Neural Networks"*
(`arXiv:2012.04129v1`, submitted 2020-12-07; compiled TeX source
`ctrnn_biocyb_resubmission.tex`), together with the repaired
statements and compiling counterexamples in `Papers/arxiv-2012.04129/ErrataCounterexamples.lean`
and `Papers/arxiv-2012.04129/DiamondCounterexample.lean`.

---

### 1. Saddle-Node Unfolding Remainder and Sign (`arXiv:2012.04129v1`, Lemma 2, Section 3.1 lines 437–442 & Section 3.3 line 566)

### Discrepancies in Source (`arXiv:2012.04129v1`)

1. **Remainder term when $\eta$ is not $O(\varepsilon^2)$ (`arXiv:2012.04129v1`, Section 3.1, lines 437–442)**:
   Lemma 2 sets $w_p = w_p^{\mathrm{SN}} - \eta$ with $0 < \eta \ll \varepsilon / 4$
   and writes
   $$J_2^\pm = \frac{\varepsilon}{w_s} \pm \frac{\sqrt{2 \eta \varepsilon}}{w_s} + O(\varepsilon^2).$$
   In line 445, $g''(x_-) = -w_s^2 / \varepsilon + 2 w_s + O(\varepsilon)$ and the higher-order
   logarithmic expansion yields
   $$J_2^\pm - x_- = \pm \frac{\sqrt{2 \eta \varepsilon}}{w_s} \left(1 + \frac{\varepsilon}{w_s} + O(\varepsilon^2)\right) + O(\eta + \varepsilon^2),$$
   with the quadratic/logarithmic correction in $u = \sqrt{2 \eta / \varepsilon}$ contributing at
   order $\Omega(\eta)$ (for example, when $\eta = c \varepsilon$ scales linearly with $\varepsilon$,
   the cross-term is $\pm (\sqrt{2 c} / w_s^2) \varepsilon^{3/2} \gg \varepsilon^2$, and even for the
   genuinely sublinear scaling $\eta(\varepsilon) = \varepsilon \sqrt{\varepsilon} = o(\varepsilon / 4)$
   the cubic $\log(1+u)$ correction produces a deviation of order $\Omega(\varepsilon^{7/4}) \gg \varepsilon^2$).
   Thus the uniform remainder bound across $0 < \eta < c \varepsilon$ is $O(\eta + \varepsilon^2)$
   rather than $O(\varepsilon^2)$; when $\eta = O(\varepsilon^2)$ ($\eta \le K \varepsilon^2$), the
   $O(\varepsilon^2)$ remainder holds.

2. **Sign of $\eta$ in the Kirk–Silber unfolding (`arXiv:2012.04129v1`, Section 3.3, line 566)**:
   Line 566 states that for $w_p = w_p^{\mathrm{SN}} + \eta$ with $0 < \eta < \varepsilon / 4$, equilibria
   exist near $(1, \varepsilon / w_s \pm \sqrt{2 \eta \varepsilon} / w_s, 0, 0)$. Because the
   saddle-node branch exists for $w_p < w_p^{\mathrm{SN}}$ (as in Section 3.1, line 438,
   $w_p = w_p^{\mathrm{SN}} - \eta$), increasing $w_p$ above $w_p^{\mathrm{SN}}$ destroys the equilibrium pair.

### Repair & Counterexamples

- `Papers.arxiv_2012_04129.lemma_sneq` proves the sharp uniform remainder bound
  $|J_2^\pm - (\varepsilon / w_s \pm \sqrt{2 \eta \varepsilon} / w_s)| \le C (\eta + \varepsilon^2)$
  for $0 < \eta < c \varepsilon$, and `Papers.arxiv_2012_04129.lemma_sneq_of_eta_le_sq`
  recovers $O(\varepsilon^2)$ when $\eta \le K \varepsilon^2$.
- `Papers.arxiv_2012_04129.sneq_sublinear_eta_error_not_O_eps_sq` proves that at the paper's
  smooth default parameters (`smoothDefaultParams`: $\theta = 1/2$, $w_s = 1$, $w_m = -7/10$) with
  the genuinely sublinear step $\eta(\varepsilon) = \varepsilon \sqrt{\varepsilon}$ satisfying
  $\eta(\varepsilon) / (\varepsilon / 4) \to 0$ as $\varepsilon \to 0^+$, the deviation of $J_2^+$
  from $\varepsilon / w_s + \sqrt{2 \eta \varepsilon} / w_s$ has order $\Omega(\varepsilon^{7/4})$,
  so no uniform $C \varepsilon^2$ remainder bound holds as $\varepsilon \to 0^+$.
- `Papers.arxiv_2012_04129.no_twoNode_equilibrium_above_wpSN` proves that for $0 < \theta < w_s$,
  any $w_m \in \mathbb{R}$, and $w_p = w_p^{\mathrm{SN}}(\varepsilon) + c \varepsilon$ ($c > 0$), no
  equilibrium exists in $(x_+(\varepsilon), 1) \times (0, x_+(\varepsilon))$ for small $\varepsilon > 0$.

---

### 2. Direction of Inequality for $\dot{y}_l$ on $y_l = \theta + \delta / 4$ (`arXiv:2012.04129v1`, Appendix B.1, line 1053)

### Discrepancy in Source (`arXiv:2012.04129v1`)

In Appendix B.1 (line 1053), along the lower boundary $y_l = \theta + \delta / 4$ of
$\mathcal{S}_{kl}$ ($0 < \delta < 1/2$, $\theta = 1/2$, $w_s = 1$, $w_p = \theta - \delta / 2$),
the text prints
$$\dot{y}_l = w_s - \theta - \frac{\delta}{4} + \left(\theta - \frac{\delta}{2}\right) \phi_P(y_k) > w_s - \frac{3\delta}{4}.$$
Since $\theta - \delta / 2 > 0$ and $0 \le \phi_P(y_k) \le 1$, $w_s - 3\delta / 4$ is the
**upper** bound (attained when $\phi_P(y_k) = 1$), whereas the **lower** bound is
$w_s - \theta - \delta / 4 = 1/2 - \delta / 4 > 0$ (attained when $\phi_P(y_k) = 0$).

### Repair & Verification

- `Papers.arxiv_2012_04129.appendixB1_yl_deriv_bounds` proves the exact two-sided inequality
  $$w_s - \theta - \frac{\delta}{4} \le -y_l + w_s + w_p \phi_P(y_k) \le w_s - \frac{3\delta}{4}$$
  together with $0 < -y_l + w_s + w_p \phi_P(y_k)$, confirming that the proof's conclusion
  $\dot{y}_l > 0$ remains valid.

---

### 3. Directional vs. Bidirectional Graph Realisation (`arXiv:2012.04129v1`, Appendix A, line 841 vs. Theorem 1)

### Discrepancy in Source (`arXiv:2012.04129v1`)

Appendix A (line 841) defines $\Sigma_E$ to realize $G$ if there is an edge from $v_i$ to $v_j$
"if only if" there is an excitable connection from $\xi_i$ to $\xi_j$, whereas Theorem 1
and Appendix B.2 (line 1076) establish excitable connections for every edge
$(k, l)$ of $G$ and rule out planar non-edge perturbations, explicitly noting that general
off-plane non-edge connections in $B_\delta(\xi_k)$ are not excluded.

### Repair & Counterexample

- `Papers.arxiv_2012_04129.IsRealisingNetwork` formalizes the directional realization established
  by `theorem_main`, `Papers.arxiv_2012_04129.IsBidirectionalRealisingNetwork` formalizes the
  stronger bidirectional predicate of Appendix A, and
  `Papers.arxiv_2012_04129.not_isBidirectionalRealisingNetwork_of_nonedge_connection` proves that
  any non-edge excitable connection violates `IsBidirectionalRealisingNetwork`.
- `Papers.arxiv_2012_04129.diamondCycleGraph_counterexample_bidirectional`
  (`Papers/arxiv-2012.04129/DiamondCounterexample.lean`) exhibits an explicit 5-vertex admissible
  sink-free directed graph `diamondCycleGraph` (`0 → 1, 0 → 2, 1 → 3, 2 → 3, 3 → 4, 4 → 0`) at
  threshold $\delta = 1/5$ under Theorem 1's canonical parameters
  `defaultParams (1 / 5) ∈ excitableParamOpen (1 / 5)`: the piecewise-affine CTRNN flow directionally
  realizes `diamondCycleGraph` (`IsRealisingNetwork`), yet the symmetric off-plane perturbation
  `diamondPerturbedState` $= (1, 53/100, 53/100, 0, -3/5) \in B_{1/5}(\xi_0)$ converges to $\xi_3$,
  witnessing `HasExcitableConnection Φ (ξ 0) (ξ 3) (1 / 5)` across the non-edge
  `¬ diamondCycleGraph.Adj 0 3` and falsifying `IsBidirectionalRealisingNetwork Φ S diamondCycleGraph (1 / 5) ξ`
  for every invariant set `S`.

## Source & Attribution

- **Title**: *Excitable Networks for Finite State Computation with Continuous Time Recurrent Neural Networks*
- **Author(s)**: Peter Ashwin, Claire M Postlethwaite
- **Copyright**: Copyright © 2020 Peter Ashwin, Claire M Postlethwaite (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.04129 (`arXiv:2012.04129v1`, submitted 2020-12-07; `arXiv:2012.04129`); arXiv math.DS (2020), compiled TeX file `ctrnn_biocyb_resubmission.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint, with minor typographical discrepancies documented in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original authors or copyright holders is implied.
