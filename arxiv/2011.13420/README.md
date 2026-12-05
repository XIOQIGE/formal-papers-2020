# Hybrid Quantum-Classical Algorithms for Approximate Graph Coloring (`arXiv:2011.13420`)

Lean 4 (`v4.36.0`) formalization of Sergey Bravyi, Alexander Kliesch, Robert Koenig, and Eugene Tang, *"Hybrid quantum-classical algorithms for approximate graph coloring"* (`arXiv:2011.13420`, published in *Quantum* 6, 678, DOI `10.22331/q-2022-03-30-678`). All definitions, intermediate constructions, and main results are formalized and proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2011_13420`.

## Source & Attribution

- **Title**: *Hybrid quantum-classical algorithms for approximate graph coloring*
- **Author(s)**: Sergey Bravyi, Alexander Kliesch, Robert Koenig, Eugene Tang
- **Copyright**: Copyright © 2020 Sergey Bravyi, Alexander Kliesch, Robert Koenig, Eugene Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.13420 (`arXiv:2011.13420`); DOI: https://doi.org/10.22331/q-2022-03-30-678
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

This formalization builds directly on canonical `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier` interfaces without duplicating upstream carriers:

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.IsBipartite`, `SimpleGraph.edist`, `Matrix.unitaryGroup`, `Matrix.IsHermitian`, `Matrix.kroneckerMap`, `Polynomial`, `ZMod`, `NormedSpace.exp`, `Filter.Tendsto`, and real exponential/logarithmic analysis.
- **`Cslib` & `CslibFrontier`**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceRight` (`CslibFrontier.Foundations.Quantum.DensityMatrix`), and `Real.exp_neg_le_one_sub_add_sq_div_two` (`CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds`).
- **`TauCeti`**: `TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra` for finite-volume quantum-spin locality context.

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2011_13420` and are re-exported by `Papers/arxiv_2011_13420.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| MAX-$k$-CUT objective, bipartite exact cut $\mathrm{MC}_k(G) = nd/2$ (`main.tex:441-448, 530`) | `kCutCost`, `maxKCut`, `maxKCut_of_isRegularOfDegree_isBipartite` | `GraphDefs.lean` |
| Random $d$-regular and bipartite ensembles $\mathcal{G}_{n,d}$, $\mathcal{G}^{bi}_{n,d}$, $p$-local neighborhood $N_p(e)$, tree $T_{p,d}$, $n_{T_{p,d}}(G)$, $T$-typicality (`main.tex:530, 548-570`) | `RegularGraph`, `BipartiteRegularGraph`, `edgeNeighborhood`, `regularEdgeTree`, `isTreeNeighborhood`, `nonTreeEdgeCount`, `IsTTypical` | `GraphDefs.lean` |
| Generalized Pauli $X, Z$, cost Hamiltonian $C$ (`eq:costfunctionhamiltonian`), mixer $B(\beta)$ (`eq:Deltadef`), QAOA$_p$ state (`eq:psigammaqaoa`), energy, and approximation ratio $\alpha_p^{\mathrm{MC}_k}(G)$ (`main.tex:432-481`) | `pauliX`, `pauliZ`, `mixerB`, `costHamiltonian`, `maxKCutHamiltonian`, `qaoaUnitary`, `qaoaState`, `qaoaEnergy`, `maxQaoaEnergy`, `exists_qaoaEnergy_eq_maxQaoaEnergy`, `qaoaApproxRatio` | `Defs.lean` |
| RQAOA$_p$ correlation matrix $M_{i,j}(b)$, projector contraction $\Pi_{i,j}(b)\Pi_{j,h}(a-b)=\Pi_{i,j}(b)\Pi_{i,h}(a)$, single-variable elimination closure, maximum-energy preservation, and first-step $S_k$-symmetry (`main.tex:484-514`) | `rqaoaCorrelation`, `rqaoaCorrelation_nonneg`, `rqaoaCorrelation_le_one`, `rqaoaCorrelation_eq_one_iff`, `liftPairProj_mul_eq`, `eliminateCouplings`, `reconstructAssignment`, `costEnergy_reconstructAssignment`, `max_costEnergy_eliminate`, `liftPairProj_mul_costHamiltonian_eq_reduced`, `rqaoaCorrelation_maxKCut_eq_of_ne_zero` | `RQAOA.lean` |
| Light-cone locality of QAOA$_p$, universal tree energy $C_T(\theta)$ (`eq:universalbndctnb`), anglewise uniformity (`eq:gonetwotheta`), and optimal-energy uniformity (`eq:uniform_bound2`, `main.tex:574-601`) | `graphEdgeExpect_eq_edgeNeighborhood`, `graphEdgeExpect_eq_treeLocalExpect`, `abs_qaoaEnergy_sub_treeLocalExpect_le`, `abs_qaoaEnergy_sub_le`, `abs_qaoaEnergy_sub_lt_of_isTTypical`, `abs_maxQaoaEnergy_sub_lt_of_isTTypical` | `Locality.lean` |
| **Lemma 3.2** (`lem:tree`, `eq:dlevelA`, `eq:inequalitystatementlem`, `main.tex:553-567`): expected non-tree edges and high-probability $T$-typicality for $\mathcal{G}_{n,d}$ and $\mathcal{G}^{bi}_{n,d}$ | `expect_nonTreeEdgeCount_regular_le`, `prob_not_isTTypical_regular_le`, `expect_nonTreeEdgeCount_bipartite_le`, `prob_not_isTTypical_bipartite_le`, `lem_tree_regular`, `lem_tree_bipartite` | `TreeNeighborhoods.lean` |
| **Theorem 3.3** (`thm:sdp`, Coja-Oghlan Theorem 19, `main.tex:605-611`) and **Eq. (27)** (`eq:kcut_bound`, `main.tex:614`): exponential tail and expectation upper bound on $\mathrm{MC}_k(G)$ for $G \sim \mathcal{G}_{n,d}$ | `expect_exp_neg_monoPairsR_le`, `thm_sdp_maxKCut`, `thm_sdp_asymptotic`, `expect_maxKCut_le` | `MaxKCutConcentration.lean` |
| **Lemma 3.4** (`lem:typical_kcut`, `eq:inequalitytoprove`, `main.tex:617-649`): existence of a $T$-typical $d$-regular graph $G$ with $\mathrm{MC}_k(G) < \mathbb{E}[\mathrm{MC}_k] + n^{B'}$ | `lem_typical_kcut` | `RandomRegularBounds.lean` |
| **Theorem 3.1** (`thm:kcut_bound`, `main.tex:532-538`): high-probability upper bound $\alpha_p^{\mathrm{MC}_k}(G) < (1 - 1/k) + o_d(1) + o_n(1)$ on random bipartite $d$-regular graphs for $p < \frac{1}{2}\log_d n$ | `thm_kcut_bound` | `RandomRegularBounds.lean` |
| Section 4.1 general level-$1$ classical simulation algorithm: $\rho_{u,v}$, trace formula (`eq:rhouvbbetacomputation`), sequential local channels $\mathcal{E}_w$ (`eq:ewcomput`), and neighbor-only filtering (`main.tex:702-760`) | `reducedDensityTwoQudit`, `genQaoa1Expect_eq_trace`, `localChannel`, `simReducedDensity`, `simReducedDensity_eq_reducedDensityTwoQudit_diagonal`, `simReducedDensity_filter_interacting` | `ClassicalSim.lean` |
| Section 4.2 MAX-$k$-CUT Fourier representation (`eq:huvradj`, `eq:hpqrdef`, `eq:ftpiuvb`), diagonal Kraus decomposition (`eq:diagop`), two-step factored block conjugation, and $O(k^5(d_u + d_v))$ operation count (`main.tex:783-867`) | `fourierEdgeOp`, `couplingsToFourier`, `hHat_couplingsToFourier`, `exp_fourierEdgeOp_apply`, `krausDiag`, `localChannel_fourier_eq_kraus`, `blockLeftConj`, `blockRightConj`, `blockRightConj_blockLeftConj_eq`, `classicalSimOpCount`, `classicalSimOpCount_le` | `ClassicalSim.lean` |
| Appendix A MAX-$3$-CUT angle optimization without gradient descent: $X$-eigenbasis expansion (`eq:zzexpectidentity`), $E(\beta) = C + \mathrm{Re}\sum_a g_a e^{i(3\beta_a - \bar{\beta})}$, analytic elimination to $F''(z)$, degree-$4$ polynomial $p_f(z)$, and Section 5 time-reversal symmetry $\gamma \in [0,\pi]$ (`main.tex:899, 1009-1074`) | `twoQuditExpect_eq_sum_phiVec`, `twoQuditExpect_pauliZ_pair`, `energy3FromDensity_eq`, `range_linear_angle_map`, `angleObjectiveF1_le_F2`, `exists_angleObjectiveF1_eq_F2`, `anglePoly`, `anglePoly_natDegree_le_four`, `anglePoly_eval_unit_circle`, `angleObjectiveF2_eq_iff_anglePoly_eval_eq_zero`, `qaoaEnergy_time_reversal`, `exists_qaoaEnergy_one_eq_max_in_Icc_pi` | `AngleOptimization.lean` |
| Non-degenerate joint-hypothesis witnesses ($K_{3,3} \in \mathcal{G}^{bi}_{6,3}$, nonempty ensembles at $(n,d,k)=(144,3,3)$, and degree-$4$ `anglePoly` root witness) | `completeBipartite33`, `witness_K33_bipartite_regular`, `witness_ensembles_nonempty`, `witness_anglePoly_nondegenerate` | `RandomRegularBounds.lean` |

## Module Organization

- `Papers/arxiv_2011_13420.lean` — root export module importing all 14 submodules.
- `Papers/arxiv_2011_13420/GraphDefs.lean` — MAX-$k$-CUT graph definitions, $d$-regular and bipartite ensembles, edge neighborhoods, $T_{p,d}$, $T$-typicality, and finite uniform probability/expectation.
- `Papers/arxiv_2011_13420/Defs.lean` — qudit Pauli operators, $X$-eigenbasis mixer $B(\beta)$, $2$-local cost Hamiltonians, level-$p$ QAOA unitaries/states, and optimal approximation ratio.
- `Papers/arxiv_2011_13420/RQAOA.lean` — Section 2.2 correlation matrix, variable elimination, energy preservation, and first-step $S_k$-symmetry.
- `Papers/arxiv_2011_13420/AngleOptimization.lean` — Appendix A exact degree-$4$ angle optimization and Section 5 time-reversal symmetry.
- `Papers/arxiv_2011_13420/Locality.lean` — Section 3.2 light-cone locality and $T$-typical energy uniformity.
- `Papers/arxiv_2011_13420/ClassicalSim.lean` — Section 4 classical simulation of level-$1$ QAOA/RQAOA, diagonal Kraus operators, factored $O(k^5)$ conjugation, and operation count.
- `Papers/arxiv_2011_13420/ConfigurationModel.lean` — Bollobás configuration model for $\mathcal{G}_{n,d}$, $(2m-1)!!$ enumeration, exact $(d!)^n$ fibers, and $2$-switches.
- `Papers/arxiv_2011_13420/SwitchingBounds.lean` — explicit loop/parallel $2$-switch simplicity lower bound $\Pr[\text{simple}] \ge \frac{1}{2} e^{-d-d^2}$ and nonemptiness of $\mathcal{G}_{n,d}$.
- `Papers/arxiv_2011_13420/BipartiteConfig.lean` — bipartite configuration model (`Equiv.Perm (Fin m × Fin d)`), parallel-edge switching lower bound, and nonemptiness of $\mathcal{G}^{bi}_{2m,d}$.
- `Papers/arxiv_2011_13420/BipartiteTransfer.lean` — 2-coloring count bound for $d$-regular bipartite graphs and expectation transfer from $\mathcal{G}^{bi}_{2m,d}$ to fixed-bipartition graphs.
- `Papers/arxiv_2011_13420/TreeUnrolling.lean` — universal-cover unrolling of $N_p(e)$ into $T_{p,d}$ and deterministic bound $n_{T_{p,d}}(G) \le \sum_{r,\ell} 3d(d-1)^r c_\ell(G)$.
- `Papers/arxiv_2011_13420/TreeNeighborhoods.lean` — cycle first-moment bounds in the regular and bipartite configuration models and proofs of Lemma 3.2 (`lem_tree_regular`, `lem_tree_bipartite`).
- `Papers/arxiv_2011_13420/MaxKCutConcentration.lean` — Doob-potential exponential-moment concentration bound, Theorem 3.3 (`thm_sdp_maxKCut`, `thm_sdp_asymptotic`), and Eq. (27) (`expect_maxKCut_le`).
- `Papers/arxiv_2011_13420/RandomRegularBounds.lean` — Lemma 3.4 (`lem_typical_kcut`), Theorem 3.1 (`thm_kcut_bound`), and concrete non-degenerate witnesses.

## Formalization Notes

- **Mixer complex-conjugation remark (`main.tex:899`, `arXiv:2011.13420`)**: In Section 5, the authors state the correct $k = 3$ energy time-reversal symmetry $E((\beta_0,\beta_1,\beta_2),\gamma) = E((-\beta_0,-\beta_2,-\beta_1),-\gamma)$ and its consequence that the grid search may be restricted to $\gamma \in [0,\pi]$, while parenthetically writing $\overline{B((\beta_0,\beta_1,\beta_2))} = B((-\beta_0,-\beta_1,-\beta_2))$. Entrywise complex conjugation in fact maps $\ket{\phi_a} \mapsto \ket{\phi_{-a}}$ and therefore reverses the nonzero indices: $\overline{B(\beta)} = B(a \mapsto -\beta_{-a})$ (`Papers.arxiv_2011_13420.mixerB_conj_entrywise`), which directly yields the stated energy identity (`Papers.arxiv_2011_13420.qaoaEnergy_time_reversal`) and the $\gamma \in [0,\pi]$ domain reduction (`Papers.arxiv_2011_13420.exists_qaoaEnergy_one_eq_max_in_Icc_pi`). The parenthetical unswapped identity fails at $\beta = (0, \pi/2, 0)$ and entry $(0, 1)$, as witnessed under standard Lean axioms by `Papers.arxiv_2011_13420.mixerB_three_conj_ne_neg`.

## Scope and Modeling Notes

- **Fixed-degree vs. growing-degree quantification**: Theorem 3.3 (`thm_sdp_maxKCut`, `thm_sdp_asymptotic`) is proved uniformly for growing degree sequences $d = o(\sqrt{n})$ with universal constants $\lambda = 800, \zeta = 3$, matching `main.tex:605-611`. Lemma 3.2 (`lem_tree_regular`, `lem_tree_bipartite`), Lemma 3.4 (`lem_typical_kcut`), and Theorem 3.1 (`thm_kcut_bound`) are formalized for every fixed degree $d \ge 3$ as $n \to \infty$ (with explicit vanishing error $f(d) = 1600 / \sqrt{d} \to 0$ and all levels $p < \frac{1}{2}\log_d n$), matching the fixed-degree regime of Lemma 3.2 and the clarification in Section 5 (`main.tex:913`).
- **Typographical details in intermediate equations**: In `eq:ewcomput` (`main.tex:745`), the right-hand exponent prints $C_{u,v} + C_{v,w}$ rather than $C_{u,w} + C_{v,w}$ as described in the surrounding text (`main.tex:725, 744, 775`); `localChannel` uses the intended symmetric adjoint $e^{-i\gamma(C_{u,w}+C_{v,w})}$. Similarly, in the proof of Lemma 3.4 (`main.tex:638`), Markov's inequality is formalized with $\le$ rather than the printed $=$.
- **Numerical benchmarks**: Section 5 (`main.tex:869-991`) reports empirical experiments comparing QAOA$_1$, RQAOA$_1$, and Newman's algorithm on sampled graphs; the analytical properties stated in Section 5 (time-reversal symmetry and $\gamma \in [0,\pi]$ reduction) are formalized alongside all theoretical results of Sections 2–4 and Appendix A.
