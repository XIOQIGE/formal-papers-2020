# Recursive Methods for Some Problems in Coding and Random Permutations

Lean 4 formalization of Ghurumuruhan Ganesan, *"Recursive methods for some problems in coding and
random permutations"*, `arXiv:2012.10896v1` (`arXiv:2012.10896v1`, 2020-12-20).

## Formalization Notes

The notes below record one minor statement discrepancy encountered when formalizing Ghurumuruhan
Ganesan, *"Recursive methods for some problems in coding and random permutations"*,
`arXiv:2012.10896v1` (`arXiv:2012.10896v1`, 2020-12-20). All main theorems and corollaries of the
paper hold unconditionally as stated.

### 1. Duplicate Coordinates in the Intermediate Reach Bound $L(w, \mathcal{C}) \le \Delta(w)$

- **Source location**: `main.tex` (`arXiv:2012.10896v1`),
  Section 2, paragraph following equation `(2.2)` (, lines
  273–277), and intermediate steps `(2.6)` / `(2.8)` (, , lines
  321–341).
- **Note**: After defining the reach $\mathcal{F}_{\mathcal{U}} \subseteq \{1, \dots, n\}
  \setminus \mathcal{U}$ of a coordinate set $\mathcal{U}$ of size $w$ and $L(w, \mathcal{C}):=
  \max_{\#\mathcal{U} = w} \#\mathcal{F}_{\mathcal{U}}$, the prose states that $L(w, \mathcal{C})
  \le \Delta(w)$ for every $w \ge 1$, where $\Delta(w) = q^w$ if $\mathcal{C}$ is linear and
  $\Delta(w) = q^{q^w}$ otherwise. Because $q^{q^w}$ (respectively $q^w$) bounds the number of
  distinct maps $\mathcal{A}^w \to \mathcal{A}$ (respectively linear functionals $F^w \to F$),
  multiple coordinate positions $j \in \{1, \dots, n\} \setminus \mathcal{U}$ that take identical
  values across all codewords in $\mathcal{C}$ share the same recovery map and can each belong to
  $\mathcal{F}_{\mathcal{U}}$ simultaneously (cf. M. Forbes and S. Yekhanin, *Discrete Mathematics*
  **324** (2014), 78–84, Lemma 2.2, where identical coordinates are identified before counting).
  Also, in the iterative step of the proof of Theorem 1 (lines 327 and 331), intersecting the
  locality set $\mathcal{T}_{\mathcal{P}}$ with $\mathcal{R}_1 \subseteq \Theta$ omits any helper
  coordinates of $\mathcal{T}_{\mathcal{P}}$ lying outside $\Theta$; taking
  $\mathcal{T}_{\mathcal{P}} \setminus (\mathcal{I}_{\le s} \cup \mathcal{J}_s)$ instead retains
  all fresh helper coordinates while preserving the cardinality bound $\le r$.
- **Lean counterexample**: `Papers.arxiv_2012_10896.exists_linearNKCode_maxReachCard_gt_reachCap`
  in `Papers/arxiv_2012_10896/LocallyRecoverable.lean` constructs a $(9, 2)$ binary linear code over
  $\mathbb{F}_2$ ($q = 2$, $n = 9 \ge k = 2 \ge 1$) with full $(2, 2)$-local correction capability
  and minimum Hamming distance $3$ (repeating the first message bit six times and the second message
  bit three times). At $w = 1$, taking $\mathcal{U} = \{0\}$ determines the five remaining copies of
  the first bit, so $L(1, \mathcal{C}) = 5$, exceeding both $\Delta_{\mathrm{lin}}(1) = 2^1 = 2$ and
  $\Delta_{\mathrm{nonlin}}(1) = 2^{2^1} = 4$.
- **Amended statements and impact on Theorem 1**:
  1. **Unconditional functional reach bounds**:
     `Papers.arxiv_2012_10896.natCard_image_coordReach_le_nonlinearReachCap` and
     `Papers.arxiv_2012_10896.natCard_image_coordReach_le_linearReachCap` prove unconditionally
     that the number of *distinct induced coordinate functionals* $\{c \in \mathcal{C} \mapsto c_j
     \mid j \in \mathcal{F}_{\mathcal{U}}\}$ is at most $q^{q^w}$ (and at most $q^w$ for linear
     codes).
  2. **Position-count reach bounds under distinct coordinates**:
     `Papers.arxiv_2012_10896.maxReachCard_le_nonlinearReachCap` and
     `Papers.arxiv_2012_10896.maxReachCard_le_linearReachCap` prove $L(w, \mathcal{C}) \le
     \Delta(w)$ whenever no two distinct coordinate positions agree on all codewords of
     $\mathcal{C}$ (`HasPairwiseDistinctCoords`).
  3. **Theorem 1 holds unconditionally**:
     `Papers.arxiv_2012_10896.hammingMinDist_le_of_hasPartialLocalCorrection` and
     `Papers.arxiv_2012_10896.hammingMinDist_le_of_linear_hasPartialLocalCorrection` prove the
     paper's main minimum-distance bound $d(\mathcal{C}) \le n - k + 1 - T \cdot \tau$ in full
     generality *without* assuming `HasPairwiseDistinctCoords` (if an early iteration exhausts
     $\Theta \setminus (\mathcal{I}_{\le s} \cup \mathcal{F}_{\mathcal{I}_{\le s}})$ to fewer than
     $\tau$ coordinates, either $\#\mathcal{F}_{\mathcal{I}_{\le s}} \ge T \cdot \tau$ gives the
     Singleton reduction immediately or coordinate separation on $\Theta$ contradicts $\#\mathcal{C}
     = q^k$).

## Source & Attribution

- **Title**: *Recursive methods for some problems in coding and random permutations*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2020 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10896 (`arXiv:2012.10896v1`, `arXiv:2012.10896v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

All definitions, explicit examples, intermediate conditioning lemmas, theorems, and corollaries in
the compiled preprint (`arXiv:2012.10896v1`, Sections 2–4; Section 1 is a narrative introduction)
are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero external axiom assumptions and zero open-conjecture hypotheses. All paper-specific
declarations reside inside `namespace Papers.arxiv_2012_10896`.

## Section-to-Module Mapping

| Paper section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2012_10896.lean` | Re-exports all paper modules (`Papers.arxiv_2012_10896`). |
| Section 2 | `Papers/arxiv_2012_10896/LocallyRecoverable.lean` | $(n, k)$-codes (`IsNKCode`, `IsLinearNKCode`), coordinate determination and reach (`DeterminesCoord`, `coordReach`, `maxReachCard`), $(\Theta, \tau, r)$-partial local correction (`HasPartialLocalCorrection`, `HasFullLocalCorrection`), the $(k + \binom{k}{3} + 1, k)$ binary triple-parity plus overall-parity code for $k \ge 10$ (`tripleParityCode`, `hasPartialLocalCorrection_tripleParityCode`, `not_determinesCoord_last_tripleParityCode`), functional and distinct-coordinate reach bounds (`natCard_image_coordReach_le_nonlinearReachCap`, `natCard_image_coordReach_le_linearReachCap`, `maxReachCard_le_nonlinearReachCap`, `maxReachCard_le_linearReachCap`) alongside a $(9, 2)$ duplicate-coordinate counterexample (`exists_linearNKCode_maxReachCard_gt_reachCap`), and unconditional recursive minimum-distance bounds $d(\mathcal{C}) \le n - k + 1 - T \cdot \tau$ (`hammingMinDist_le_of_hasPartialLocalCorrection`, `hammingMinDist_le_of_linear_hasPartialLocalCorrection`). |
| Section 3 | `Papers/arxiv_2012_10896/LatticeRepresentative.lean` | $d$-dimensional integer boxes $\mathcal{S}(m) = \{1, \dots, m\}^d$ (`latticeBox`), additive set weights (`setWeight`), uniform weight extrema $1 = \inf_m \min_v w(v) \le \sup_m \max_v w(v) = \beta$ (`HasWeightBounds`), $\varepsilon$-representative codes (`IsEpsRepresentativeCode`, `minRepCodeSize`), finite-$m$ bounds $m^d(1 - \varepsilon) \le b_m \le m^d(1 - \varepsilon / \beta) + 1$ (`minRepCodeSize_bounds`), block-tiling subadditivity (`minRepCodeSize_le_div_pow_mul_add_sub`) and asymptotic density convergence $b_m / m^d \to \lambda \in [1 - \varepsilon, 1 - \varepsilon / \beta]$ under coordinatewise antitone weights (`IsCoordAntitoneWeight`, `tendsto_minRepCodeSize_div_pow_repCodeDensity`, `exists_tendsto_minRepCodeSize_div_pow`) for general $d \ge 1$, and the concentric shell-weight construction (`shellWeight`, $\beta = 2$). |
| Section 4 | `Papers/arxiv_2012_10896/RandomPermutations.lean` | Total cycle-orbit count $N_n(\pi)$ (`permCycleCount`, including fixed points as $1$-cycles and bridged to `Equiv.Perm.cycleType` via `permCycleCount_eq_cycleType_card_add_fixedPoints`), canonical and general probability-space uniform random permutations (`PermSampleSpace`, `uniformPermMeasure`, `IsUniformRandomPerm`), conditioning on the first cycle length $L_1$ (`firstCycleLen`, `prob_firstCycleLen_eq`, `inducedRemPerm`, `cond_inducedRemPerm_eq`), raw cycle moment recursion $\mu_{n,s} = 1 + \frac{1}{n}\sum_{r=1}^s \sum_{j=1}^{n-1} \binom{s}{r} \mu_{j,r}$ (`cycleMoment_recursion`, `integral_permCycleCount_pow_eq_recursion`), and recursive equations, closed forms, and uniqueness for the mean $H_n$ and variance $H_n - \sum_{i=1}^n i^{-2}$ (`cycleMean_recursion`, `cycleMean_eq_harmonicSum`, `eq_harmonicSum_iff_mean_recursion`, `variance_permCycleCount_eq_cycleVar`, `cycleVar_recursion`, `cycleVar_eq_cycleVarSeq`, `eq_cycleVarSeq_iff_var_recursion`). |

## Source Notes

See `## Formalization Notes` for details on the duplicate-coordinate qualification for
the Section 2 prose bound $L(w, \mathcal{C}) \le \Delta(w)$ (`exists_linearNKCode_maxReachCard_gt_reachCap`);
all main theorems and corollaries of the paper hold unconditionally as stated.
