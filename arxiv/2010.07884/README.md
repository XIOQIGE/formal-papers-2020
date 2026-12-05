# Window Processing of Binary Polarization Kernels (`arXiv:2010.07884v2`)

Lean 4 formalization of Grigorii Trofimiuk and Peter Trifonov, *"Window Processing of Binary
Polarization Kernels"* (`arXiv:2010.07884v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Window Processing of Binary Polarization Kernels*
- **Author(s)**: Grigorii Trofimiuk, Peter Trifonov
- **Copyright**: Copyright © 2020–2021 Grigorii Trofimiuk, Peter Trifonov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.07884 (`arXiv:2010.07884v2`, submitted 2020-10-15, updated 2021-04-06); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, corollaries, tables, worked examples, and algorithmic equivalence and
complexity proofs in Sections II--VI (along with Figures 1--3 and Tables I--IV) of
`arXiv:2010.07884v2` are formalized and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Section VII (*Numeric Results*) consists of empirical AWGN / BPSK simulation plots (BER/FER vs.
SNR, list size, and complexity) and experimental comparisons against external kernels; those
empirical simulation benchmarks lie outside formal theorem scope. The polarized-rate and
scaling-exponent values reported in Figure 1, Figure 3, and the prose of Sections I and VI
($E(K'_{16}) = E(K_{16}) = 0.51828$, $\mu(K'_{16}) = 3.346$, $\mu(K_{16}) = 3.45$,
$E(K_{32}) = 0.521936$, $\mu(K_{32}) = 3.417$) are metadata citations to earlier kernel-construction
papers (Trofimiuk & Trifonov, 2019), and the WP operation breakdown of $K'_{16}$ in Table I is
explicitly deferred by the paper (Section III-B) to Trofimiuk & Trifonov (2018). Ten statement and
index discrepancies found in `arXiv:2010.07884v2` are resolved with compiling counterexamples and
repaired theorems documented in [Formalization Notes](#formalization-notes).

## Module Directory

### Shared Prerequisites (`PaperLib.InformationTheory.Coding.PolarKernel.*`)

- `PaperLib/InformationTheory/Coding/PolarKernel/Basic.lean`: Mixed-radix Kronecker
  evaluation and invertibility (extending `Matrix.kroneckerPowerMat`), digit-reversal permutation
  $M^{(m)}$, polarizing transform $G_m = M^{(m)} K^{\otimes m}$, `IsPolarizationKernel`
  (verified on `InformationTheory.arikanKernel`), discrete-channel block likelihoods, subchannel
  probabilities $W_m^{(\phi)}$, max-log subchannel weights $\widetilde{W}_m^{(\phi)}$, bit LLRs,
  and the recursive decomposition (Eq. (1)).
- `PaperLib/InformationTheory/Coding/PolarKernel/Arikan.lean`: Even/odd decomposition of
  `polarTransformMatrix t` ($F_t$), min-sum node $Q$, check node $P$, path penalty $\tau$, Arıkan
  SC LLRs $S_t^{(i)}$, path scores $R_y(v_0^i)$ (Eqs. (5)--(9)), and ellipsoidal weight identity
  $E(v F_t, s) = \sum_i \tau(S_t^{(i)}, v_i)$.
- `PaperLib/InformationTheory/Coding/PolarKernel/MaxLogLLR.lean`: `polarApproxBitLLR` and its
  equivalence with `arikanLLR` and logarithmic `arikanPathScore` differences for $F_t$.

### Paper Formalization (`Papers/arxiv_2010_07884/`, `namespace Papers.arxiv_2010_07884`)

- `Papers/arxiv_2010_07884/WindowDecoding.lean`: Section III-A --- transition matrix $T = F_t K^{-1}$,
  column-tail map $\tau_\phi$, minimum-span matrix $\Theta$ (`minSpanMatrix`), and linear
  transition equations (Eqs. (10)--(13)).
- `Papers/arxiv_2010_07884/WindowTheorem.lean`: Sections III-B & III-C --- window horizon
  $h_\phi$, decoding windows $\mathcal{D}_\phi$, candidate path sets $\mathcal{Z}_\phi$ /
  $\mathcal{Z}_\phi^{(b)}$, Theorem 1 (`theoremWindow`, Eq. (14)), LLR window processing
  (`windowApproxBitLLR_eq_polarApproxBitLLR`, Eqs. (16)--(17)), and the repaired final-step
  nonzero penalty bound (`card_nonzero_last_scPathPenalty_le`).
- `Papers/arxiv_2010_07884/Kernels.lean`: Figure 1 ($K'_{16}$, $K_{16}$), Table I,
  Figure 3 ($K_{32}$), Table III, and kernel-level discrepancy witnesses (`kernelSkew2`,
  `empty_window_sign_counterexample`, `kernel16Prime_phase7_nonzero_tau_counterexample`).
- `Papers/arxiv_2010_07884/CommonSubexpressions.lean`: Section IV --- block partial sums
  $C_\lambda^{(j)}[\beta]$ (Eq. (18)), intermediate CSE LLRs $S_\lambda^{(j)}[\beta]$ (Eq. (19)),
  `getCSEPairs` (Algorithm 1), `computeCSEArray` (Algorithm 2), cross-phase CSE reuse, repaired
  complexity upper bounds, and Section IV discrepancy counterexamples.
- `Papers/arxiv_2010_07884/Improvements.lean`: Section V --- Eq. (20), Theorem 2
  (`scPathScore_eq_ellipsoidalWeight`), Corollary 1 (`scScoreOuter_twoAdicVal`), FHT expansion
  (Eq. (23)), recursive maximum array $M_i$ (`recMaxCompute`, Eqs. (24)--(25)), and repaired
  phase-maximum reuse (`max_reuse_branch_sup_eq`, `max_reuse_swapped_ab_counterexample`).
- `Papers/arxiv_2010_07884/Processing.lean`: Section VI-A --- Algorithm 3
  (`improvedWindowProcessingLLR`), soundness against `windowApproxBitLLR` and `polarApproxBitLLR`,
  repaired empty-window reduction, memory bounds $C_s + C_r + C_m$, CSE cardinality engines, and
  Arıkan SC operation counts.
- `Papers/arxiv_2010_07884/ProcessingComplexity.lean`: Section VI --- kernel-coupled Algorithm-3
  operation-count schedule (`wpPhaseOpCount`, with `wpStep1OpCount`/`wpStep4OpCount` scoped to
  phases with no free window variables strictly below $h_{\phi-1}$, exact for all phases of
  $K_{16}$ and $K_{32}$), CSE cardinality invariance and `+16`-shift theorems,
  $K_{32}$/$K_{16}$ phase $5$--$10$ and $21$--$26$ CSE isomorphisms, and non-increasing horizon
  prefix inclusions (`wpCandidatePrefixes_image_subset_of_horizon_succ`).
- `Papers/arxiv_2010_07884/ProcessingKernels.lean`: Sections VI-B & VI-C --- kernel-coupled
  Table II and total complexity $181 = 95 + 86$ for $K_{16}$; phase isomorphisms
  $5$--$10$ and $21$--$26$ (including CSE pair counts and `wpPhaseOpCount`), kernel-coupled
  Table IV, repaired phase-12 decomposition (Eq. (26)), total complexity $571 = 297 + 274$
  for $K_{32}$, and strict CSE inclusion witness `kernel16_phase10_to_11_cse_strict_subset`.
- `Papers/arxiv_2010_07884/Examples.lean`: Worked Examples 1--5 (Eqs. (15), (21)--(23)) and
  Figure 2 CSE diagram.

## Verification

Verified with Lean 4 (`v4.36.0`) using scoped checks:

- `lake build --no-ansi -q Papers_arxiv_2010_07884`

## Formalization Notes

Formalization notes recording discrepancies observed between the compiled LaTeX source of
Grigorii Trofimiuk and Peter Trifonov, *"Window Processing of Binary Polarization Kernels"*
(`arXiv:2010.07884v2`), and the verified Lean 4 statements proved under standard Lean axioms. Every
item below is accompanied by a compiling counterexample theorem and a proved repaired statement in
`Papers.arxiv_2010_07884`.

1. **Section III-B, Example 1 (Eq. (15)):**
   The parametrization of $\mathcal{Z}_6^{(u_6)}$ for $K'_{16}$ writes $v_9 = u_6 \oplus v_5$
   instead of $v_9 = u_5 \oplus v_6$ (following from $u_5 = v_6 \oplus v_9$ in Table I), and
   writes $|\mathcal{Z}_6| = 16$ instead of $|\mathcal{Z}_6^{(u_6)}| = 16$ and $|\mathcal{Z}_6| = 32$.
   - Counterexample: `Papers.arxiv_2010_07884.kernel16Prime_example_phase6_v9_typo_counterexample`
     (`Papers/arxiv_2010_07884/Examples.lean`).
   - Repaired statements: `kernel16Prime_example_phase6_path`,
     `kernel16Prime_example_phase6_branch`, `kernel16Prime_example_phase6_card`, and
     `kernel16Prime_example_phase6_theoremWindow`.

2. **Section III-C, final-step nonzero penalty bound:**
   The prose claims that among the $2^{|\mathcal{D}_\phi| + 1}$ paths in $\mathcal{Z}_\phi$, at
   most $2^{|\mathcal{D}_\phi|}$ have nonzero final penalty
   $\tau(S_t^{(h_\phi)}(v_0^{h_\phi - 1}, y_0^{l-1}), v_{h_\phi})$. This bound holds when
   $h_\phi = \omega_\phi$ (`h_\phi = \tau_\phi` when column tails are distinct), because then
   $v_{h_\phi}$ varies freely with $u_\phi$ while $v_0^{h_\phi - 1}$ is unchanged; however, when
   $h_\phi > \omega_\phi$, the coordinate $v_{h_\phi}$ is already determined by $v_0^{h_\phi - 1}$
   and does not toggle between the two branches.
   - Counterexample: `Papers.arxiv_2010_07884.kernel16Prime_phase7_nonzero_tau_counterexample`
     (`Papers/arxiv_2010_07884/Kernels.lean`), showing on $K'_{16}$ at phase $\phi = 7$
     ($h_7 = 10 > 3 = \tau_7$, $|\mathcal{D}_7| = 3$, $2^{|\mathcal{D}_7|} = 8$) that $9$ out of
     $16$ paths in $\mathcal{Z}_7(0^7)$ have nonzero final penalty.
   - Repaired statement: `card_nonzero_last_scPathPenalty_le` (`Papers/arxiv_2010_07884/WindowTheorem.lean`),
     proved under the sharp minimum-span hypothesis
     `windowHorizon T φ = (minSpanWindowVarIndex (minSpanMatrix T) φ).1` ($h_\phi = \omega_\phi$,
     which coincides with $h_\phi = \tau_\phi$ when column tails are distinct).

3. **Section IV-A, right-child LLR recurrence stride (Eqs. (18)--(19)):**
   The recurrence for $S_\lambda^{(j)}[\beta]$ writes the right-child offset as $\beta + N$ with
   $N = 2^\lambda$, whereas the block length of $C_\lambda^{(j)}[\beta]$ in Eqs. (18)--(19) is
   $M = 2^{t - \lambda}$, giving stride $\beta + M$. The two agree only when $\lambda = t/2$.
   - Counterexample: `Papers.arxiv_2010_07884.cseLLR_stride_N_counterexample`
     (`Papers/arxiv_2010_07884/CommonSubexpressions.lean`), exhibiting a discrepancy at $t = 3$,
     $\lambda = 1$, $j = 0$, $\beta = 0$ ($M = 4 \neq 2 = N$).
   - Repaired statements: `cseLLR_succ_even` and `cseLLR_succ_odd`.

4. **Section IV-C, Algorithm 2 (line 12) check-node index:**
   For odd $I$, Algorithm 2 writes "evaluate $\bar v_I$ using $\widehat{u}_0^{\phi - 1}$ as
   $\bar c$", whereas $\bar v_0^{I-1}$ has length $I$ (indices $0, \dots, I - 1$), making index $I$
   out of range; the odd-phase check-node recurrence (Eq. (6)) uses the last coordinate
   $(\bar v_0^{I-1})_{I-1}$ (matching $(C_\lambda^{(I)}[\beta])_{I-1}$ in Section IV-A).
   - Counterexample: `Papers.arxiv_2010_07884.computeCSEArray_index_I_counterexample`
     (`Papers/arxiv_2010_07884/CommonSubexpressions.lean`), at $t = 4$, $h = 9$, $\lambda = 4$,
     $I = 9$.
   - Repaired statements: `computeCSEArray`, `computeCSEArray_eq_cseLLR`, and
     `computeCSEArray_top_eq_arikanLLR`.

5. **Section IV-D, CSE reuse starting layer:**
   The prose sets $s' = \psi(h + 1)$ (the $2$-adic valuation of $h + 1$) and claims reuse of
   $X_\lambda$ on $\lambda \in [s']$ and recomputation on $s' \le \lambda \le t$. Because block
   indices are $\lfloor h / 2^{t - \lambda} \rfloor$, the invariant prefix layers are instead
   $\lambda < t - \psi(h + 1)$, and recomputation starts at $\lambda' = t - \psi(h + 1)$.
   - Counterexample: `Papers.arxiv_2010_07884.twoAdicVal_reuse_layer_counterexample`
     (`Papers/arxiv_2010_07884/CommonSubexpressions.lean`), at $t = 4$, $h = 7$ ($\psi(8) = 3$),
     showing $(h + 1) / 2^{4 - 2} = 2 \neq 1 = h / 2^{4 - 2}$ at $\lambda = 2 < \psi(8)$; and
     `kernel16_phase10_to_11_cse_strict_subset` (`Papers/arxiv_2010_07884/ProcessingKernels.lean`),
     witnessing strict CSE inclusion (`|X_3^{(11)}| = 2 < 4 = |X_3^{(10)}|`) at $K_{16}$
     phase $10 \to 11$.
   - Repaired statements: `getCSEPairs_subset_of_window_nonincreasing`,
     `computeCSEArray_eq_of_window_nonincreasing`, `getCSEPairs_eq_of_window_nonincreasing`
     (projection-equality specialization), `getCSEPairs_subset_of_window_increasing`,
     `computeCSEArray_eq_of_window_increasing`, `wpCandidatePrefixes_image_subset_of_horizon_succ`,
     and `wpCandidatePrefixes_subset_of_horizon_eq`.

6. **Section IV-D, straightforward WP complexity bound:**
   The cumulative upper bound writes a linear factor $|\mathcal{D}_\phi|$ instead of
   $2^{|\mathcal{D}_\phi|}$, giving $|\mathcal{D}_\phi| \cdot \sum_{\lambda = \lambda'}^t 2^{t - \lambda}$.
   - Counterexamples: `Papers.arxiv_2010_07884.cse_complexity_bound_empty_counterexample`
     ($|\mathcal{D}_\phi| = 0$, RHS $= 0 < 3 =$ LHS) and
     `Papers.arxiv_2010_07884.cse_complexity_bound_one_counterexample`
     ($t = 4$, $h = 4$, $|\mathcal{D}_\phi| = 1$, RHS $= 15 < 22 =$ LHS) in
     `Papers/arxiv_2010_07884/CommonSubexpressions.lean`.
   - Repaired statements: `sum_card_getCSEPairs_le` (with factor $2^{|\mathcal{D}_\phi|}$) and
     `card_getCSEPairs_le_min`.

7. **Section V-A, Example 4 FHT offset cancellation (Eqs. (17) and (23)):**
   For $K'_{16}$ at phase $\phi = 4$, the prose states that $\sum_{\beta=0}^3 |S_2^{(1)}[\beta]|$
   is constant across $\mathcal{Z}_4$ and cancels in Eq. (17). While this term cancels whenever
   the inner prefix $v_0^{3}$ is constant across the path set (as at phase $5$ of $K_{16}$), at
   phase $4$ of $K'_{16}$ the index $3$ lies in $\mathcal{D}_4 = \{3, 5, 6, 7\}$, so varying
   $v_3 \in \{0, 1\}$ changes $S_2^{(1)}[\beta]$.
   - Counterexample: `Papers.arxiv_2010_07884.kernel16Prime_example_phase4_abs_sum_counterexample`
     (`Papers/arxiv_2010_07884/Examples.lean`), exhibiting distinct sums $5$ and $1$ and showing
     that omitting $-\frac{1}{2}\sum_{\beta=0}^3 |S_2^{(1)}[\beta]|$ changes $\mathbf{S}_{1,4}$
     from $-4$ to $-5$.
   - Repaired / conditional cancellation statements: `scScoreOuter_block_sub_eq`,
     `example_fht_abs_sum_cancel_fixed_prefix`, and `kernel16_example_phase5_fht_abs_sum_const`.

8. **Section V-C, variable ordering in phase-maximum reuse:**
   When $h_{\phi+1} = h_\phi + 1$, the source selects $b \in \mathbb{F}_2$ first such that
   $\tau(S_t^{(h_\phi+1)}(\bar v_0^{h_\phi}, y), b) = 0$ and solves Eq. (13) with $u_{\phi+1} = b$
   for $v_{h_\phi+1} = a$, then concludes $R_y(\bar v_0^{h_\phi}.a) = R_y(\bar v_0^{h_\phi})$ and
   branch optimality over $\mathcal{Z}_{\phi+1}^{(b)}$. In fact the zero-penalty condition applies
   to the appended Arıkan bit $a = v_{h_\phi+1}$ ($\tau(S_t^{(h_\phi+1)}(\bar v_0^{h_\phi}, y), a) = 0$),
   from which $b = u_{\phi+1}$ is evaluated by Eq. (12) on $\bar v_0^{h_\phi}.a$.
   - Counterexample: `Papers.arxiv_2010_07884.max_reuse_swapped_ab_counterexample`
     (`Papers/arxiv_2010_07884/Improvements.lean`), constructing an explicit $4 \times 4$
     polarization kernel with distinct column tails and positive channel weights where the
     $b$-first / $a$-second choice gives $a \neq b$, $R_y(\bar v_0^{h_\phi}.a) = -19 \neq -1$, and
     $-19 < -2 = \max_{w \in \mathcal{Z}_{\phi+1}^{(b)}} R_y(w)$.
   - Repaired statement: `max_reuse_branch_sup_eq` (with $a$ chosen first so penalty is zero and
     $b = u_{\phi+1}$ determined from $\bar v_0^{h_\phi}.a$).

9. **Section VI-A, empty-window reduction:**
   The prose claims that $\mathcal{D}_\phi = \emptyset$ implies window processing reduces to
   Arıkan SC decoding $\mathbf{S}_{1,\phi} = S_t^{(h_\phi)}$. Two caveats are required: first,
   $\mathcal{D}_\phi = \emptyset$ is equivalent to $h_\phi = \phi$ (since
   $|\mathcal{D}_\phi| = h_\phi - \phi$), so excluding tail phases where an earlier horizon
   already reached $\phi$ (such as phase $10$ of $K_{16}$, where $h_{10} = 10$ and
   $\mathcal{D}_{10} = \emptyset$ while $h_9 = 10$ and $\omega_{10} = 7 < 10$) requires the
   stronger condition $h_\psi < \phi$ for all $\psi < \phi$ (equivalently $\omega_\phi = \phi$
   when column tails are distinct); second, when $v_\phi = u_\phi \oplus c$ has a nonzero affine
   offset $c$ from earlier symbols,
   $\mathbf{S}_{1,\phi} = (-1)^c S_t^{(\phi)}(v_0^{\phi - 1}, y)$ picks up the sign $(-1)^c$.
   - Counterexamples: `Papers.arxiv_2010_07884.empty_window_sign_counterexample`
     (`Papers/arxiv_2010_07884/Kernels.lean`, showing $\mathbf{S}_{1,1} = -S_1^{(1)} \neq S_1^{(1)}$
     on `kernelSkew2` when $\mathcal{D}_1 = \emptyset$ and $\widehat{u}_0 = 1$) and
     `Papers.arxiv_2010_07884.empty_window_tail_not_arikanLLR`
     (`Papers/arxiv_2010_07884/Processing.lean`, exhibiting a $4 \times 4$ binary polarization
     kernel $K$ satisfying `IsPolarizationKernel K` at phase $\phi = 1$ with
     $\mathcal{D}_1 = \emptyset$ and $h_1 = h_0 = 1$ yet
     $\mathbf{S}_{1,1} \neq \pm S_2^{(1)}(v_0^0, y)$ for every $v_0^0$).
   - Repaired statements: `windowApproxBitLLR_of_windowHorizon_eq_phase` (general signed reduction
     $(-1)^c S_t^{(\phi)}$ under $h_\phi = \phi$ and $\forall \psi < \phi,\, h_\psi < \phi$) and
     `windowApproxBitLLR_eq_arikanLLR_of_unit_col` (exact equality when $\forall \psi < \phi,\,
     h_\psi < \phi$ and column $\phi$ of $T$ is $e_\phi$).

10. **Section VI-C, $K_{32}$ phase 12 decomposition (Eq. (26)):**
    Eq. (26) and surrounding prose write $R_y(v_0^{15}) = R_y(v_0^{12}) + \sum_{\beta=0}^3 \tau(S_3^{(3)}[\beta], c_\beta)$
    and refer to $R_y(v_0^{12})$, $S_4^{(3)}[\beta]$, and $\mathcal{Z}_{15}$, whereas the
    $4$-bit outer block $v_{12}^{15} F_2$ starts at index $12$, so Corollary 1 splits after
    $R_y(v_0^{11})$ and uses $S_3^{(3)}[\beta]$ over $\mathcal{Z}_{12}$. Using $R_y(v_0^{12})$
    double-counts $\tau(S_5^{(12)}, v_{12})$, and $R_y(v_0^{12})$ is not constant over $\mathcal{Z}_{12}$.
    - Counterexample: `Papers.arxiv_2010_07884.kernel32_phase12_literal_counterexample`
      (`Papers/arxiv_2010_07884/ProcessingKernels.lean`).
    - Repaired statement: `kernel32_phase12_pathScore_eq`.
