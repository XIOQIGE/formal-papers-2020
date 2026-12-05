# On a Combinatorial Problem in the Secret Santa Ritual

Lean 4 formalization of Alexander Steinicke, Markus Penz, and Bine Penz, *On a combinatorial problem in the Secret Santa ritual* (`arXiv:2003.06269v1`, 2020), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four mathematical statement discrepancies identified while formalizing Alexander Steinicke, Markus Penz, and Bine Penz, *On a combinatorial problem in the Secret Santa ritual* (`arXiv:2003.06269v1`, `wichteln-arxiv-1.tex`). Each discrepancy is accompanied by a compiling counterexample and an amended theorem in `Papers/arxiv_2003_06269/ErrataCounterexamples.lean` and the main formalization modules.

### 1. Restricted-Partition Summand Count Formula (`wichteln-arxiv-1.tex`, lines 105–107)

- **Source location**: Section III.A (*Cycle-types of permutations*), Eq. (7) (following Eq. (6)), `wichteln-arxiv-1.tex`, lines 105–107 (`arXiv:2003.06269v1`).
- **Note**: The paper counts the number of cycle-type tuples $a \in T_N$ with $a_1 = 0$ and $a_2 \ge 1$ by partitioning $N$ into $k$ parts $\ge 2$ for $1 \le k \le \lfloor N/2 \rfloor$ and mapping each $k$ to $p_{k-1}(N - 2k)$. When separating the $k = 1$ summand from the sum over $2 \le k \le \lfloor N/2 \rfloor$, the paper writes in Eq. (7)
  $$\sum_{k=2}^{\lfloor \frac{N}{2} \rfloor} p_{k-1}(N - 2k) + 1,$$
  replacing $p_0(N - 2)$ by $1$. However, $p_0(m)$ is the number of partitions of $m$ into at most $0$ positive parts, which equals $1$ for $m = 0$ ($N = 2$) and $0$ for every $m \ge 1$ ($N \ge 3$). Consequently, for every $N \ge 3$, the printed expression overcounts the number of summands in Eq. (6) by $1$ (evaluating to $1$ instead of $0$ at $N = 3$, and to $2$ instead of $1$ at $N = 4$).
- **Lean verification**:
  - `Papers.arxiv_2003_06269.erratum_summand_count_overcounts_of_three_le`, `erratum_summand_count_counterexample_three`, and `erratum_summand_count_counterexample_four` (`Papers/arxiv_2003_06269/ErrataCounterexamples.lean`) prove that `paperSummandCountFormula N` exceeds `((cycleTypeTuples N).filter IsTwoCycleDerangementTuple).card` by $1$ for all $N \ge 3$, with concrete disproofs at $N = 3$ ($1 \ne 0$) and $N = 4$ ($2 \ne 1$).
  - `Papers.arxiv_2003_06269.card_twoCycleDerangementTuples_eq_sum_partitionsAtMostParts` and `card_twoCycleDerangementTuples_eq_sum_partitionsAtMostParts_from_two` (`Papers/arxiv_2003_06269/CycleTypesAndPartitions.lean`) prove the exact counts $\sum_{k=1}^{\lfloor N/2 \rfloor} p_{k-1}(N - 2k)$ for all $N \in \mathbb{N}$ and $\sum_{k=2}^{\lfloor N/2 \rfloor} p_{k-1}(N - 2k)$ for $N \ge 3$.

### 2. Omitted Inner Summation in Eq. (18) (`wichteln-arxiv-1.tex`, lines 177–179)

- **Source location**: Section III.B (*A recursion for $|P_N|$*), Eq. (18), `wichteln-arxiv-1.tex`, lines 177–179 (`arXiv:2003.06269v1`).
- **Note**: In extracting the coefficient of $x^N / N!$ from the generating function expansion in Eq. (17) (line 174), the paper drops the inner summation $\sum_{j=0}^k$ in the second term and prints in Eq. (18)
  $$|P_N| = N!\sum_{k=0}^N\frac{(-1)^k}{k!} - N!\sum_{k=0}^N \frac{(-1)^{k-j}(-1)^{j/2}}{(k-j)!\,\frac{j}{2}!\,2^{j/2}}\chi_{2\mathbb{N}}(j),$$
  leaving $j$ unbound. Without $\sum_{j=0}^k$, the right-hand side depends on $j$ and fails for specific choices (e.g., at $(N, j) = (2, 0)$ it equals $0 \ne 1 = |P_2|$, and at $(N, j) = (3, 1)$ it equals $2 \ne 0 = |P_3|$).
- **Lean verification**:
  - `Papers.arxiv_2003_06269.erratum_rec4_unbound_j_counterexample` (`Papers/arxiv_2003_06269/ErrataCounterexamples.lean`) verifies the counterexamples at $(N, j) = (2, 0)$ ($0 \ne 1$) and $(N, j) = (3, 1)$ ($2 \ne 0$).
  - `Papers.arxiv_2003_06269.card_twoCycleDerangements_eq_double_sum` (`Papers/arxiv_2003_06269/RecursionAndEgf.lean`) proves the amended identity with the inner summation $\sum_{j=0}^k$ restored.

### 3. Factorial Denominator in Bóna's Theorem 4.34 (Eq. (19)–(20)) and $-\log(1 - x)$ (`wichteln-arxiv-1.tex`, lines 189, 195, 197)

- **Source location**: Section III.C (*A further method to obtain $|P_N|$ and asymptotic results*), unnumbered theorem block (Eq. (19)), Eq. (20), and line 197, `wichteln-arxiv-1.tex`, lines 186–198 (`arXiv:2003.06269v1`).
- **Note**: The paper states Bóna's Theorem 4.34 (M. Bóna, *Introduction to Enumerative Combinatorics*, McGraw-Hill, 2007, Theorem 4.34) in Eq. (19) with $k!$ instead of $k$ in the exponent denominator:
  $$G_M(x) = \sum_{N=0}^\infty g_M(N)\frac{x^N}{N!} = \exp\left(\sum_{k \in M}\frac{x^k}{k!}\right),$$
  and similarly writes $G_{\ge 3}(x) = \exp(\sum_{k=3}^\infty x^k / k!)$ in Eq. (20) and $-\log(1 - x) = \sum_{k=1}^\infty x^k / k!$ on line 197 (before substituting the correct $-\log(1 - x) - x - x^2/2$ in Eq. (21)). Because there are $(k - 1)!$ cyclic permutations on $k$ elements, the exponential generating function weight per $k$-cycle is $(k - 1)! / k! = 1 / k$, not $1 / k!$. With $1 / k!$ in the denominator, taking $M = \{3\}$ and $N = 3$ gives $3! [x^3] \exp(x^3 / 3!) = 1$ rather than $g_{\{3\}}(3) = 2$, and at $x = 1/2$ the factorial series sums to $e^{1/2} - 1 < 0.65$ rather than $-\log(1 - 1/2) = \log 2 > 0.693$.
- **Lean verification**:
  - `Papers.arxiv_2003_06269.erratum_bona_factorial_denom_counterexample` and `erratum_log_series_factorial_counterexample` (`Papers/arxiv_2003_06269/ErrataCounterexamples.lean`) prove the concrete disproofs at $(M, N) = (\{3\}, 3)$ ($1 \ne 2$) and $x = 1/2$ ($e^{1/2} - 1 < \log 2$).
  - `Papers.arxiv_2003_06269.egf_card_permsWithCycleLengthsIn` and `egf_card_permsCycleLengthsGeThree` (`Papers/arxiv_2003_06269/BonaAndExactPairs.lean`) prove Bóna's Theorem 4.34 with $\sum_{k \in M} x^k / k$ and the resulting closed form $(1 - X) G_{\ge 3}(X) = e^{-X - X^2/2}$.

### 4. Exponent Placement in the Moment Generating Function Upper Bound (`wichteln-arxiv-1.tex`, lines 259–263)

- **Source location**: Section IV (*Fixed-point-free permutations with exactly $k$ $2$-cycles*), Eq. (32), `wichteln-arxiv-1.tex`, lines 259–263 (`arXiv:2003.06269v1`).
- **Note**: In bounding $\mathbb{E}(e^{s X_N})$ for $s \in \mathbb{R}$, the paper evaluates Eq. (32) as
  $$3\sum_{k=0}^\infty \frac{e^{sk} \cdot e \cdot e^{1/2}}{2^k k!} = 3 e^{e^{s/2} + \frac{3}{2}},$$
  placing the factor $1/2$ inside the inner exponent ($e^{s/2}$) rather than outside ($e^s / 2$). Since $\sum_{k=0}^\infty (e^s / 2)^k / k! = \exp(e^s / 2)$, the exact value of the series is $3 \exp\bigl(\frac{1}{2} e^s + \frac{3}{2}\bigr)$. Since $e^{s/2} < e^s / 2$ holds if and only if $s > 2 \log 2 = \log 4 \approx 1.386$, for every $s > 2 \log 2$ (for example $s = 2$) the printed closed form $3 e^{e^{s/2} + 3/2}$ is strictly smaller than the preceding series and the equality in Eq. (32) fails. Moreover, the MGF inequality $\mathbb{E}[e^{s X_N}] \le 3 e^{e^{s/2} + 3/2}$ itself fails for large $N$ whenever the limiting $\mathrm{Poisson}(1/2)$ MGF $\exp\bigl((e^s - 1)/2\bigr)$ exceeds $3 e^{e^{s/2} + 3/2}$, i.e., for $s > 2 \log\bigl(1 + \sqrt{5 + 2 \log 3}\bigr) \approx 2.607$ (for example $s = 3$, whereas at $s = 2$ the limiting MGF $\exp((e^2 - 1)/2) \approx 24.4$ still lies below $3 e^{e + 3/2} \approx 203.7$).
- **Lean verification**:
  - `Papers.arxiv_2003_06269.mgf_preceding_series_eq` and `erratum_mgf_exponent_counterexample` (`Papers/arxiv_2003_06269/ErrataCounterexamples.lean`) prove that the preceding series equals $3 \exp(e^s / 2 + 3/2)$ for all $s \in \mathbb{R}$ and that $3 \exp(e^{2/2} + 3/2) < 3 \exp(e^2 / 2 + 3/2)$ at $s = 2$.
  - `Papers.arxiv_2003_06269.mgf_secretSantaExactPairsProb_le` (`Papers/arxiv_2003_06269/AsymptoticsAndMoments.lean`) proves the repaired uniform bound $\mathbb{E}[e^{s X_N}] \le 3 \exp(e^s / 2 + 3 / 2)$ for all $N \ge 2$ and $s \in \mathbb{R}$.

## Source & Attribution

- **Title**: *On a combinatorial problem in the Secret Santa ritual*
- **Author(s)**: Alexander Steinicke, Markus Penz, Bine Penz
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2003.06269 (`arXiv:2003.06269v1`); arXiv math.HO (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every mathematical definition, combinatorial identity, generating-function derivation, asymptotic limit, moment convergence argument, and numerical claim in `arXiv:2003.06269v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section I & Section II**: Admissible Secret Santa gift-exchange assignments modeled as fixed-point-free permutations (`derangements (Fin N)`, $F_N$), mutual gift-exchange pairs as $2$-cycles (`numPairs`, $P_N$, $P_N^k$), exact small cases $N \in \{0, 1, 2, 3\}$, inclusion-exclusion counting of permutations with at least one fixed point (Eq. (1)), the alternating factorial formula for $|F_N|$ (Eq. (2)), the Taylor remainder bound $|R_N(-1)| < (N + 1)^{-1} \le 1/3$ for $N \ge 2$ (Eq. (3)), and Euler's nearest-integer formula $|F_N| = \lfloor N! / e + 1/2 \rfloor$ (Eq. (4)).
- **Section III.A (Cycle-types of permutations)**: Cycle-type multiplicity tuples $T_N$ (`cycleTypeTuples`), exact count $N! / \prod_{i=1}^N i^{a_i} a_i!$ of permutations of cycle type $a \in T_N$ (Eq. (5)–(6)), the cycle-type sum formula for $|P_N|$ (Eq. (6)), and the $-2$ / $+2$ bijection between partitions of $N - 2$ into $k - 1$ parts $\ge 2$ and partitions of $N - 2k$ into $\le k - 1$ positive parts (Eq. (7)).
- **Section III.B (Recursions and exponential generating function)**: Combinatorial cycle decomposition through the cycle containing $N$ yielding the binomial-factorial and factorial-quotient recurrences (Eq. (8)), the simplified three-term recurrence (Eq. (11)) and table of $|P_N|$ for $0 \le N \le 10$, the indicator cutoff recurrence (Eq. (12)), both formal power series and real-analytic variation-of-constants solutions of the EGF differential equation $(1 - x) p'(x) = x^2 p(x) + x e^{-x}$ (Eq. (13)–(16)), and the double-sum expansion (Eq. (17)–(18)).
- **Section III.C (Bóna's Theorem 4.34 and at-least-one-pair asymptotics)**: Complete combinatorial proof of Bóna's Theorem 4.34 (Eq. (19)) on the exponential generating function $\exp(\sum_{k \in M} x^k / k)$ of permutations with cycle lengths in $M$, specialization to $M = \{3, 4, \dots\}$ (Eq. (20)–(22)) giving $g_{\ge 3}(N)$ (Eq. (23)–(24)) and $|P_N| = |F_N| - g_{\ge 3}(N)$ (Eq. (25)), relative proportion $|P_N| / |F_N| = 1 - g_{\ge 3}(N) / |F_N|$ (Eq. (26)), and the asymptotic probability $\lim_{N \to \infty} |P_N| / |F_N| = 1 - e^{-1/2}$ (Eq. (27)–(28)).
- **Section IV (Exact $k$ pairs, Poisson convergence, moments, and at least three pairs)**: Exact count $|P_N^k| = \frac{N!}{(N - 2k)!\, 2^k\, k!} g_{\ge 3}(N - 2k)$ (Eq. (29)–(30)), partition identity $\sum_{k=0}^{\lfloor N/2 \rfloor} |P_N^k| = |F_N|$, Poisson($1/2$) point-mass convergence $\lim_{N \to \infty} |P_N^k| / |F_N| = (1/2)^k e^{-1/2} / k!$ (Eq. (31), including the $k = 3$ approximation $\approx 0.013$), a constructive Skorokhod quantile coupling on $((0, 1], \mathrm{Lebesgue})$ proving almost-sure convergence $X_N \to X \sim \mathrm{Poisson}(1/2)$, the uniform exponential moment bound $\mathbb{E}[e^{s X_N}] \le 3 \exp(e^s / 2 + 3 / 2)$ for $N \ge 2$ (repaired Eq. (32)), dominated convergence for all exponential and polynomial moments (including $\lim_{N \to \infty} \mathbb{E}[X_N] = 1/2$), the limiting probability $1 - 13 e^{-1/2} / 8$ of at least three pairs (Eq. (33)), the strict global maximum $3/53$ at $N = 6$, and $7$-digit agreement at $N = 20$.

Four typographical discrepancies in `arXiv:2003.06269v1` are documented in `## Formalization Notes` and accompanied by compiling counterexamples and amended theorems in `Papers/arxiv_2003_06269/ErrataCounterexamples.lean`.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sections I–II (Eq. (1)–(4)) | `Papers/arxiv_2003_06269/Basic.lean` | `secretSantaConfigs`, `numPairs`, `twoCycleDerangements`, `exactTwoCycleDerangements`, `numDerangements_eq_sum_alternating`, `card_biUnion_fixedPointPerms_eq_choose_sum`, `derangementRemainder`, `abs_derangementRemainder_le_one_third`, `numDerangements_eq_floor_add_half` |
| Section III.A (Eq. (5)–(7)) | `Papers/arxiv_2003_06269/CycleTypesAndPartitions.lean` | `cycleTypeTuples`, `permCycleTypeTuple`, `card_perms_of_cycleTypeTuple`, `IsTwoCycleDerangementTuple`, `card_twoCycleDerangements_eq_sum_cycleTypeTuples`, `partitionsExactPartsGeTwo`, `partitionsAtMostParts`, `shiftTwoPartitionEquiv`, `twoCycleDerangementTupleSigmaEquiv`, `card_twoCycleDerangementTuples_eq_sum_partitionsAtMostParts` |
| Section III.B (Eq. (8)–(18)) | `Papers/arxiv_2003_06269/RecursionAndEgf.lean` | `card_twoCycleDerangements_rec_binom`, `card_twoCycleDerangements_rec_factorial`, `card_twoCycleDerangements_rec_three_term`, `card_twoCycleDerangements_table`, `card_twoCycleDerangements_rec_indicator`, `twoCycleDerangementsEgf_ode`, `twoCycleDerangementsEgf_eq_closedForm`, `card_twoCycleDerangements_eq_double_sum`, `hasDerivAt_twoCycleDerangementsClosedForm`, `twoCycleDerangementsClosedForm_eq_variation_of_constants` |
| Section III.C (Eq. (19)–(25)), Section IV (Eq. (29)–(30)) | `Papers/arxiv_2003_06269/BonaAndExactPairs.lean` | `permsWithCycleLengthsIn`, `bonaCycleLengthEgf`, `egf_card_permsWithCycleLengthsIn`, `permsCycleLengthsGeThree`, `egf_card_permsCycleLengthsGeThree`, `card_permsCycleLengthsGeThree_eq_double_sum`, `card_permsCycleLengthsGeThree_eq_contracted_sum`, `card_twoCycleDerangements_eq_numDerangements_sub`, `card_exactTwoCycleDerangements_of_two_mul_le`, `card_exactTwoCycleDerangements_rat_of_two_mul_le`, `sum_card_exactTwoCycleDerangements` |
| Section III.C (Eq. (26)–(28)), Section IV (Eq. (31)–(33)) | `Papers/arxiv_2003_06269/AsymptoticsAndMoments.lean` | `secretSantaPairProb`, `secretSantaExactPairsProb`, `secretSantaPairProb_eq_one_sub`, `tendsto_card_permsCycleLengthsGeThree_div_factorial`, `tendsto_secretSantaPairProb`, `tendsto_secretSantaExactPairsProb`, `three_pairs_asymptotic_approx`, `pairCountRV`, `poissonHalfRV`, `ae_tendsto_pairCountRV`, `mgf_secretSantaExactPairsProb_le`, `tendsto_mgf_pairCountRV`, `tendsto_moment_pairCountRV`, `tendsto_expectation_pairCountRV`, `secretSantaAtLeastThreePairsProb`, `tendsto_secretSantaAtLeastThreePairsProb`, `secretSantaAtLeastThreePairsProb_six`, `secretSantaAtLeastThreePairsProb_lt_six`, `secretSantaAtLeastThreePairsProb_le_six`, `secretSantaAtLeastThreePairsProb_twenty_approx` |
| Sections III.A–IV discrepancies | `Papers/arxiv_2003_06269/ErrataCounterexamples.lean` | `paperSummandCountFormula`, `erratum_summand_count_counterexample_three`, `erratum_summand_count_counterexample_four`, `paperRecFourUnboundRHS`, `erratum_rec4_unbound_j_counterexample`, `paperBonaFactorialEgf`, `erratum_bona_factorial_denom_counterexample`, `erratum_log_series_factorial_counterexample`, `mgf_preceding_series_eq`, `erratum_mgf_exponent_counterexample` |
