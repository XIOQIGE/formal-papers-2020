# Further Results on Pure Summing Registers and Complementary Ones

Lean 4 formalization of Jianrui Xie, *Further Results on Pure Summing Registers and Complementary
Ones* (`arXiv:2011.09939v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The following three statement and typographical discrepancies were noted while formalizing
`20180512els.tex` (`arXiv:2011.09939v1`). In each case, both a
counterexample to the literal phrasing on genuine $\mathrm{CSR}_n$ carriers and the intended sharp
statement are proved under standard Lean axioms.

### 1. Section 2, Lemma 2(2) (, `20180512els.tex` lines 177–180)

- **Compiled source text (`arXiv:2011.09939v1`)**:
  > "(2) For odd $n$, let $n+1=2^km$, where $m$ is odd and $d\mid m$ holds, the number of cycles
  > with length $d$ is
  > $$M^*(2^kd)=\frac{1}{2^{k+1}d}\sum_{d^{\prime}\mid d}\mu (d^{\prime})2^{2^k\frac{d}{d^{\prime}}}.$$"
- **Note**: As reflected in the left-hand notation $M^*(2^k d)$ and in the proof on lines
  191–203 (Equation (2), ), the formula counts cycles of $\mathrm{CSR}_n$ of
  length $2^k d$, rather than cycles of literal length $d$. For odd $n$, $n + 1 = 2^k m$ has
  $k \ge 1$, so for any divisor $d \mid m$ the quotient $(n + 1) / d$ is even and no state of
  $\mathrm{CSR}_n$ has period dividing $d$ (`csr_cycleCount_of_odd_of_even_div`). For instance, at
  $n = 1$, $k = 1$, $m = 1$, $d = 1$, $\mathrm{CSR}_1$ consists of a single cycle of length
  $2^1 \cdot 1 = 2$ and zero cycles of length $1$, whereas the right-hand side evaluates to $1$.
- **Counterexample & amended statement (`Papers/arxiv_2011_09939/CycleStructure.lean`)**:
  - Counterexample to literal length $d$:
    `Papers.arxiv_2011_09939.errata_lemma02_part2_literal_length_d_counterexample`
  - Vanishing of `cycleCount (csrFeedback n) d` when `Odd n` and `Even ((n + 1) / d)`:
    `Papers.arxiv_2011_09939.csr_cycleCount_of_odd_of_even_div`
  - Intended formula for `cycleCount (csrFeedback n) (2 ^ k * d)` (together with the equivalent
    odd-quotient formulation on lines 179–180):
    `Papers.arxiv_2011_09939.csr_cycleCount_of_odd_two_pow_mul` and
    `Papers.arxiv_2011_09939.csr_cycleCount_of_odd_of_odd_div`

### 2. Section 3, Lemma 7 (, `20180512els.tex` lines 238–244)

- **Compiled source text (`arXiv:2011.09939v1`)**:
  > "Let $S_i=(a_i, a_{i+1}, \cdots, a_{i+n-1})$ be a state of cycle $C$ in ${\rm CSR}_n$. If
  > $p_i=a_i\oplus 1$, then $S_i$ is not $P(C)$ or $P(C)^\prime$."
- **Note**: The accompanying proof (line 243) begins with *"Assume
  $S_{i+1}=P(C)=(0^r1^t0a_s\cdots a_{n-r-t+s-3}1)$"* and *"Assume
  $S_{i+1}=P(C)^\prime=(0^r1^t0a_s\cdots a_{n-r-t+s-3}0)$"*, and Section 3 (line 371) uses the
  lemma to conclude that when $p_i \oplus a_i = 1$, $S_i$ cannot be a predecessor of the preferred
  state $P(C)$ or its companion $P(C)'$ of a non-run-cycle $C$:
  1. Applied literally to $S_i$ rather than its $\mathrm{CSR}_n$ successor $S_{i+1} = \rho_C(S_i)$,
     the statement does not hold even on non-run-cycles: in $\mathrm{CSR}_5$, the state
     $S_5 = (0, 1, 1, 0, 1)$ lies on a non-run-cycle $C_5$, satisfies $p_i = 1 = a_i \oplus 1$, and
     equals $P(C_5)$.
  2. Applied to the successor $S_{i+1} = \rho_C(S_i)$, the non-run-cycle hypothesis implicit in the
     proof's canonical expansion $P(C) = (0^r 1^t 0 a_s \cdots 1)$ is necessary: in
     $\mathrm{CSR}_3$, the state $S_3 = (0, 1, 0)$ lies on the run-cycle $C_3$ of extended weight
     $1$, satisfies $p_i = 1 = a_i \oplus 1$, and has $\rho_C(S_3) = (1, 0, 0) = P(C_3)$. Because
     Algorithm 1 only joins non-run-cycles via $(P(C), P(C)')$, the
     non-run-cycle successor property suffices in full for Algorithm 1.
- **Counterexamples & amended statement (`Papers/arxiv_2011_09939/CycleJoining.lean`)**:
  - Counterexample to literal $S_i \notin \{P(C), P(C)'\}$ on a non-run-cycle ($n = 5$):
    `Papers.arxiv_2011_09939.errata_lemma5_literal_nonRunCycle`
  - Counterexample to $\rho_C(S_i) \notin \{P(C), P(C)'\}$ on a run-cycle ($n = 3$):
    `Papers.arxiv_2011_09939.errata_lemma5_predecessor_runCycle`
  - Repaired successor exclusion for non-run-cycles:
    `Papers.arxiv_2011_09939.csrNext_ne_preferredState_of_stateParity_eq_add_one`

### 3. Section 3, Example 1 (, `20180512els.tex` lines 261 and 290)

- **Compiled source text (`arXiv:2011.09939v1`)**:
  In the $1$-based decimal state encoding $(0,\dots,0) \mapsto 1, \dots, (1,\dots,1) \mapsto 128$
  for $\mathrm{CSR}_7$, line 261 prints $MC_1 = \{4, 8, 15, 29, 57, 113, 98, 67, 16, 12, 23, \dots,
  66\}$, and line 290 prints the joined 128-state cycle containing both `... 113, 98, 67, 16, 12,
  ...` (at $0$-based index `56`) and `... 114, 100, 72, 16, 32, 63, ...` (at $0$-based index
  `120`).
- **Note**: In $\mathrm{CSR}_7$, decimal state `67` represents $(1, 0, 0, 0, 0, 1, 0)$ (even
  Hamming weight $2$, feedback bit $1$), whose successor is $(0, 0, 0, 0, 1, 0, 1)$ — decimal state
  `6` (extended weight $3$, advancing next to $(0, 0, 0, 1, 0, 1, 1)$, decimal state `12`) —
  whereas decimal state `16` represents $(0, 0, 0, 1, 1, 1, 1)$, which has extended weight $5$ and
  already appears as the initial state of $MC_2$. Consequently, the literal 128-entry list in line
  290 repeats `16` twice and omits `6`. Replacing that single printed entry `16` (at $0$-based
  index `8` of $MC_1$ and $0$-based index `56` of the joined list) with `6` yields the exact
  56-state main cycle $MC_1$ and the exact 128-state de Bruijn cycle generated by Algorithm 1 in
  Example 2.
- **Counterexample & repaired verification (`Papers/arxiv_2011_09939/DeBruijnAlgorithm.lean`)**:
  - Formal verification of the duplicate entry in the literal list and exact orbit match after
    replacing index `8` / `56` by `6`:
    `Papers.arxiv_2011_09939.errata_example1_mc1_and_joined_typo`

## Source & Attribution

- **Title**: *Further Results on Pure Summing Registers and Complementary Ones*
- **Author(s)**: Jianrui Xie (ISN Laboratory, Xidian University, Xi'an 710071, China)
- **Copyright**: Copyright © 2020 Jianrui Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09939 (`arXiv:2011.09939v1`, submitted 2020-11-18); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, theorem, corollary, algorithm, diagram, and worked example in the compiled
preprint `20180512els.tex` (`arXiv:2011.09939v1`) is formalized
under standard Lean axioms, without external axioms or unproven assumptions:

1. **Feedback shift registers, cycle adjacency, and symmetric Boolean ANFs (Section 1)**:
   $n$-stage states in $\mathbb{F}_2^n$ (`Fin n → ZMod 2`), Hamming weight, parity, conjugate and
   companion states, shift-register transition $\rho$ (`fsrNext`), state diagrams $G_{f(n)}$ of
   size $2^n$, order-$n$ binary de Bruijn sequences (`IsDeBruijnSeq`), Golomb's nonsingularity
   criterion $f(x_1, \dots, x_n) = x_1 \oplus g(x_2, \dots, x_n)$, connectivity of the cycle
   adjacency graph $\Delta$ (`connected_cycleAdjGraph`), extended representations $E(C)$ and
   extended weights $W_E(C)$, symmetric Boolean functions, simplified value vectors $v(f)$,
   elementary symmetric polynomials $X_{i,n}$, bitwise $2$-adic dominance $\preceq$, and the
   Canteaut–Videau simplified ANF identity $\lambda_f(i) = \bigoplus_{k \preceq i} v_f(k)$. Figure
   1 (, `graph2.png`), depicting a path $C_{i_1}, C_{i_2}, \dots, C_{i_l}$ with
   weight-labeled edges $E_{i_s, i_{s+1}}(k_{i_s})$ in the connected cycle-adjacency graph $\Delta$,
   is formalized on `SimpleGraph` via `cycleAdjGraph`, `connected_cycleAdjGraph`, and the
   walk-telescoping parity-invariance theorem `IsInOmega.natCast_cycleExtendedWeight_eq`.
2. **Exact cycle structure of $\mathrm{PSR}_n$ and $\mathrm{CSR}_n$ (Section 2)**:
   $(n + 1)$-periodicity, block-repetition characterizations of $d$-periodic states, Möbius
   inversion formulas for the cycle-length counts $M(d)$ of $\mathrm{PSR}_n$ (Lemma 1 /
   ) and $M^*(d)$ of $\mathrm{CSR}_n$ (Lemma 2 / ), and Golomb's
   total cycle-count formulas $S(n - 1)$ and $S^*(n - 1)$.
3. **Preferred states, cycle joining, and de Bruijn generation from $\mathrm{CSR}_n$ (Section 3)**:
   Odd extended weights $W_E(C) = 2k + 1$ and state weight bounds (Lemma 3 / ),
   existence and uniqueness of the run-cycle for each odd extended weight, canonical extended
   representations $E^*(C)$ and preferred states $P(C)$, Etzion–Lempel intra-weight and
   inter-weight cycle-joining lemmas and predecessor parity criteria (Lemmas 4–7 /
   –), construction of the intra-weight main cycles $MC_k$ of
   length $\binom{n+1}{2k+1}$, the $\binom{n-1}{2k-1}$ count of valid bridging states $U_{2k+1}$,
   computable formalization of Algorithm 1 with exact $2^n$-step termination
   and order-$n$ de Bruijn correctness for all $n \ge 1$ and all valid bridging families, and
   verification of Examples 1 and 2 on $\mathrm{CSR}_7$.
4. **Classification of FSRs whose cycle periods divide $n + 1$ (Section 4)**:
   Equivalence between constant extended weight on a cycle and period divisibility by $n + 1$
   (Lemma 8 / ), symmetry and weight-slice parity alternation of the tail function
   $g$ for every $f = x_1 \oplus g(x_2, \dots, x_n) \in \varOmega$ (Theorem 1 /
   ), simplified value and ANF vectors on $\varOmega$ (Corollary 1), and the
   exact classification $\varOmega = \{\mathrm{PSR}_n, \mathrm{CSR}_n\}$.

Three minor statement and typographical discrepancies in `arXiv:2011.09939v1` are documented with
formal counterexamples and amended statements in `## Formalization Notes`.

## Module Overview (`namespace Papers.arxiv_2011_09939`)

| Source Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2011_09939.lean` | Re-exports all modules for `arXiv:2011.09939v1` |
| Section 1 (Introduction) | `Papers/arxiv_2011_09939/Basic.lean` | `fsrNext`, `IsDeBruijnSeq`, `IsNonsingular`, `isNonsingular_iff_exists_tailFun`, `psrFeedback`, `csrFeedback`, `fsrCycles`, `cycleCount`, `cycleAdjGraph`, `connected_cycleAdjGraph`, `extendedState`, `cycleExtendedWeight`, `IsSymmetricBoolFun`, `simplifiedValueVec`, `simplifiedANFVec` |
| Section 2 (PSR & CSR cycle structure) | `Papers/arxiv_2011_09939/CycleStructure.lean` | `psr_cycleCount_of_even_or_odd_div`, `psr_cycleCount_of_odd_of_even_div`, `csr_cycleCount_of_even`, `csr_cycleCount_of_odd_two_pow_mul`, `csr_cycleCount_of_odd_of_odd_div`, `card_psrCycles_pred_eq_golomb`, `card_csrCycles_pred_eq_golomb` |
| Section 3 (Extended reps & preferred states) | `Papers/arxiv_2011_09939/PreferredState.lean` | `csr_lemma1`, `IsRunCycle`, `existsUnique_csrRunCycle`, `maxCyclicOnesRun`, `IsCanonicalExtForm`, `canonicalExtFromVec`, `preferredState`, `extendedState_preferredState_of_not_isRunCycle` |
| Section 3 (Cycle joining & $MC_k$) | `Papers/arxiv_2011_09939/CycleJoining.lean` | `swap_comp_periodicOrbit_merge`, `csr_lemma2`, `csr_lemma3`, `csr_lemma4`, `csrNext_ne_preferredState_of_stateParity_eq_add_one`, `csrIntraNext_mainCycle`, `IsBridgingState`, `card_bridgingStates`, `IsValidBridgingFamily` |
| Section 3 (Algorithm 1 & $\mathrm{CSR}_7$ examples) | `Papers/arxiv_2011_09939/DeBruijnAlgorithm.lean` | `nextBitStab`, `nextBitIntCha`, `csrAlgStep`, `csrAlgNext`, `csrAlgStream`, `minimalPeriod_csrAlgNext_eq_two_pow`, `csrAlgStep_terminates_at_two_pow`, `isDeBruijnSeq_csrAlgStream`, `card_validBridgingTuples`, `csr7_cycle_distribution`, `isDeBruijnSeq_example2Seq` |
| Section 4 (Periods dividing $n + 1$) | `Papers/arxiv_2011_09939/PeriodDividing.lean` | `hasConstExtendedWeight_iff_length_dvd_succ`, `IsInOmega`, `inOmega_ofTailFun_symmetric_and_parity`, `inOmega_valueVec_and_anfVec`, `inOmega_eq_psrFeedback_or_csrFeedback`, `isInOmega_iff_eq_psr_or_csr`, `setOf_isInOmega_eq` |
