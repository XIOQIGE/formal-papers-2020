# Generalizing Zeckendorf's Theorem to Homogeneous Linear Recurrences, I

Lean 4 formalization of **Thomas C. Martinez, Steven J. Miller, Clayton Mizgerd, and Chenyang Sun**, *Generalizing Zeckendorf's Theorem to Homogeneous Linear Recurrences, I* (`arXiv:2001.08455`, formalized from compiled TeX source `arXiv:2001.08455v2`, August 2021).

## Formalization Notes

The notes below record boundary conditions and typographical details observed while formalizing the compiled source `main.tex` (`arXiv:2001.08455v2`, August 2021) of Thomas C. Martinez, Steven J. Miller, Clayton Mizgerd, and Chenyang Sun, *Generalizing Zeckendorf's Theorem to Homogeneous Linear Recurrences, I*.

### 1. Degenerate Constant Sequence $L = 1, c_1 = 1$ in Theorem 1.3(1) and Theorem 1.7

- **Source locations**: Section 1.1, Definition 1.1 (lines 557–563), Definition 1.2 (lines 565–580), Theorem 1.3 (lines 588–594), Definition 1.4 (lines 600–610), Definition 1.5 (lines 617–635), and Section 1.2, Theorem 1.7 (lines 668–670).
- **Statement note**: Under Definition 1.1 and Definition 1.4, the order-$1$ recurrence $H_{n+1} = H_n$ ($L = 1, c_1 = 1$, and $s = 0$ with $S = \{1\}$, $\gcd(S) = 1$) satisfies $L > 0$, $c_1 > 0$, $c_L > 0$, and $\gcd(S) = 1$. Its associated sequence is constant ($H_n = G_n = 1$ for all $n \ge 1$), so the empty list is the sole legal PLRS decomposition (leaving $N = 1$ unrepresented in Theorem 1.3(1), while Theorem 1.3(2) remains vacuously true since both $\mathcal{D}_n$ and $[H_n, H_{n+1})$ are empty for every $n \ge 1$), and every legal $0$-deep ZLRS decomposition evaluates to $0$ or $1$ (leaving $N = 2$ unrepresented in Theorem 1.7).
- **Counterexamples and amended statements**:
  - Counterexamples: `PaperLib.LinearRecurrence.isPLRR_ofPaperCoeffs_one` and `PaperLib.LinearRecurrence.not_exists_isPLRSRep_ofPaperCoeffs_one` (`GeneralizedZeckendorf.lean`); `Papers.arxiv_2001_08455.instIsZLRR_zero_ofPaperCoeffs_one` and `Papers.arxiv_2001_08455.not_exists_isZLRSRep_zero_ofPaperCoeffs_one_two` (`Existence.lean`).
  - Amended statements: `Papers.arxiv_2001_08455.generalized_zeckendorf_plrs` includes the non-constancy hypothesis `2 ≤ E.order ∨ 2 ≤ paperCoeff E 1` (whereas `Papers.arxiv_2001_08455.plrs_interval_equiv` proves Theorem 1.3(2) unconditionally for every PLRS), and `Papers.arxiv_2001_08455.generalized_zeckendorf_zlrs` includes `1 ≤ s ∨ 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`. For every positive depth `1 ≤ s`, $\gcd(S) = 1$ forces $L \ge s + 2 \ge 3$ (`IsZLRR.add_two_le_order`), so Theorem 1.7 holds without any extra hypothesis (`Papers.arxiv_2001_08455.generalized_zeckendorf_zlrs_of_pos`).

### 2. Positive Depth Requirement $s \ge 1$ in Theorem 1.8

- **Source locations**: Section 1.1, Definition 1.4 (line 603, allowing non-negative $s \ge 0$, and Remark at line 613 noting that $0$-deep ZLRRs coincide with PLRRs) and Section 1.2, Theorem 1.8 (lines 672–674; proof in Section 2.2, lines 867–903).
- **Statement note**: Theorem 1.8 states that if $\{G_n\}_{n=1}^\infty$ is an $s$-deep ZLRS satisfying $c_{s+1} > s$, $c_{s+2} > 0$, and $c_L > 1$, then uniqueness of decomposition is lost for at least one positive integer $N$. While Lemma 2.3 (lines 874–883) holds for all $s \ge 0$, at $s = 0$ we have $c_1 = c_{s+1} > 0$, so a legal decomposition of $G_3 + x \in (G_3, G_4)$ may use $G_3$ and the two expressions in line 872 coincide. Specifically, the $0$-deep ZLRR $G_{n+1} = G_n + 2 G_{n-1}$ ($s = 0, L = 2, c_1 = 1, c_2 = 2$) satisfies $c_{s+1} = 1 > 0 = s$, $c_{s+2} = 2 > 0$, and $c_L = 2 > 1$, and generates $G_n = 2^{n-1}$, whose legal decompositions have unique 1-indexed binary coefficients for every $N \in \mathbb{N}$.
- **Counterexample and amended statement**:
  - Counterexample: `Papers.arxiv_2001_08455.binaryZeroDeepRec`, `Papers.arxiv_2001_08455.instIsZLRR_binaryZeroDeepRec`, `Papers.arxiv_2001_08455.binaryZeroDeepRec_hypotheses`, `Papers.arxiv_2001_08455.binaryZeroDeepRec_coeffAtIndex_unique`, and `Papers.arxiv_2001_08455.not_loss_of_uniqueness_binaryZeroDeepRec` (`Uniqueness.lean`).
  - Amended statement: `Papers.arxiv_2001_08455.loss_of_uniqueness_zlrs` (`Uniqueness.lean`) adds `1 ≤ s`, while `Papers.arxiv_2001_08455.loss_of_uniqueness_lemma` proves Lemma 2.3 for all `s ≥ 0`.

### 3. Fourth Term $G_4$ in Example 2.2

- **Source location**: Section 2.1, Example 2.2 inside Case 2 of the proof of Theorem 1.7 (`main.tex`, lines 832–834).
- **Statement note**: For $1$-deep ZLRSes of order $L = 3$ with recurrence $G_{n+1} = c_1 G_{n-1} + c_2 G_{n-2}$ ($c_1 > 1, c_2 > 0$), line 834 states $G_4 = 2 c_1 + c_2 + 1$. Since $n = 4 > L = 3$ already lies in the homogeneous recurrence regime rather than the initial-condition range $s + 2 \le n \le L$, Definition 1.5 yields $G_4 = c_1 G_2 + c_2 G_1 = 2 c_1 + c_2$ (agreeing with Example 2.1 at line 821, where $c_1 = c_2 = 2$ gives $G_4 = 6$). Because Condition 2 requires strict inequality $m < L = 3$, length-$\le 3$ legal decompositions reach at most $2 c_1 + c_2 - 1$, so $2 c_1 + c_2$ is already the first integer requiring $G_4$.
- **Counterexample and amended statement**: `Papers.arxiv_2001_08455.zlrsSeq_oneDeepGenRec_four`, `Papers.arxiv_2001_08455.zlrsSeq_oneDeepGenRec_four_ne`, and `Papers.arxiv_2001_08455.exists_isZLRSRep_oneDeepGenRec_length_le_three_iff` (`Existence.lean`).

### 4. Condition 3 Tail Subscript and Sequence-Term Boundary Note in Definition 1.5

- **Source locations**: Section 1.1, Definition 1.5 (lines 624–635), prose explanation (lines 637–643), and Section 1.2, Conjectures 1.9–1.10 (lines 678–687).
- **Formalization note**:
  1. In Condition 3 of Definition 1.5 (line 632), the recursive tail is printed as $\{a_{s+\ell+i}\}_{i=1}^{m-t-\ell}$ (and line 624 prints $H_{m+1-i}$ for $G_{m+1-i}$); the upper limit $m - t - \ell$ confirms $\{a_{t+\ell+i}\}_{i=1}^{m-t-\ell}$ is intended, which is formalized in `Papers.arxiv_2001_08455.IsZLRSRep`.
  2. Under literal Definition 1.5 (`IsZLRSRep`), sequence terms $G_m$ can satisfy Condition 1 (`1 :: replicate (m - 1) 0`) simultaneously with Condition 2 or Condition 3: for $1 \le s$ and $s < c_{s+1}$, $N = s + 1$ admits both `[1] ++ replicate s 0` and `replicate s 0 ++ [s + 1]` (`Papers.arxiv_2001_08455.loss_of_uniqueness_at_succ_depth`), and for $G_{n+1} = G_{n-2} + c G_{n-3}$ with $c \ge 4$, $N = 4$ admits both `[1, 0, 0, 0]` and `[0, 0, 1, 2]` (`Papers.arxiv_2001_08455.twoDeepOneCRec_four_nonunique_literal`). Formalizing the strict open-interval restriction $G_m < N < G_{m+1}$ on Conditions 2 and 3 indicated in lines 637–643 as `Papers.arxiv_2001_08455.IsStrictZLRSRep` (`Lagonacci.lean`) excludes `[0, 0, 1, 2]` (`not_isStrictZLRSRep_twoDeepOneCRec_four`) and yields unique strict decompositions for every $N \in \mathbb{N}$ whenever $c \ge 3$, and in particular $c \ge 4$ (`twoDeepOneCRec_strict_existsUnique_of_four_le`). Note that `IsStrictZLRSRep` is a Conjecture-1.10-specific open-interval refinement that does not cover Example 1.6 ($10 = Z_5 + Z_3$ in Lagonacci) or Theorem 1.8 (such as on `exTwoTwoRec`).

## Source & Attribution

- **Title**: *Generalizing Zeckendorf's Theorem to Homogeneous Linear Recurrences, I*
- **Author(s)**: Thomas C. Martinez, Steven J. Miller, Clayton Mizgerd, Chenyang Sun
- **Copyright**: Copyright © 2020 Thomas C. Martinez, Steven J. Miller, Clayton Mizgerd, Chenyang Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.08455 (`arXiv:2001.08455v2`); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, intermediate lemmas, theorems, examples, and boundary analyses from the compiled LaTeX source (`main.tex`, excluding the uncompiled `\begin{comment}...\end{comment}` block in lines 694–804) are formalized on `LinearRecurrence ℕ` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external pillars.

### Module Overview

- `PaperLib/NumberTheory/Additive/LucasRepresentation/PositiveRecurrence.lean` and `PaperLib/NumberTheory/Additive/LucasRepresentation/GeneralizedZeckendorf.lean`:
  1-indexed paper coefficients `PaperLib.LinearRecurrence.paperCoeff`, Positive Linear Recurrence Relations (`PaperLib.LinearRecurrence.IsPLRR`), Positive Linear Recurrence Sequences (`PaperLib.LinearRecurrence.plrsSeq`, `PaperLib.LinearRecurrence.IsPLRS`), legal decompositions (`PaperLib.LinearRecurrence.IsPLRSRep`), Generalized Zeckendorf's Theorem for PLRS (`PaperLib.LinearRecurrence.IsPLRS.existsUnique_isPLRSRep`, `PaperLib.LinearRecurrence.IsPLRS.intervalEquiv`), and Fibonacci/Zeckendorf, base-$B$, and degenerate $L = 1, c_1 = 1$ specializations.
- `Papers/arxiv_2001_08455/Defs.lean`:
  $s$-deep Zero Linear Recurrence Relations (`IsZLRR`), canonical $s$-deep Zero Linear Recurrence Sequences (`zlrsSeq`, `IsZLRS`), equivalence with PLRRs/PLRSes at $s = 0$, exponential growth, cutoff index `firstGtIndex`, weak monotonicity for $s \le c_{s+1}$ and strict monotonicity for $s < c_{s+1}$, inductive legal decompositions (`IsZLRSRep`), and 1-indexed summand lookup (`coeffAtIndex`).
- `Papers/arxiv_2001_08455/Existence.lean`:
  PLRS Generalized Zeckendorf background (`generalized_zeckendorf_plrs` for non-constant PLRSes and unconditional `plrs_interval_equiv` for every PLRS), legality and $\gcd(S) = 1$ remark examples (`remarkPLRSRec`, `degenerateEvenOddRec`), concrete $1$-deep greedy examples (`oneDeepGenRec`, `exTwoTwoRec`), length-bounded greedy strong induction (`IsZLRS.exists_isZLRSRep_of_lt`), Theorem 1.7 (`generalized_zeckendorf_zlrs`, and unconditional `generalized_zeckendorf_zlrs_of_pos` for $s \ge 1$), and the $s = 0, L = 1, c_1 = 1$ boundary counterexample.
- `Papers/arxiv_2001_08455/Uniqueness.lean`:
  Initial-term inequalities, Lemma 2.3 (`loss_of_uniqueness_lemma`) over `ℤ` for all $s \ge 0$ together with the $L = s + 2$ identity (`loss_of_uniqueness_case_one_eq`), Theorem 1.8 (`loss_of_uniqueness_zlrs`) constructing $N \in (G_{L+s+2}, G_{L+s+3})$ with two canonical-length legal decompositions with distinct `coeffAtIndex` whenever $s \ge 1$, $c_{s+1} > s$, $c_{s+2} > 0$, and $c_L > 1$, and the $s = 0$ counterexample $G_{n+1} = G_n + 2 G_{n-1}$ (`binaryZeroDeepRec`, `not_loss_of_uniqueness_binaryZeroDeepRec`).
- `Papers/arxiv_2001_08455/Lagonacci.lean`:
  The special Lagonacci sequence $Z_{n+1} = Z_{n-1} + Z_{n-2}$ with initial terms $1, 2, 4, 3$ (`lagonacciRec`, `lagonacciSeq`), existence of legal decompositions for every $N \in \mathbb{N}$ (`exists_isZLRSRep_lagonacciSeq`), non-unique decompositions of $N = 10$ (`lagonacci_ten_decomp_ne`), literal `IsZLRSRep` analysis at $N = s + 1$ (`loss_of_uniqueness_at_succ_depth`), and the strict interval-admissible refinement (`IsStrictZLRSRep`) establishing existence and uniqueness for $G_{n+1} = G_{n-2} + c G_{n-3}$ for all $c \ge 3$ and in particular $c \ge 4$ (`twoDeepOneCRec_strict_existsUnique_of_four_le`).

See `## Formalization Notes` for boundary and statement notes documented during formalization.
