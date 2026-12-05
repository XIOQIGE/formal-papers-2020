# 2-Adic Valuations of Quadratic Sequences (`arXiv:2012.10332v3`)

Formalization in Lean 4 of Will Boultinghouse, Jane Long, Olena Kozhushkina, and Justin Trulen, *2-Adic Valuations of Quadratic Sequences* (`arXiv:2012.10332v3`, updated 2021-08-11; *Journal of Integer Sequences* 24 (2021), 22).

## Formalization Notes

All references below are to the compiled LaTeX source `arxiv3.tex` (`arXiv:2012.10332v3`, submitted 2020-12-18, updated 2021-08-11; *Journal of Integer Sequences* 24 (2021), 22). Each mathematical statement discrepancy below is accompanied by a compiling Lean counterexample inside `namespace Papers.arxiv_2012_10332` and the corresponding amended theorem.

### 1. Level-Index Shift in Proposition 8 (Section 3, lines 286–288) and Remark 11 (line 334)

- **Source location**: `arxiv3.tex`, Proposition 8 (line 287) and Remark 11 (line 334).
- **Note**: Proposition 8 states that when $a$ and $b$ are odd and $c$ is even, "the valuation of the terminating node at the $i^{th}$ level is $i$" (and Remark 11 on line 334 states that for all $i \in \mathbb{Z}^+$ there are two subsequences $n = 2^i q + r_{i-1}^*$ with $\nu_2(f(n)) = i$). In fact, as the paper's own proof (lines 297–300) demonstrates, level $i = 1$ splits both $2q$ and $2q + 1$ into nodes of valuation $\ge 1$ and therefore has *no* terminating nodes; terminating nodes appear starting at level $i = 2$ (two at each level $i \ge 2$), and the terminating nodes at level $i \ge 2$ have constant $2$-adic valuation $i - 1$ rather than $i$.
- **Lean counterexample**: `Papers.arxiv_2012_10332.erratum_infCase2_counterexample` (`Papers/arxiv_2012_10332/InfiniteTrees.lean`) proves for $f(n) = n^2 + n + 2$ ($a = 1, b = 1, c = 2$) that `terminalTreeNodes 1 1 2 1 = ∅`, while `0 ∈ terminalTreeNodes 1 1 2 2` has constant valuation `1` rather than `2`.
- **Amended formalization**: `infCase2_level_one` and `infCase2_level_structure` (`Papers/arxiv_2012_10332/InfiniteTrees.lean`).

### 2. Swapped $m = 2$ and $m = 3$ Cases in Lemma 13 (Section 4, lines 356–370)

- **Source location**: `arxiv3.tex`, Lemma 13 (lines 357 and 364).
- **Note**: For $\ell = 1$ ($b^2 - 4ac = 4\Delta$, $\Delta \equiv m \pmod{8}$), Lemma 13 groups $m \in \{2, 7\}$ with $b \equiv 0 \pmod{4}$ (and $m \in \{3, 6\}$ with $b \equiv 2 \pmod{4}$) to give $\nu_2(f(n)) = 0$ for even $n$ and $1$ for odd $n$, and swaps the pairings for the $(1, 0)$ valuation pattern. Since $k^2 - ac = \Delta \equiv m \pmod{8}$ with $b = 2k$, when $b \equiv 0 \pmod{4}$ ($k$ even) and $n$ is even we have $(an + k)^2 - \Delta \equiv -\Delta \pmod{4}$, which is odd for $m \in \{3, 7\}$ and congruent to $2 \pmod{4}$ for $m \in \{2, 6\}$; thus $m = 2$ and $m = 3$ are swapped.
- **Lean counterexamples**: `Papers.arxiv_2012_10332.erratum_finLem1_counterexample_m2` ($f(n) = n^2 - 2$, where $b = 0 \equiv 0 \pmod{4}$, $\Delta = 2$, and $\nu_2(f(0)) = 1 \neq 0$) and `Papers.arxiv_2012_10332.erratum_finLem1_counterexample_m3` ($f(n) = n^2 - 3$, where $b = 0 \equiv 0 \pmod{4}$, $\Delta = 3$, and $\nu_2(f(0)) = 0 \neq 1$) in `Papers/arxiv_2012_10332/FiniteTrees.lean`.
- **Amended formalization**: `finLem1_case_even_zero_odd_one`, `finLem1_case_even_one_odd_zero`, and `finLem1_summary` (`Papers/arxiv_2012_10332/FiniteTrees.lean`).

### 3. Swapped Congruence Branches for the Second Child in Lemma 16 (Section 4, lines 508–522)

- **Source location**: `arxiv3.tex`, Lemma 16 (lines 508–522).
- **Note**: For the second child $n = 2^\ell q + 2^{\ell - 1} + r_{\ell - 2}$ at level $\ell \ge 2$, Lemma 16 reverses the two cases $an + k \equiv 0 \pmod{2^\ell}$ and $an + k \not\equiv 0 \pmod{2^\ell}$. Completing the square gives $a f(n) = (an + k)^2 - 4^{\ell - 1}(m - 8j)$; hence whenever $2^\ell \mid an + k$, we have $2^{2\ell} \mid (an + k)^2$ and the valuation is $2(\ell - 1)$ for $m \in \{3, 5, 7\}$ and $2\ell - 1$ for $m \in \{2, 6\}$, identically to the first child $n = 2^\ell q + r_{\ell - 2}$.
- **Lean counterexamples**: `Papers.arxiv_2012_10332.erratum_finLem3_counterexample_congr` ($f(n) = n^2 + 4n - 16$, $\ell = 2, m = 5, n = 2$, where $a n + k = 4 \equiv 0 \pmod{4}$ and $\nu_2(f(2)) = 2 \neq 4$) and `Papers.arxiv_2012_10332.erratum_finLem3_counterexample_not_congr` ($f(n) = n^2 - 20$, $\ell = 2, m = 5, n = 2$, where $a n + k = 2 \not\equiv 0 \pmod{4}$ and $\nu_2(f(2)) = 4 \neq 2$) in `Papers/arxiv_2012_10332/FiniteTrees.lean`.
- **Amended formalization**: `finLem3_final_level` (`Papers/arxiv_2012_10332/FiniteTrees.lean`), which aligns with Theorem 2 (lines 151–159).

### 4. Level Restriction $i \ge \ell$ in Propositions 18 and 22 (Section 5, lines 541–548 and 573–579)

- **Source location**: `arxiv3.tex`, Proposition 18 (lines 545–546) and Proposition 22 (lines 576–578).
- **Note**: Both propositions state pointwise-in-$q$ identities $\nu_2(f(2^i q + r_{i-1})) = \nu_2(\tau^s f(2^i q + ((r_{i-1} + s) \bmod 2^i)))$ and $\nu_2(f(2^i q + r_{i-1})) = \nu_2(S^a(f)(2^i q + (a^{-1} r_{i-1} \bmod 2^i)))$ for all levels $i$ without requiring $i \ge \ell$. When $i < \ell$ at a nonterminal node, the valuation on the residue class is not constant in $q$, and wrapping modulo $2^i$ shifts $q$ so the two sides need not agree. At all terminal nodes (and in particular for every level $i \ge \ell$), the pointwise-in-$q$ identities hold, while at all levels $i \ge 0$ the residue-class maps induce bijections on `valTreeNodes`, `terminalTreeNodes`, and `nonterminalTreeNodes`.
- **Lean counterexamples**: `Papers.arxiv_2012_10332.erratum_finPropStruc1_counterexample` ($f(n) = n^2 - 20$, $\ell = 2$, $s = -1, i = 1, r = 0, q = 0$, giving $\nu_2(f(0)) = 2 \neq 4 = \nu_2(\tau^{-1}f(1))$) and `Papers.arxiv_2012_10332.erratum_finPropStruc2_counterexample` ($f(n) = n^2 + 2n - 95$, $\ell = 3$, $a = 5, i = 2, r = 3, q = 0$, giving $\nu_2(f(3)) = 4 \neq 5 = \nu_2(S^5(f)(3))$) in `Papers/arxiv_2012_10332/TreeStructure.lean`.
- **Amended formalization**: `finPropStruc1`, `finPropStruc2`, `isTerminalNode_translate_iff`, `mem_valTreeNodes_translate_iff`, `isTerminalNode_sOp_iff`, and `mem_valTreeNodes_sOp_iff` (`Papers/arxiv_2012_10332/TreeStructure.lean`).

### 5. Minor Typographical Notes

- **Hensel's lemma modulus (Lemma 5, Section 2.1, line 244)**: The modulus is printed as $p^{n - \phi}$ instead of $2^{n - \phi}$.
- **Type $(\ell, 1)$ prose description (Section 5, line 587)**: The prose refers to $n = 2q$ or $n = 2^i q + 2^{i-2} + \cdots + 2^1 + 2^0$ as the non-terminating node; as Figure 2 (lines 592–612) and the proof of Proposition 23 (lines 636 and 646) show, those are the terminating nodes, while the non-terminating nodes are $n = 2^i q + \sum_{k=0}^{i-1} 2^k = 2^i q + (2^i - 1)$ (`IsTypeEllOneTree`).
- **Appendix Figure 4 caption (line 719)**: The caption refers to $f_2(n) = 13n^2 + 12n - 28$ as satisfying Case 3(a) while writing its nonzero discriminant $12^2 - 4 \cdot 13(-28) = 4^3(1 - 8(-3))$; since $\Delta = 25 \equiv 1 \pmod{8}$, $f_2$ satisfies Case 3(b) (`erratum_appendix_f2_counterexample` in `Papers/arxiv_2012_10332/MainResults.lean`).
- **Arithmetic slips in proofs**: Line 300 prints $a + b + c = 2(r + k + p)$ instead of $2(r + k + p + 1)$; line 313 prints $4k^2 - ac = 2^{2\ell}\Delta$ instead of $4k^2 - 4ac = 2^{2\ell}\Delta$; line 650 prints $2^\ell q + 2^{\ell - 2} + \cdots + 2^0$ instead of $2^\ell q + 2^{\ell - 1} + \cdots + 2^0$; and line 689 prints $\nu_2(f_{12}(n))$ instead of $\nu_2(f_1(n))$.

## Source & Attribution

- **Title**: *2-Adic Valuations of Quadratic Sequences*
- **Author(s)**: Will Boultinghouse, Jane Long, Olena Kozhushkina, Justin Trulen
- **Copyright**: Copyright © 2020 Will Boultinghouse, Jane Long, Olena Kozhushkina, Justin Trulen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10332v3 (`arXiv:2012.10332v3`, submitted 2020-12-18, updated 2021-08-11); *Journal of Integer Sequences* 24 (2021), 22 (https://cs.uwaterloo.ca/journals/JIS/VOL24/Trulen/trulen5.html)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems in `Papers/arxiv_2012_10332/` and its supporting `PaperLib` modules (`PaperLib.NumberTheory.PadicPolynomial.Basic` and `PaperLib.NumberTheory.PadicPolynomial.Periodicity`) are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

All declarations in `Papers/arxiv_2012_10332/` live inside `namespace Papers.arxiv_2012_10332`.

## Formalization Overview

| Source Section (`arxiv3.tex`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1 (lines 119–166) | `Papers/arxiv_2012_10332/Defs.lean`, `Papers/arxiv_2012_10332/MainResults.lean` | `quadPoly`, `quadEval`, `quadValSeq`, `existsUnique_four_pow_disc`, `mainThm1` (Theorem 1), `mainThm2`, `mainThm2_exists_inv` (Theorem 2) |
| Section 2 (lines 167–209) | `Papers/arxiv_2012_10332/Defs.lean` | `exists_factor_two_pow_not_all_even`, `isTerminalNode`, `valTreeNodes`, `terminalTreeNodes`, `nonterminalTreeNodes`, `IsInfiniteBranch`, `IsFiniteValTree`, `periodic_two_pow_of_isFiniteValTree`, `isBoundedValSeq_of_isFiniteValTree` |
| Section 2.1 (lines 210–250) | `PaperLib/NumberTheory/PadicPolynomial/Basic.lean`, `PaperLib/NumberTheory/PadicPolynomial/Periodicity.lean`, `Papers/arxiv_2012_10332/Defs.lean` | `Padic.ratVal_mul` (Lemma 3), `padicInt_two_binary_digit_expansion`, `Polynomial.medina_moll_rowland` (Lemma 4 / Medina–Moll–Rowland), `PadicInt.existsUnique_root_of_le_enatVal` (Lemma 5 / Hensel's lemma), `PadicInt.exists_unit_sq_sub_eq_zero_iff` and `PadicInt.not_exists_sq_sub_eq_zero_of_modEq_eight` (Lemma 6) |
| Section 3 (lines 252–340) | `Papers/arxiv_2012_10332/InfiniteTrees.lean` | `isInfiniteBranch_iff_exists_root`, `infiniteBranchEquivRoots`, `quadValSeq_eq_zero_of_even_even_odd`, `quadValSeq_eq_zero_of_odd_odd_odd`, `infCase1_level_structure`, `infCase1_existsUnique_infiniteBranch`, `infCase1_unbounded`, `infCase2_level_one`, `infCase2_level_structure`, `infCase2_two_infiniteBranches`, `infCase2_unbounded`, `infSpecThm_two_roots`, `infSpecThm_two_infiniteBranches`, `infSpecThm_unbounded`, `infSpecCor_unique_root`, `infSpecCor_unique_infiniteBranch`, `infSpecCor_unbounded` |
| Section 4 (lines 341–533) | `Papers/arxiv_2012_10332/FiniteTrees.lean` | `no_padicInt_root_of_case3c`, `suppLemm7_linear_unbounded`, `finLem1_summary`, `finLem2_intermediate_level`, `finLem3_final_level`, `finThm_isFiniteValTree`, `finThm_minimalPeriod` |
| Section 5 (lines 534–675) | `Papers/arxiv_2012_10332/TreeStructure.lean` | `translatePoly`, `dilatePoly`, `sOpInt`, `sInvOpInt`, `finPropStruc1`, `finLemStruc2`, `finPropStruc2`, `IsTypeEllOneTree`, `finPropStruc3`, `sOpInt_translate_typeEllOne`, `finCor`, `finCor_exhaustive_cases` |
| Appendix (Figures 3–6, lines 679–765) | `Papers/arxiv_2012_10332/MainResults.lean` | `appendix_f1_unbounded`, `appendix_f2_unbounded`, `appendix_f3_finite_tree`, `appendix_f4_finite_tree` |
