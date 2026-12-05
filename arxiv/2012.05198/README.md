# On Cyclic and Nontransitive Probabilities (`arXiv:2012.05198v3`)

Lean 4 formalization of Pavle Vuksanovic and A. J. Hildebrand, *"On cyclic and nontransitive probabilities"*, [`arXiv:2012.05198v3`](https://arxiv.org/abs/2012.05198), published in *Involve* **14** (2021), no. 2, 327–348.

## Source & Attribution

- **Title**: *On cyclic and nontransitive probabilities*
- **Author(s)**: Pavle Vuksanovic, A. J. Hildebrand
- **Copyright**: Copyright © 2020 Pavle Vuksanovic, A. J. Hildebrand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.05198 (`arXiv:2012.05198v3`); DOI: https://doi.org/10.2140/involve.2021.14.327; Involve vol. 14 (2021), No. 2, 327-348
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation ([Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All 18 formal definitions, lemmas, and theorems in
`cyclic-triples-final3.tex` (`arXiv:2012.05198v3`, Definition 1.1,
Lemmas 2.1–2.4, Lemmas 3.1–3.4, Theorem 1, Lemmas 4.1–4.5, Theorem 2, Lemma 5.1, Theorem 3),
together with the motivating dice and tuple examples, the support/symmetry properties of the
densities $f_1, f_2, f_3$, and the proved Section 6 results (Theorem 2 exponential-rate bounds and
the $n=3$ utility-representation characterization for `(6.1)`), are formalized unconditionally
inside `namespace Papers.arxiv_2012_05198` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Non-theorem empirical/numerical tables and plots (`Table 1` and `Figure 1`), background bounds
cited only for comparison in the introduction (`(1.5)`–`(1.7)`), and the open problems and
conjectures in Section 6 (*Concluding Remarks*) are outside the formal theorem scope.

One typographical discrepancy in the proof of Theorem 3 (`cyclic-triples-final3.tex`, line 1729,
still present in `arXiv:2012.05198v3`) is documented and refuted with a compiling counterexample in
[Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2012_05198.lean`](Papers/arxiv_2012_05198/): Root umbrella re-exporting all modules of the formalization.
- [`Defs.lean`](Papers/arxiv_2012_05198/Defs.lean): Cyclic/nontransitive $n$-tuples (`IsCyclicTuple`, `IsNontransitiveTuple`), triple predicates, regions `cyclicSet`, `nontransitiveSet`, probabilities `cyclicProb`, `nontransitiveProb`, `goldenOmega`, fundamental subdivisions $C_3^{(I)}, C_3^{(II)}, C_3^{\mathrm{o}}, D_n^{(I)}, D_n^{(II)}, D_n^*$, and density functions $f_1, f_2, f_3$.
- [`Auxiliary.lean`](Papers/arxiv_2012_05198/Auxiliary.lean): Lemmas 2.1–2.4 (cyclic shift, reversal, complementation, $S_3$ symmetry, Trybula's characterization, and simplified triple characterizations).
- [`TripleProb.lean`](Papers/arxiv_2012_05198/TripleProb.lean): Lemmas 3.1–3.4 and Theorem 1 (`cyclicProb_three`, `nontransitiveProb_three`, positivity).
- [`AlternatingPerm.lean`](Papers/arxiv_2012_05198/AlternatingPerm.lean): Up-down alternating permutations `Equiv.Perm.IsUpDown` and counts `Nat.eulerZigzag`, André's recurrence and series formulas, and Lemma 4.5 ($A_n / n! \le 3 (2/\pi)^{n+1}$).
- [`TupleAsymptotics.lean`](Papers/arxiv_2012_05198/TupleAsymptotics.lean): Median upper bound, Lemmas 4.1–4.4, Theorem 2 ($1 - 3(2/\pi)^n \le p_n \le 1 - 2(1/4)^n$ for $n \ge 4$), and $p_n \to 1$.
- [`OrderStatistics.lean`](Papers/arxiv_2012_05198/OrderStatistics.lean): Lemma 5.1, uniform distribution `ProbabilityTheory.cond volume (cyclicSet 3)` on $C_3$, measurable order statistics `TauCeti.orderStatistic`, Theorem 3 (`map_orderStatistic_zero`/`one`/`two_cond_cyclicSet_three`, `hasPDF_orderStatistic_zero`/`one`/`two`, `pdf_orderStatistic_zero`/`one`/`two_ae_eq`), and formal verification of the line 1729 slice-formula discrepancy.
- [`Examples.lean`](Papers/arxiv_2012_05198/Examples.lean): Efron and Moon–Moser dice realizations, continuous $(1/2, \dots, 1/2)$ and non-cyclic $(1, \dots, 1)$ tuples, positivity of $f_1$ on $[0, \omega)$, global reflection symmetry $f_2(1 - x) = f_2(x)$, Section 6 utility representations (`IsUtilityRepresentable`, $n=3$ characterization and volume), and Theorem 2 exponential-rate bounds.
- [Formalization Notes](#formalization-notes): Notes on a proof-step formula discrepancy in the source TeX.

## Formalization Notes

Discrepancies observed when formalizing `cyclic-triples-final3.tex`
(*On cyclic and nontransitive probabilities*, Pavle Vuksanovic and A. J. Hildebrand,
`arXiv:2012.05198v3`):

1. **Extraneous factor of $1/2$ in the $\omega \le y \le 1$ branch of the $f_2(y)$ slice calculation (Section 5, Proof of Theorem 3, `cyclic-triples-final3.tex`, line 1729, `arXiv:2012.05198v3`)**
   - **Source text**: In the derivation of $f_2(y)$ inside the proof of Theorem 3, the fourth branch ($\omega \le y \le 1$) displays
     $$\frac{6}{p_3} \cdot \frac{1}{2}\left(\frac{y^3}{2} - \frac{3y}{2} + 1\right).$$
   - **Actual identity**: Evaluating the 2D slice integral
     $$\int_0^{\min(y, 1-y^2)} \left(\min\left(1, \frac{1-x}{y}\right) - \max(y, (1-x)(1-y))\right)\,dx$$
     for $\omega \le y \le 1$ splits at $x = 1 - y$ and yields $\frac{1}{2}(y^3 - 3y + 2) = \frac{y^3}{2} - \frac{3y}{2} + 1$ (without the extra leading factor of $\frac{1}{2}$). Note that the following line in the proof (line 1740) and the statement of Theorem 3 itself (`\eqref{eq:middle-density}`, which defines $f_2(y) = f_2(1 - y)$ for $1/2 < y \le 1$) are unaffected and completely accurate.
   - **Formal counterexample and repair**: Verified at $y = 3/4 \in [\omega, 1]$ by `Papers.arxiv_2012_05198.midCyclicDensity_proof_line1729_counterexample` in `Papers/arxiv_2012_05198/OrderStatistics.lean`, which proves that the slice integral equals $11/128$ and matches `midCyclicDensity (3 / 4)`, whereas $(6 / p_3) \cdot \frac{1}{2}\bigl((3/4)^3 / 2 - 3(3/4)/2 + 1\bigr) \ne \mathrm{midCyclicDensity}(3/4)$. The corrected formula across all four branches is proved in `slice_integral_midCyclicDensity` and `midCyclicDensity_eq_corrected_on_Icc_goldenOmega_one`.
