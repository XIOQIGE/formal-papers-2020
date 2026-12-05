# Remarks on Results by Müger and Tuset on the Moments of Polynomials

Formalization in Lean 4 (`v4.36.0`, standard Lean axioms) of Greg Markowsky and Dylan
Phung, *Remarks on results by Müger and Tuset on the moments of polynomials* (`arXiv:2011.06344v1`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Remarks on results by Müger and Tuset on the moments of polynomials*
- **Authors / Creators**: Greg Markowsky (Department of Mathematics, Monash University, Melbourne,
  Australia) and Dylan Phung (Yarra Valley Grammar School, Ringwood, Australia)
- **Source**: [https://arxiv.org/abs/2011.06344](https://arxiv.org/abs/2011.06344), version
  `arXiv:2011.06344v1` (submitted 2020-11-12; metadata updated 2020-11-17)
- **Copyright**: Copyright © 2020 Greg Markowsky and Dylan Phung (retained under the source
  license)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or
  representations of any kind, as set forth in Section 5 of the `CC BY 4.0` license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2011_06344/` and the
  accompanying `README.md` are an AI-generated formalization adapted from the original preprint by
  translating its mathematical definitions, statements, proofs, and open questions into
  machine-checked Lean 4 code (distributed under Apache-2.0).
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement,
  sponsorship, or approval by the original authors.

## Mathematical Scope

This formalization covers all definitions, theorems, propositions, contour-integration proof steps,
cited polynomial-moment prerequisites, and open questions in `arXiv:2011.06344v1` unconditionally in
standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero `sorry`s and
zero custom axioms:

1. **General polynomial moment theory (`PaperLib.Analysis.Polynomial.Moments`)**:
   - Interval power moments $M_p(P; a, b) = \int_a^b P(x)^p\,dx$, asymptotic root-moment growth
     $L_{a,b}(P) = \limsup_{p \to \infty} \lvert M_p(P; a, b)\rvert^{1/p}$ with explicit boundedness
     and coboundedness proofs, affine interval change-of-variables invariance, exact degree-$\le 1$
     evaluation $L_{a,b}(P) = \max\{\lvert P(a)\rvert, \lvert P(b)\rvert\}$, and exact supremum
     equality $L_{a,b}(P) = \sup_{x \in [a,b]} \lvert P(x)\rvert$ for real-coefficient polynomials
     (Müger and Tuset, *Indagationes Mathematicae* 31 (2020), Proposition 1).
   - Unconditional proof of the Müger–Tuset positivity theorem (`Theorem 1`): for
     every nonzero complex polynomial $P \in \mathbb{C}[X]$ and every nondegenerate interval
     $[a, b]$ ($a < b$), $L_{a,b}(P) > 0$, proved via unramified covering lifts and holomorphic
     logarithm branches on a star-shaped logarithmic corridor combined with partial-fraction
     continuation of the Cauchy transform and Liouville's theorem.
2. **Counterexample to the critical-and-endpoint value conjecture (`Proposition 2`)**:
   - For $f(x) = 4 - (x + 1)^2$ on $[0, 1]$, $L(f) = 3 \le 3$ whereas
     $\mathcal{S} = \{f(z) \mid z \in \mathbb{C},\, f'(z) = 0\} \cup \{f(0), f(1)\} = \{4, 3, 0\}$
     has $\max_{s \in \mathcal{S}} \lvert s\rvert = 4$, refuting the conjecture of Müger and Tuset
     that $L(f) = \max_{s \in \mathcal{S}} \lvert s\rvert$.
3. **Counterexample to complex supremum-norm equality (`Proposition 3`)**:
   - Affine reduction from $[0, 1]$ to $[-1, 1]$, analysis of $f(z) = 1 - (z + i/2)^2$ and its
     parabolic arc image $f([-1, 1]) = \{w \in \mathbb{C}: \mathrm{Re}\,w = -(\mathrm{Im}\,w)^2 +
     5/4,\; \mathrm{Im}\,w \in [-1, 1]\}$, construction of the holomorphic inverse branch
     $f^{-1}(w) = \sqrt{1 - w} - i/2$ on $\mathbb{C} \setminus (-\infty, 1]$, Cauchy contour
     deformation of $M_p = \int_{\mathcal{P}} \frac{w^p}{-2\sqrt{1 - w}}\,dw$ to the circular sub-arc
     $\mathcal{C} \subset \{\lvert w\rvert^2 = 17/16\}$ connecting $\frac{1}{4} \pm i$, and the
     $ML$-inequality $\lvert M_p\rvert \le K \cdot 17^{p/2} / 4^p$ proving
     $\sup_{x \in [-1,1]} \lvert f(x)\rvert = \lvert f(0)\rvert = \frac{5}{4}$ while
     $L_{-1,1}(f) \le \frac{\sqrt{17}}{4} < \frac{5}{4}$ (and transportation back to $[0, 1]$ via
     $f(2X - 1)$).
4. **Normalized moment ratio $\kappa(g)$ and Open Questions 1–4**:
   - Definition of $\kappa(g) = L_{-1,1}(g) / \sup_{x \in [-1,1]} \lvert g(x)\rvert$, proof that
     $0 < \kappa(g) \le 1$ for every nonzero $g \in \mathbb{C}[X]$ with $\kappa(g) = 1$ for
     real-coefficient or degree-$\le 1$ polynomials and $\kappa(f) \le \frac{\sqrt{17}}{5} < 1$ for
     $f(z) = 1 - (z + i/2)^2$.
   - Formal statements of Open Questions 1, 2, and 4 as `Prop` definitions and Open Question 3's
     optimal universal and degree-$n$ greatest lower bounds via `sInf`, together with their
     structural equivalences, exact values at degrees $0$ and $1$, upper bound $\le \sqrt{17}/5$,
     affine interval invariance of Question 4, and elimination of degree-$\le 1$ and scalar-real
     polynomials from Question 4.

## Module Mapping

| Source passage (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Cited moment preliminaries & Theorem 1 (lines 78–83, 102, 106) | `PaperLib/Analysis/Polynomial/Moments/{Basic,SublevelCorridor,MugerTuset}.lean` | `PaperLib.Polynomial.intervalMoment`, `PaperLib.Polynomial.asympMomentGrowth`, `PaperLib.Polynomial.asympMomentGrowth_eq_intervalSupNorm_of_coeff_im_eq_zero`, `PaperLib.Polynomial.asympMomentGrowth_pos` |
| Lines 78–107 (set $\mathcal{S}$, Müger–Tuset conjecture, Proposition 2, real-coefficient equality, affine interval reduction) | `Papers/arxiv_2011_06344/CriticalValueCounterexample.lean` | `Papers.arxiv_2011_06344.unitMomentGrowth_pos`, `Papers.arxiv_2011_06344.MugerTusetCriticalValueConjecture`, `Papers.arxiv_2011_06344.markowskyPhungRealPoly`, `Papers.arxiv_2011_06344.markowskyPhungRealPoly_unitMomentGrowth_and_criticalMax`, `Papers.arxiv_2011_06344.not_mugerTusetCriticalValueConjecture`, `Papers.arxiv_2011_06344.supNormMomentConjectureOn_iff_of_lt` |
| Lines 108–139 (Proposition 3, parabolic arcs, inverse branch on $\mathbb{C} \setminus (-\infty, 1]$, Cauchy contour deformation, $ML$-inequality) | `Papers/arxiv_2011_06344/ContourCounterexample.lean` | `Papers.arxiv_2011_06344.markowskyPhungComplexPoly`, `Papers.arxiv_2011_06344.reflectedSqrt`, `Papers.arxiv_2011_06344.markowskyPhungInv`, `Papers.arxiv_2011_06344.parabolicContour_integral_eq_circularContour_integral`, `Papers.arxiv_2011_06344.exists_norm_intervalMoment_markowskyPhungComplexPoly_le`, `Papers.arxiv_2011_06344.markowskyPhungComplexPoly_sup_and_asympMomentGrowth` |
| Lines 140–160 (normalized ratio $\kappa(g)$, $\kappa(f) \le \sqrt{17}/5$, Open Questions 1–4, optimal constants, eliminated families) | `Papers/arxiv_2011_06344/MomentRatioQuestions.lean` | `Papers.arxiv_2011_06344.momentSupRatio`, `Papers.arxiv_2011_06344.momentSupRatio_markowskyPhungComplexPoly_le`, `Papers.arxiv_2011_06344.UniversalKappaLowerBoundQuestion`, `Papers.arxiv_2011_06344.DegreeKappaLowerBoundQuestion`, `Papers.arxiv_2011_06344.optimalUniversalKappa`, `Papers.arxiv_2011_06344.optimalDegreeKappa`, `Papers.arxiv_2011_06344.SubEndpointMomentGrowthQuestion` |
