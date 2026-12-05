# Quantitative Diophantine Approximation with Congruence Conditions

Lean 4 formalization of Mahbub Alam, Anish Ghosh, and Shucheng Yu,
*Quantitative Diophantine approximation with congruence conditions* (`arXiv:2011.06360v2`,
`congruence_dio_v2.tex`).

## Source & Attribution

- **Title**: *Quantitative Diophantine approximation with congruence conditions*
- **Author(s)**: Mahbub Alam, Anish Ghosh, Shucheng Yu
- **Copyright**: Copyright © 2020 Mahbub Alam, Anish Ghosh, Shucheng Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.06360 (`arXiv:2011.06360v2`, `congruence_dio_v2.tex`); *Journal de Théorie des Nombres de Bordeaux* (Centre Mersenne), DOI: https://doi.org/10.5802/jtnb.1161
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every compiled definition, lemma, proposition, theorem, corollary, and
explicit norm specialization in `congruence_dio_v2.tex`, together
with full proofs of the cited homogeneous-dynamics and measure-theoretic prerequisites:

- Unimodularity of $\mathrm{SL}(d, \mathbb{R})$ and the parabolic–unipotent Haar measure
  decomposition on the big Bruhat open cell;
- Uniqueness of $\mathrm{SL}(d, \mathbb{R})$-invariant Radon measures on
  $\mathbb{R}^d \setminus \{0\}$ ($d \ge 2$) and on linearly independent pairs ($d \ge 3$);
- Standard Siegel sets, HKZ reduction, Borel fundamental domains for $\mathrm{SL}(d, \mathbb{Z})$,
  and $L^p$ integrability ($1 \le p < d$) of Siegel transforms;
- The affine congruence quotient $\mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, \mathbf{v}}$, the
  Marklof–Strömbergsson first moment formula ($d \ge 2$), and the Ghosh–Kelmer–Yu linear variance
  bound ($d \ge 3$);
- Schmidt's dyadic Borel–Cantelli counting theorem for increasing families of bounded Borel sets;
- Parabolic perturbation stability of the Diophantine target regions $E_T$ and the quantitative
  Khintchine–Groshev asymptotic formula with congruence conditions (`thm:mainresult`).

See [Formalization Notes](#formalization-notes) below for the generalization of `thm:mainresult`
and the bounded-volume counterexample and repaired forms of Proposition 2.1 (`prop:schmidtcounting`).

## Paper Modules

| Paper section / result | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 1 (`rmk:const`, `equ:dipe`), Section 2.3 (`equ:relation`, `equ:set`), Section 2.4 (`equ:ball`, `equ:volume`) | `Papers/arxiv_2011_06360/VolumeAndBalls.lean` | `normBall`, `unitBallVolume`, `unitBallVolume_supNorm`, `unitBallVolume_lpNorm`, `targetSetVec`, `diophantineCount`, `diophantineCount_eq_encard_inter`, `volume_targetSetVec_eq`, `abs_integral_sub_partialSumPsi_le` |
| Section 3 (`lem:cont`, `rmk:volume`, `equ:volume2`) | `Papers/arxiv_2011_06360/Perturbation.lean` | `lowerPerturbedSet`, `upperPerturbedSet`, `coreAnnulusSet`, `parabolicNbhd`, `lemma_parabolic_perturbation`, `volume_lowerPerturbedSet_eq`, `volume_upperPerturbedSet_eq`, `tendsto_volume_lowerPerturbedSet_div`, `tendsto_volume_upperPerturbedSet_div` |
| Section 2.1 (`equ:first`, `equ:variancebound`), Section 2.2 (`prop:schmidtcounting`, `cor:schmidtcounting`), Section 2.5 (`prop:countingfinal`) | `Papers/arxiv_2011_06360/LatticeCounting.lean` | `affineCosetSet`, `congruenceLatticeSet`, `equ_first_moment`, `equ_variance_bound`, `prop_schmidtcounting`, `prop_schmidtcounting_general`, `prop_schmidtcounting_counterexample_bounded_volume`, `cor_schmidtcounting`, `prop_countingfinal` |
| Section 1 (`thm:mainresult`, `rmk:const`), Section 3 (proof of `thm:mainresult`) | `Papers/arxiv_2011_06360/MainTheorem.lean` | `IsMinIntNormalized`, `toReal_diophantineCount_eq_ncard`, `thm_mainresult`, `rmk_const_schmidt_main_term`, `rmk_const_lpNorm_asymptotic`, `intended_domain_nonvacuity_example` |
| Umbrella export | `Papers/arxiv_2011_06360.lean` | Re-exports all four modules |

## Supporting `PaperLib` Modules

| Module | Mathematical content |
| :--- | :--- |
| `PaperLib/Dynamics/Homogeneous/SLParabolicHaar.lean` | Unimodularity of $\mathrm{SL}(d, \mathbb{R})$ and parabolic–unipotent Haar decomposition on the big Bruhat open cell |
| `PaperLib/Dynamics/Homogeneous/SLInvariantMeasure.lean` | Uniqueness of $\mathrm{SL}(d, \mathbb{R})$-invariant Radon measures on $\mathbb{R}^d \setminus \{0\}$ ($d \ge 2$) and linearly independent pairs ($d \ge 3$) |
| `PaperLib/Dynamics/Homogeneous/StandardSiegelSet.lean` | Standard Siegel sets, HKZ reduction, and Borel fundamental domains for $\mathrm{SL}(d, \mathbb{Z})$ |
| `PaperLib/Dynamics/Homogeneous/SiegelMoments.lean` | Uniform shifted-lattice point bounds, $L^p$ ($1 \le p < d$) Siegel envelope integrability, and asymptotic box-counting volume law |
| `PaperLib/Dynamics/Homogeneous/AffineSiegelTransform.lean` | Affine congruence subgroups $\Gamma_{N, v}$, invariant quotient probability measure, affine Siegel transform, and Marklof–Strömbergsson first moment formula |
| `PaperLib/Dynamics/Homogeneous/AffineSiegelVariance.lean` | Ghosh–Kelmer–Yu linear variance bound for affine lattice counting ($d \ge 3$) |
| `PaperLib/MeasureTheory/Measure/SchmidtCounting.lean` | Schmidt's dyadic Borel–Cantelli counting theorem for increasing families of bounded Borel sets |

## Formalization Notes

Source checked: `congruence_dio_v2.tex` (`arXiv:2011.06360v2`,
Mahbub Alam, Anish Ghosh, and Shucheng Yu, *Quantitative Diophantine approximation with congruence
conditions*, DOI `10.5802/jtnb.1161`).

### 1. Proposition 2.1 (, lines 286–295): missing diverging-volume hypothesis for a $g$-independent $O_\varepsilon$ constant

* **Compiled source statement**:
  In Section 2.2 (`congruence_dio_v2.tex`, lines 286–295), Proposition 2.1 states that for
  $(\mathbf{v}, N) \in \mathbb{Z}^d \times \mathbb{N}$ with $\gcd(\mathbf{v}, N) = 1$ and an
  increasing family $\{A_T\}_{T > 0} \subset \mathbb{R}^d \setminus \{\mathbf{0}\}$ of bounded
  finite-volume Borel subsets, for any $\varepsilon > 0$ and $\mu$-almost every
  $g \in \mathrm{SL}(d, \mathbb{R})$, there exists $T_g > 0$ such that for all $T > T_g$,
  $$\#\bigl(g(\mathbb{Z}^d + \tfrac{\mathbf{v}}{N}) \cap A_T\bigr) = |A_T| + O_\varepsilon(|A_T|^{1/2 + \varepsilon}).$$
  In the Notation and conventions subsection (line 243), the subscript in $O_\varepsilon$ denotes
  an implied constant depending only on $\varepsilon$ (and not on $g$).
* **Discrepancy**:
  Without assuming $\lim_{T \to \infty} |A_T| = \infty$ (or allowing the implied constant in
  $O_\varepsilon$ to depend on $g$), the stated bound with a $g$-independent constant fails for
  strictly increasing families with uniformly bounded volume $\sup_{T > 0} |A_T| < \infty$.
  Indeed, in the proof of Corollary 2.2 (line 303), the text remarks
  *"here we can apply Proposition 2.1 since $\lim_{T \to \infty} |N^{-1} A_T| = \lim_{T \to \infty} N^{-d} |A_T| = \infty$"*,
  indicating that the diverging-volume hypothesis was intended.
* **Lean counterexample**:
  `Papers.arxiv_2011_06360.prop_schmidtcounting_counterexample_bounded_volume`
  (`Papers/arxiv_2011_06360/LatticeCounting.lean`) constructs, for every $d \ge 3$, $N = 1$,
  $\mathbf{v} = \mathbf{e}_1 \in \mathbb{Z}^d$ (satisfying $\gcd(\mathbf{v}, N) = 1$), and any
  left Haar measure $\mu$ on $\mathrm{SL}(d, \mathbb{R})$, the strictly increasing family of
  bounded open annuli
  $$A_T = \{x \in \mathbb{R}^d \mid 1 < \|x\|_\infty < 2 - (2 + T)^{-1}\} \subset \mathbb{R}^d \setminus \{\mathbf{0}\}.$$
  For every $\varepsilon > 0$ and every $g$-independent constant $C > 0$, a nonempty open (hence
  positive-Haar-measure) neighborhood of a suitable diagonal matrix in $\mathrm{SL}(d, \mathbb{R})$
  places strictly more than $4^d + C \cdot (4^d)^{1/2 + \varepsilon}$ points of
  $g(\mathbb{Z}^d + \mathbf{v})$ inside $A_T$ for every $T > 0$, refuting the $g$-independent
  error bound on a set of positive measure.
* **Repaired formal statements**:
  1. `Papers.arxiv_2011_06360.prop_schmidtcounting` adds the hypothesis
     $\lim_{T \to \infty} |A_T| = \infty$ and proves the sharp bound
     $\lvert \#(g(\mathbb{Z}^d + \mathbf{v}/N) \cap A_T) - |A_T| \rvert \le |A_T|^{1/2 + \varepsilon}$
     (with $g$-independent constant $1$) for $\mu$-a.e. $g \in \mathrm{SL}(d, \mathbb{R})$.
  2. `Papers.arxiv_2011_06360.prop_schmidtcounting_general` retains arbitrary increasing
     families without assuming $\lim_{T \to \infty} |A_T| = \infty$ and proves the bound with a
     lattice-dependent constant $K_g > 0$.
* **Downstream impact**:
  None. Corollary 2.2 (`cor:schmidtcounting`), Proposition 2.3 (`prop:countingfinal`), and
  Theorem 1 (`thm:mainresult`) all explicitly assume diverging volume and hold verbatim.

### 2. Theorem 1: generalization omitting unused normalization `(equ:norma)`

* `Papers.arxiv_2011_06360.thm_mainresult` (`Papers/arxiv_2011_06360/MainTheorem.lean`)
  strictly generalizes Theorem 1 (`thm:mainresult`) by omitting the integer-minimum normalization
  `(equ:norma)` on $\nu_2$, which is not required once the lower cutoff
  $1 \le \nu_2(\mathbf{q})^n < T$ is explicitly imposed in `(equ:dipe)`. The normalization condition
  is formalized separately as `Papers.arxiv_2011_06360.IsMinIntNormalized` and verified for both
  supremum and $L^p$ norms (`isMinIntNormalized_supNorm`, `isMinIntNormalized_lpNorm`).
