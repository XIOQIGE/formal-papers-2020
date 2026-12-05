# Interval Propagation through the Discrete Fourier Transform

## Formalization Notes

The notes below record mathematical discrepancies and typographical notes identified in `arXiv:2012.09778v1` during formalization.

### 1. Minimum Amplitude When the Origin Lies Outside the Convex Hull (Section 7, Listing 6)

- **Source location**: Section 7 (lines 335–336) and Listing 6 (`AmplitudeBounds`, lines 360–364) of `arXiv:2012.09778v1`.
- **Source statement**: Section 7 states that the minimum and maximum DFT amplitudes correspond to the endpoints on the convex hull that are nearest and furthest from the origin whenever the convex hull does not enclose the origin, and Listing 6 computes the lower amplitude bound in that branch via `numpy.argmin([abs(h) for h in convhull])` (the minimum modulus among the convex-hull vertices).
- **Note**: While the *maximum* of the Euclidean norm $z \mapsto |z|$ over a compact convex polygon $\operatorname{conv}(H_N) \subset \mathbb{C}$ is always attained at an extreme vertex in $H_N$ (by convexity of $|\cdot|$), the *minimum* of $|z|$ over $\operatorname{conv}(H_N)$ when $0 \notin \operatorname{conv}(H_N)$ can be attained at an interior point of an edge (the orthogonal projection of $0$ onto a bounding line segment) rather than at a vertex. Thus $\min_{z \in \operatorname{conv}(H_N)} |z| \le \min_{v \in H_N} |v|$, and the inequality can be strict.
- **Concrete counterexample (`errata_vertex_min_counterexample` in `Papers/arxiv_2012_09778/AmplitudeBounds.lean`)**:
  - Take signal length $N = 4$, frequency $k = 1$, and interval signal $\overline{\underline{x}} = ([1, 1], [-1, 1], [0, 0], [0, 0])$.
  - For any $x \in \overline{\underline{x}}$, $\mathcal{F}(x)_1 = x_0 - i x_1 - x_2 + i x_3 = 1 - i x_1$, so the exact DFT image is the vertical segment $\{1 - i y \mid y \in [-1, 1]\} = \operatorname{conv}\{1 - i, 1 + i\}$, whose vertex set is $H_4 = \{1 - i, 1 + i\}$.
  - Every point in $\operatorname{conv}(H_4)$ has real part $1 \ne 0$, so $0 \notin \operatorname{conv}(H_4)$.
  - Both vertices $v \in \{1 - i, 1 + i\}$ satisfy $|v| = \sqrt{1^2 + (\pm 1)^2} = \sqrt{2}$, so the minimum amplitude over the vertices is $\sqrt{2}$.
  - However, the admissible signal $x = (1, 0, 0, 0) \in \overline{\underline{x}}$ has $|\mathcal{F}(x)_1| = |1| = 1 < \sqrt{2}$, so the true minimum amplitude is $1$.
- **Formalization**: `Papers/arxiv_2012_09778/AmplitudeBounds.lean` proves the exact characterizations `inf_amplitudeRange_eq_inf_convexHull` ($\inf \{|\mathcal{F}(x)_k| \mid x \in \overline{\underline{x}}\} = \inf \{|z| \mid z \in \operatorname{conv}(H_N)\}$), `inf_amplitudeRange_eq_zero_iff` ($\inf \{|\mathcal{F}(x)_k| \mid x \in \overline{\underline{x}}\} = 0 \iff 0 \in \operatorname{conv}(H_N)$), and the valid upper bound `inf_amplitudeRange_le_min_selective` ($\inf \{|\mathcal{F}(x)_k| \mid x \in \overline{\underline{x}}\} \le \min_{v \in H_N} |v|$).

### 2. Typographical Indices in Code Listings 4 and 5 (Sections 5 and 6)

- **Source location**: Section 5, Listing 4 (`Selective`, line 275), and Section 6, Listing 5 (`RigorousBox`, line 300) of `arXiv:2012.09778v1`.
- **Formalization note**: In Listing 4 (`Selective`), the loop over `n` writes `exp(-2*pi*1j*k*0/N)` instead of `exp(-2*pi*1j*k*n/N)`; in Listing 5 (`RigorousBox`), the loop over `n` writes `intervalsignal[k]` instead of `intervalsignal[n]`. Following Equation (1), the mathematical recurrences in `Papers/arxiv_2012_09778/Defs.lean` (`bruteForceEndpointsPrefix`, `IsSelectiveTrace`, `boundingBoxPrefix`) use the sample index $n$.

## Source & Attribution

- **Title**: *Interval propagation through the discrete Fourier transform*
- **Author(s)**: Marco De Angelis, Marco Behrendt, Liam Comerford, Yuanjin Zhang, Michael Beer
- **Copyright**: Copyright © 2020 Marco De Angelis, Marco Behrendt, Liam Comerford, Yuanjin Zhang, Michael Beer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.09778 (`arXiv:2012.09778v1`); arXiv eess.SP (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes the mathematical definitions, propagation methods, and amplitude-bound theorems of Marco De Angelis, Marco Behrendt, Liam Comerford, Yuanjin Zhang, and Michael Beer, *"Interval propagation through the discrete Fourier transform"* (`arXiv:2012.09778v1`). All results are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and `PaperLib` real and complex interval arithmetic (`NumericalAnalysis.RealInterval`, `NumericalAnalysis.ComplexRectInterval`) and real convex hulls (`convexHull ℝ`).

### Main Formalized Results

1. **Problem Statement & Constant-Precision Decomposition (`Defs.lean`, Section 2)**:
   - Formalizes real interval signals $\overline{\underline{x}} : \mathrm{Fin}\,N \to \mathrm{RealInterval}$, the $k$-th discrete Fourier transform coefficient $\mathcal{F}(x)_k = \sum_{n=0}^{N-1} x_n e^{-i 2\pi k n / N}$, and the constant-precision decomposition $\overline{\underline{x}}_n = x_{0,n} + \xi [-1, 1]$ (`constPrecisionSignal`, `mem_constPrecisionSignal_iff`, `dftCoeff_constPrecision`).
2. **Interval Arithmetic & Tight Rectangular Bounding Box (`IntervalBox.lean`, Sections 3, 3.1, 6)**:
   - Verifies the paper's real interval arithmetic rules for addition, scalar multiplication, squaring, and square roots (`smul_eq_ite`, `sq_eq_cases`).
   - Proves that the componentwise rectangular bounding box (`boundingBox`) encloses every realizable DFT coefficient (`mem_boundingBox`) and every brute-force endpoint (`boundingBox_encloses_bruteForce`), and is **tight** in both real and imaginary parts—its lower and upper endpoints equal the exact infimum and supremum of $\mathrm{Re}(\mathcal{F}(x)_k)$ and $\mathrm{Im}(\mathcal{F}(x)_k)$ and are attained by extreme corner signals (`exists_corner_re_lo`, `exists_corner_re_hi`, `exists_corner_im_lo`, `exists_corner_im_hi`, `boundingBox_re_tight`, `boundingBox_im_tight`).
   - Proves that evaluating the amplitude formula via real interval arithmetic (`iaAmplitude`) yields a rigorous outer enclosure of $\{|\mathcal{F}(x)_k| \mid x \in \overline{\underline{x}}\}$ (`norm_dftCoeff_mem_iaAmplitude`).
3. **Brute-Force Endpoint Propagation & Selective Convex-Hull Invariance (`SelectiveHull.lean`, Sections 4–5)**:
   - Proves that iterative brute-force corner propagation (`bruteForceEndpoints`) produces at most $2^N$ complex endpoints (`bruteForceEndpoints_card_le`) whose convex hull equals the exact DFT image $\{\mathcal{F}(x)_k \mid x \in \overline{\underline{x}}\}$ (`dftCoeff_image_eq_convexHull_bruteForce`).
   - Proves by induction that any selective trace (`IsSelectiveTrace`) retaining a convex-hull-generating subset at every step preserves the exact convex hull at every iteration (`selectiveTrace_convexHull_eq`), so $\operatorname{conv}(H_N) = \{\mathcal{F}(x)_k \mid x \in \overline{\underline{x}}\}$ (`dftCoeff_image_eq_convexHull_selective`) and $\operatorname{conv}(H_N)$ is tightly inscribed in `boundingBox` (`convexHull_selective_subset_boundingBox`).
   - Constructs an explicit witness proving `IsSelectiveTrace` is inhabited for every interval signal and frequency (`exists_selectiveTrace`).
4. **Exact Amplitude Bounds & Discrepancy Analysis (`AmplitudeBounds.lean`, Section 7)**:
   - Proves that the exact amplitude range $\{|\mathcal{F}(x)_k| \mid x \in \overline{\underline{x}}\}$ is a compact interval `[sInf, sSup]` (`amplitudeRange_eq_Icc`) contained in `iaAmplitude` (`iaAmplitude_encloses_amplitudeRange`).
   - Proves that the maximum amplitude is always attained at a vertex of the selective convex hull (`sup_amplitudeRange_eq_max_selective`).
   - Proves that the minimum amplitude equals $\inf \{|z| \mid z \in \operatorname{conv}(H_N)\}$ (`inf_amplitudeRange_eq_inf_convexHull`), equals $0$ if and only if $0 \in \operatorname{conv}(H_N)$ (`inf_amplitudeRange_eq_zero_iff`), and is bounded above by the minimum vertex amplitude (`inf_amplitudeRange_le_min_selective`). See `## Formalization Notes` for a concrete counterexample (`errata_vertex_min_counterexample`) showing that when $0 \notin \operatorname{conv}(H_N)$, the minimum amplitude can be attained on an interior edge point rather than a vertex.

## Module Map

- [`Papers/arxiv_2012_09778.lean`](Papers/arxiv_2012_09778/): Root umbrella importing all submodules.
- [`Papers/arxiv_2012_09778/Defs.lean`](Papers/arxiv_2012_09778/Defs.lean): Core definitions and definitional API.
- [`Papers/arxiv_2012_09778/IntervalBox.lean`](Papers/arxiv_2012_09778/IntervalBox.lean): Interval arithmetic rules, tight rectangular bounding box, and interval-arithmetic amplitude enclosure.
- [`Papers/arxiv_2012_09778/SelectiveHull.lean`](Papers/arxiv_2012_09778/SelectiveHull.lean): Brute-force endpoint characterization and selective convex-hull pruning invariance.
- [`Papers/arxiv_2012_09778/AmplitudeBounds.lean`](Papers/arxiv_2012_09778/AmplitudeBounds.lean): Exact maximum/minimum amplitude theorems, enclosure comparisons, and counterexample.
- `## Formalization Notes`: Statement discrepancies and formalization notes relative to `arXiv:2012.09778v1`.
