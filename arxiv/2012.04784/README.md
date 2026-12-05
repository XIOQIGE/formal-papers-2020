# Formalization of `arXiv:2012.04784`

Lean 4 formalization of *The difference vectors for convex sets and a resolution of the geometry
conjecture* by Salihah Alwadani, Heinz H. Bauschke, Julian P. Revalski, and Xianfu Wang
(`arXiv:2012.04784`, version dated May 28, 2021 in the source archive).

## Formalization Notes

This document records differences from the source statements observed in the compiled source
`finalandarxiv.tex` of Salihah Alwadani, Heinz H. Bauschke,
Julian P. Revalski, and Xianfu Wang, *The difference vectors for convex sets and a resolution of
the geometry conjecture* (`arXiv:2012.04784`, version dated May 28, 2021). Both items are minor
repairable typographical slips; every downstream result in the paper holds as stated once
repaired.

### 1. Third component of $\mathbf{e}$ in Theorem 5.1

- **Location**: `finalandarxiv.tex:1669` (,
  inside Theorem ).
- **Printed statement**:
  $$\mathbf{e} = (e_1, e_2, e_3) = \tfrac{1}{6}\big(-3y_1 + y_2 - y_3,\; -y_1 - 3y_2 + y_3,\; y_1 - y_3 - 3y_3\big).$$
- **Note**: The third coordinate prints $y_1 - y_3 - 3y_3$ instead of $y_1 - y_2 - 3y_3$.
  By contrast, the preceding matrix formula (, line 1629), the sequential
  condition (, line 1656), and both Section 5.3 calculations (lines 1851
  and 1932) use the correct expression $\frac{1}{6}(y_1 - y_2 - 3y_3)$.
- **Formal disproof of the printed formula**:
  `Papers.arxiv_2012_04784.printed_verifyby3e_third_ne_diffVectE`
  (`Papers/arxiv_2012_04784/ExponentialEpigraph.lean`) proves under standard Lean axioms that on
  the Section 5.3.1 example $C_1 = \mathbb{R} \times \{0\}$, $C_2 = \mathbb{R} \times \{1\}$,
  $C_3 = \mathrm{epi}(\exp)$ in $\mathbb{R}^2$, where
  $\mathbf{y} = ((0, 1), (0, -1), (0, 0))$, the printed third coordinate evaluates to
  $(0, 1/6)$ whereas the true $e_3$ equals $(0, 1/3) \neq (0, 1/6)$.
- **Formal repair**:
  `Papers.arxiv_2012_04784.diffVectE_three_eq`,
  `Papers.arxiv_2012_04784.diffVectE_three_eq_of_eq`, and
  `Papers.arxiv_2012_04784.eq_diffVectE_and_diffVectV_of_verify_three`
  (`Papers/arxiv_2012_04784/ThreeSets.lean`) prove the repaired coordinate formula
  $e_3 = \frac{1}{6}(y_1 - y_2 - 3y_3)$.

### 2. Minkowski-sum representation of $\mathrm{epi}(\exp)$ in Section 5.3

- **Location**: `finalandarxiv.tex:1798` (Section ).
- **Printed statement**:
  $$\mathrm{epi}(\exp) = \{(\xi, \eta) \in \mathbb{R}^2 \mid \exp(\xi) \le \eta\} = \mathrm{gra}(\exp) + (\{0\} \times \mathbb{R}).$$
- **Note**: Adding $\{0\} \times \mathbb{R}$ to $\mathrm{gra}(\exp)$ yields all of
  $\mathbb{R}^2$ rather than $\mathrm{epi}(\exp)$; the intended second summand is the upward
  vertical ray $\{0\} \times \mathbb{R}_+$ (matching the paper's own parameterization
  $(\gamma_3, \exp(\gamma_3) + \delta_3)$ with $\delta_3 \in \mathbb{R}_+$ on lines 1859–1860
  and 1939–1940).
- **Formal disproof of the printed formula**:
  `Papers.arxiv_2012_04784.expEpigraph_ne_expGraph_add_verticalLine`
  (`Papers/arxiv_2012_04784/ExponentialEpigraph.lean`) proves under standard Lean axioms that
  `expEpigraph ≠ expGraph + verticalLine`, witnessed by $(0, 0) = (0, 1) + (0, -1) \in
  \mathrm{gra}(\exp) + (\{0\} \times \mathbb{R})$ while $\exp(0) = 1 > 0$.
- **Formal repair**:
  `Papers.arxiv_2012_04784.expEpigraph_eq_expGraph_add_verticalRay`
  (`Papers/arxiv_2012_04784/ExponentialEpigraph.lean`) proves
  $\mathrm{epi}(\exp) = \mathrm{gra}(\exp) + (\{0\} \times \mathbb{R}_+)$.

## Source & Attribution

- **Title**: *The difference vectors for convex sets and a resolution of the geometry conjecture*
- **Author(s)**: Salihah Alwadani, Heinz H. Bauschke, Julian P. Revalski, Xianfu Wang
- **Copyright**: Copyright © 2020 Salihah Alwadani, Heinz H. Bauschke, Julian P. Revalski, Xianfu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.04784 (`arXiv:2012.04784`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, proposition, theorem, corollary, fact, example, table entry, and
  remark across Sections 1–7 of `finalandarxiv.tex` (excluding the
  prose-only conclusion in Section 8 and acknowledgments) is formalized inside
  `namespace Papers.arxiv_2012_04784` and re-exported by `Papers/arxiv_2012_04784.lean`.
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
  zero `sorry`s and zero external `megatheorem`s.
- Two minor repairable typographical slips in the compiled source (`finalandarxiv.tex:1669` and
  `finalandarxiv.tex:1798`) are formally disproved on genuine carriers and repaired; see
  `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2012_04784/`)

| Module | Paper Section(s) | Main Contents |
| --- | --- | --- |
| `Defs.lean` | §1.1, §2.1–2.2 | `IsConvexSetFamily`, cyclic projections `cyclicProj`, fixed-point sets `fixedSetF` (`e:defF_i`), product set `bC`, diagonal `bD`, shift `bR`, weighted shift `bQ`, skew operator `bT`, and cycle set `bZ`. |
| `ShiftOperators.lean` | §2 (`s:aux`) | Attouch–Théra primal/dual formulation (`e:ATprimal`, `e:ATdual`, `e:cycletodual`, `e:dualtocycles`), `F_i = (· i) '' bZ`, and shift/skew operator identities (`p:200715a`, `p:200715b`, `p:200715c`, `e:200715a`, `e:200715b`, `e:200705e`). |
| `GeometryConjecture.lean` | §3 (`s:main`) | Unique solution `diffDualY` (`e:200705a`), `diffVectE` (`e:defofe`), certificate characterization (`p:verifyby`), cycle-set formula (`e:main0`, `e:main1`), orthogonal decomposition (`c:Shawn`), difference vector `diffVectV` (`e:defbv`, `e:yfromv`, `e:anotherbv`), and resolution of the geometry conjecture (`t:main`). |
| `TwoSets.lean` | §4 (`s:m=2`, `s:2lines`) | Specialization to $m = 2$, $\mathbf{v} = (P_{\overline{C_2-C_1}}(0), P_{\overline{C_1-C_2}}(0))$, and explicit parallel and non-parallel two-line formulas. |
| `ThreeSets.lean` | §5.1–5.2 (`s:m=3`, `sss:para`, `sss:notpara`) | Explicit $m = 3$ matrix formulas (`e:coldday0`, `e:coldday1`), certificate theorem (`t:verifyby3`, with repaired `e:verifyby3e`), and parallel and non-parallel three-line formulas. |
| `ExponentialEpigraph.lean` | §5.3 (`ss:expo`, `sss:nocycles`) | Epigraph of $\exp$ with two horizontal lines in $\mathbb{R}^2$: ordering with cycles (including Figure 1 cycles and $F_3 = \mathbb{R}_- \times \{1\}$), ordering without cycles ($F_3 = \emptyset$, $\mathbf{Z} = \emptyset$), and formal disproofs/repairs of the two typographical slips in `## Formalization Notes`. |
| `BanachSpectral.lean` | §6 (`tab:table1`) | Kronecker matrix representations of $\mathbf{R}$, $\mathbf{T}$, and $\frac{1}{2}\mathrm{Id} - \mathbf{T}$; Table 1 Gram matrices, spectral decompositions, eigenvalues with multiplicities, and exact operator norms for $m \in \{2, 3, 4, 5, 6\}$. |
| `BanachContraction.lean` | §6 (`s:Banach`, `f:Seeger`) | Fixed-point equation $(\mathrm{Id} - \mathbf{P})(\frac{1}{2}\mathbf{y} - \mathbf{T}\mathbf{y}) = \mathbf{y}$ (`e:200805g`), Banach contraction convergence for $m \le 5$, strict operator norm bound $> 1$ for $m \ge 7$, and Seeger's alternating projection algorithm (`f:Seeger`). |
| `ForwardBackwardSplitting.lean` | §7 (`s:fb`) | Attouch–Théra dual splitting formulation (`p:gencycle`, `e:200806a`, `e:200723a`, `e:200806b`), strong convergence of forward–backward iterates to $\mathbf{e}$, $\mathbf{y}$, and $\mathbf{v}$ (`t:fb`, `e:fbe`, `e:fby`, `e:fbv`), and step-size analysis for $\gamma = m / (m + 2)$ (`e:crazy`, `e:crazy2`, `e:crazy3`). |

### Reusable Library Modules (`PaperLib/Optimization/MonotoneOperator/`)

- `PaperLib.Optimization.MonotoneOperator.FiniteOrderIsometry`: finite-order linear isometries
  on Hilbert spaces, diagonal subspaces, weighted shift operators, skew displacement operators, and
  inversion of $\frac{1}{2}\mathrm{Id} + T$ on $\mathrm{Fix}(R)^\perp$.
- `PaperLib.Optimization.MonotoneOperator.ForwardBackwardExt`: averaged operator composition,
  cocoercive forward steps, forward–backward splitting operator `forwardBackwardStep` and relaxed
  iteration `forwardBackwardSeq`, Fejér monotonicity, strong convergence of $B(x_n)$, and weak
  convergence under relaxation-series divergence.
- `PaperLib.Optimization.MonotoneOperator.SeegerProjection`: Seeger's alternating projection
  method for projecting onto the closure of the sum of a closed convex set and a closed subspace.
