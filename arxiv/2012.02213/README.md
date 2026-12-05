# Iterated Linear Optimization (`arXiv:2012.02213v1`)

Lean 4 formalization of **Iterated Linear Optimization** by Pedro Felzenszwalb, Caroline Klivans,
and Alice Paul (`arXiv:2012.02213v1`).

## Formalization Notes

The notes below record compiled-source statement discrepancies identified while formalizing
Pedro Felzenszwalb, Caroline Klivans, and Alice Paul, *Iterated Linear Optimization*,
`arXiv:2012.02213v1` (`iteration.tex`). Every item below applies to
`arXiv:2012.02213v1`, respects the standing assumptions of the paper, and is accompanied by both a
compiling Lean 4 counterexample (or witness) and the corresponding amended statement.

### 1. Origin Fixed Point and Radial-Segment Trajectories in Section 3 (`iteration.tex`, lines 252–277, 333–343, and 359–364, `arXiv:2012.02213v1`)

* **Source location**:
  * Section 3, Example 3 (, `iteration.tex`, lines 252–268, `arXiv:2012.02213v1`),
    Example 4 (, `iteration.tex`, lines 270–277, `arXiv:2012.02213v1`), and the
    three-dimensional cone example (Example 5, `iteration.tex`, lines 333–343, `arXiv:2012.02213v1`).
  * Subsection 3.1, Definition 7 (`iteration.tex`, lines 359–364,
    `arXiv:2012.02213v1`).
* **Note**:
  1. Under the standing assumption in Section 2 (`iteration.tex`, lines 105–106) that $\Delta$ is a
     compact convex set containing the origin $0 \in \Delta$, every point of $\Delta$ maximizes
     $y \mapsto 0 \cdot y$, so $T(0) = \Delta$ and $0 \in T(0)$ is always a fixed point in addition
     to the boundary fixed points $\{A, R\}$ on the off-centered disk and
     $\{A_1, A_2, R_1, R_2\}$ on the origin-centered ellipse.
  2. Definition 7 defines a fixed point $x$ to be *repelling* if there exists $\varepsilon > 0$
     such that every trajectory starting at $x_0 \neq x$ with $\|x - x_0\| < \varepsilon$ reaches
     some $x_n$ with $\|x_n - x\| > \varepsilon$. Whenever $\Delta$ is convex, $0 \in \Delta$,
     $x \neq 0$, and $T(x) = \{x\}$, radial points $x_0 = (1 - \delta) x \in \Delta$
     ($0 < \delta < 1$) satisfy $x_0 \neq x$, $\|x - x_0\| = \delta \|x\|$, and
     $T(x_0) = T(x) = \{x\}$, so $x_k = x$ for all $k \ge 1$. Consequently, smooth boundary fixed
     points with $T(x) = \{x\}$ — including $R$ on an off-centered disk containing $0$ in its
     interior and $(0, \pm b)$ on an origin-centered ellipse — do not satisfy the literal condition
     unless initial points on the positive ray $\{t x : t > 0\}$ are excluded. For the same reason,
     on an off-centered disk $\overline{B}(c, r)$ with $0 < \|c\| < r$, trajectories starting on
     $\{-t c : t \ge 0\} \cap \Delta$ (at $0$ or along the radial segment $(0, R]$) need not
     converge to $A$.
  3. In the three-dimensional circular cone example (`iteration.tex`, lines 336–340), the middle
     circle $C$ on the lateral face consists entirely of fixed points, so arbitrarily close fixed
     points $q \in C \setminus \{p\}$ admit constant trajectories remaining at distance
      $\|q - p\| < \varepsilon$ from $p$; hence points of $C$ are neither literally repelling nor
      off-ray repelling. In addition, on the negative vertical axis $u_0 = u_1 = 0$, $u_2 < 0$ below
      $C$, $T(u)$ is the entire circular base disk $\{z \in \Delta : z_2 = -1\}$ rather than the base
      rim circle $B$ alone, and the base center $(0, 0, -1) \notin B$ is itself an additional fixed
      point.
* **Lean counterexamples**:
  * `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_of_zero_mem_of_linOptSet_eq_singleton` and
    `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_parabolicCap_apex`
    (`Papers/arxiv_2012_02213/IteratedOpt.lean`).
  * `Papers.arxiv_2012_02213.offCenterDisk_zero_and_ray_counterexample`,
    `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_diskNearFixedPt`,
    `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_ellipseMinorPos`,
    `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_ellipseMinorNeg`,
    `Papers.arxiv_2012_02213.linOptSet_circularCone_of_neg_axis`,
    `Papers.arxiv_2012_02213.circularCone_neg_axis_counterexample`,
    `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_circularCone_of_mem_coneMidCircle`, and
    `Papers.arxiv_2012_02213.not_isRayRepellingLinOptFixedPt_circularCone_of_mem_coneMidCircle`
    (`Papers/arxiv_2012_02213/GeometricExamples.lean`).
* **Amended statements**:
  * Off-ray repelling predicate `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt`, satisfied by the
    parabolic-cap apex (`Papers.arxiv_2012_02213.isRayRepellingLinOptFixedPt_parabolicCap_apex`), the near
    disk fixed point (`Papers.arxiv_2012_02213.isRayRepellingLinOptFixedPt_diskNearFixedPt`), and the minor-axis
    ellipse fixed points (`Papers.arxiv_2012_02213.isRayRepellingLinOptFixedPt_ellipseMinorPos`,
    `Papers.arxiv_2012_02213.isRayRepellingLinOptFixedPt_ellipseMinorNeg`).
  * Exact fixed-point classifications and global convergence off the exceptional ray/axis:
    `Papers.arxiv_2012_02213.isLinOptFixedPt_closedBall_iff`,
    `Papers.arxiv_2012_02213.tendsto_diskFarFixedPt_of_isLinOptIterSeq`,
    `Papers.arxiv_2012_02213.isLinOptFixedPt_planarEllipse_iff`, and
    `Papers.arxiv_2012_02213.linOptSet_circularCone_of_two_mul_lt`
    (`Papers/arxiv_2012_02213/GeometricExamples.lean`).

### 2. Non-Diagonal Objective Requirement in Lemma 9(b) (, `iteration.tex`, lines 452–486, `arXiv:2012.02213v1`)

* **Source location**: Subsection 4.1, Lemma 9(b)
  (, `iteration.tex`, lines 452–486, `arXiv:2012.02213v1`).
* **Note**: For $M \in \mathcal{S}(n)$ and $X \in T(M)$ with unit-vector Gram representation
  $X_{i,j} = \langle v_i, v_j \rangle$, part (b) asserts that $(v_1, \dots, v_n)$ are linearly
  dependent and $\mathrm{rank}(X) < n$. In the proof (`iteration.tex`, lines 478–479), when the
  Lagrange multiplier satisfies $\lambda_i = 0$, the equation
  $\sum_{j \neq i} M_{i,j} v_j = 0$ yields a nontrivial linear dependence among $\{v_j : j \neq i\}$
  only if some off-diagonal entry $M_{i,j}$ ($j \neq i$) is nonzero. When $M$ is diagonal,
  $\langle M, Y \rangle_F = \mathrm{tr}(M)$ for all $Y \in \mathcal{L}_n$, so $T(M) = \mathcal{L}_n$;
  in particular, $M = X = I_3 \in \mathcal{L}_3$ with the standard orthonormal basis of $\mathbb{R}^3$
  satisfies $X \in T(M)$ while $(v_1, v_2, v_3)$ is linearly independent and $\mathrm{rank}(I_3) = 3$.
  Parts (a) and (c) hold without restriction for all $M \in \mathcal{S}(n)$.
* **Lean counterexample**:
  * `Papers.arxiv_2012_02213.lem_local_part_b_counterexample_one_three` and
    `Papers.arxiv_2012_02213.linOptSet_elliptope_of_isDiag`
    (`Papers/arxiv_2012_02213/ElliptopeFixedPoints.lean`).
* **Amended statements**:
  * `Papers.arxiv_2012_02213.not_linearIndependent_and_rank_lt_of_mem_linOptSet_elliptope` (under
    `¬ M.toMatrix.IsDiag`) and the exact characterization
    `Papers.arxiv_2012_02213.forall_rank_lt_of_mem_linOptSet_elliptope_iff`
    (`Papers/arxiv_2012_02213/ElliptopeFixedPoints.lean`).

### 3. Reciprocal Diagonal Entries in the Inline Examples Following Proposition 12 (`iteration.tex`, lines 533–557, `arXiv:2012.02213v1`)

* **Source location**: Subsection 4.1, inline examples after
  Proposition 12 (, `iteration.tex`, lines 533–557, `arXiv:2012.02213v1`).
* **Note**: For the irreducible matrix $X \in \mathcal{L}_3$ with first row $(1, -1, -1)$
  (`iteration.tex`, lines 534–544), the text displays $D = \frac{1}{3} I_3$ for $X^2 = D X$, and for
  the reducible block-diagonal matrix $\mathrm{diag}(1, J_2) \in \mathcal{L}_3$ (`iteration.tex`,
  lines 547–557), it displays $D = \mathrm{diag}(1, \frac{1}{2}, \frac{1}{2})$. By Proposition 10
  ($D_{i,i} = \sum_j X_{i,j}^2 \ge 1$), the diagonal factors in $X^2 = D X$ are $D = 3 I_3$ and
  $D = \mathrm{diag}(1, 2, 2)$ rather than their reciprocals.
* **Lean counterexamples**:
  * `Papers.arxiv_2012_02213.signedRankOneFinThree_sq_ne_one_third_diagonal_mul` and
    `Papers.arxiv_2012_02213.symmFinThree_zero_zero_one_sq_ne_inv_diagonal_mul`
    (`Papers/arxiv_2012_02213/ElliptopeExamples.lean`).
* **Amended statements**:
  * `Papers.arxiv_2012_02213.signedRankOneFinThree_sq_eq_three_diagonal_mul`,
    `Papers.arxiv_2012_02213.symmFinThree_zero_zero_one_sq_eq_diagonal_mul`, and
    `Papers.arxiv_2012_02213.not_exists_const_one_two_two`
    (`Papers/arxiv_2012_02213/ElliptopeExamples.lean`).

### 4. Positive Semidefiniteness of $M$ in Proposition 13 (, `iteration.tex`, lines 562–570, `arXiv:2012.02213v1`)

* **Source location**: Subsection 4.1, Proposition 13
  (, `iteration.tex`, lines 562–570, `arXiv:2012.02213v1`).
* **Note**: Proposition 13 states that $Y$ lies in the normal cone of $\mathcal{L}_n$ at $X$
  if and only if $Y = D - M$ where $D$ is diagonal and $X \cdot M = 0$. As in the cited Proposition
  2.3 of Laurent and Poljak (*Linear Algebra and its Applications* 223/224, 1995, pp. 439–461) — and
  as needed for the equivalence $M = \sum_{j=1}^p w(j) w(j)^\top$ ($w(j) \in \ker X$) noted on
  line 569 — the matrix $M$ must also be positive semidefinite ($M \succeq 0$). Without $M \succeq 0$,
  taking $X = J_2 \in \mathcal{L}_2$, $D = 0$, $M = -(1, -1)^\top (1, -1)$, and
  $Y = (1, -1)^\top (1, -1)$ satisfies $X \cdot M = 0$ and $Y = D - M$, while
  $\langle Y, I_2 - J_2 \rangle_F = 2 > 0$ so $Y \notin N(\mathcal{L}_2, J_2)$.
* **Lean counterexample**:
  * `Papers.arxiv_2012_02213.prop_laurent_counterexample_without_posSemidef`
    (`Papers/arxiv_2012_02213/ElliptopeFixedPoints.lean`).
* **Amended statements**:
  * `Matrix.SymmFrobenius.mem_convexNormalCone_elliptope_iff` and
    `Matrix.SymmFrobenius.posSemidef_and_inner_eq_zero_iff_exists_outerSelf_ker`
    (`PaperLib/Optimization/Conic/Elliptope/NormalCone.lean`).

### 5. Interior Rank-3 Fixed Point $I_3$ in Example 16 (, `iteration.tex`, lines 669 and 671–758, `arXiv:2012.02213v1`)

* **Source location**: Subsection 4.2, Example 16
  (, `iteration.tex`, lines 669 and 671–758, `arXiv:2012.02213v1`).
* **Note**: Example 16 introduces a complete listing of the fixed points of $T$ in
  $\mathcal{L}_3$ and enumerates $4$ irreducible rank-1 vertices, $6$ reducible rank-2 edge
  midpoints, and $4$ irreducible rank-2 face centers ($14$ matrices). Those $14$ matrices exhaust
  all boundary ($\mathrm{rank}(X) < 3$) fixed points of $\mathcal{L}_3$; in addition, the identity
  matrix $I_3 \in \mathcal{L}_3$ (corresponding to the origin $(0, 0, 0)$ in the off-diagonal
  visualization of lines 414–421) satisfies $T(I_3) = \mathcal{L}_3$ and $I_3^2 = I_3$, and is the
  unique rank-3 fixed point of $\mathcal{L}_3$, bringing the total number of fixed points in
  $\mathcal{L}_3$ to $15$.
* **Lean witnesses and repaired classification**:
  * `Papers.arxiv_2012_02213.isLinOptFixedPt_elliptope_three_and_rank_eq_three_iff`,
    `Papers.arxiv_2012_02213.mem_l3BoundaryFixedPtSet_iff_isLinOptFixedPt_and_rank_lt`,
    `Papers.arxiv_2012_02213.card_l3BoundaryFixedPtSet`,
    `Papers.arxiv_2012_02213.isLinOptFixedPt_elliptope_three_iff`, and
    `Papers.arxiv_2012_02213.card_l3FixedPtSet` (`Papers/arxiv_2012_02213/ElliptopeExamples.lean`).

## Source & Attribution

* **Title**: *Iterated Linear Optimization*
* **Authors**: Pedro Felzenszwalb, Caroline Klivans, and Alice Paul
* **Copyright**: Copyright © 2020 Pedro Felzenszwalb, Caroline Klivans, and Alice Paul (retained
  under the Creative Commons Attribution 4.0 International license)
* **Source**: https://arxiv.org/abs/2012.02213 (`arXiv:2012.02213v1`, published 2020-12-03;
  compiled TeX source `iteration.tex`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2012_02213.lean` and
  `Papers/arxiv_2012_02213/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from the source preprint `arXiv:2012.02213v1`. Mathematical
  definitions, examples, lemmas, propositions, and theorems have been translated into and machine-checked
  in Lean 4. No endorsement by or affiliation with the original authors or licensors is implied.

## Mathematical Scope & Verification

All formalized theorems and definitions are verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero `megatheorem` axioms, and
zero open-conjecture assumptions:

* **General Hilbert-space convergence and fixed-point theory (Sections 2–3)**:
  support-maximizer multifunction $T_\Delta(x) = \arg\max_{y \in \Delta} \langle x, y \rangle$,
  normal-cone duality $y \in T_\Delta(x) \iff x \in N(\Delta, y)$, first-order affine lower-bounding
  of $f(x) = \frac{1}{2}\|x\|^2$, norm-squared monotonicity, step-size decay
  $\|x_{i+1} - x_i\| \to 0$, compactness and connectedness of the limit-point set (Theorem 1),
  fixed-point membership of every limit point, single-point convergence when fixed points are
  finite, attractive and repelling / off-ray repelling stability definitions, and full analyses of
  off-centered and centered balls/disks (Example 3), origin-centered planar ellipses (Example 4),
  three-dimensional right circular cones (Example 5), and a planar parabolic cap.
* **Elliptope normal cones, vertices, algebraic fixed points, and SDP rounding (Section 4)**:
  the Frobenius symmetric matrix elliptope $\mathcal{L}_n$, unit-vector Gram representation,
  Laurent–Poljak normal-cone characterization via primal Slater semidefinite duality (Proposition 13),
  Laurent–Poljak rank-one $\pm 1$ vertex characterization and corank-one regular extreme-point
  theorem, Gram-vector optimality and diagonal-eigenmatrix relation $M X = D X$ (Lemma 9),
  necessary row-norm diagonal equation $X^2 = D X$ (Proposition 10), block-irreducibility and scalar
  reduction $D = \gamma I$ (Definition 11, Proposition 12), spectral characterization of irreducible
  fixed points (Lemma 14), global connected-component characterization $X \in \mathrm{Fix}(T) \iff
  X^2 = D X$ (Theorem 15), exhaustive classification of all $14$ boundary ($15$ total) fixed points
  in $\mathcal{L}_3$ (Example 16), the injective curve $X(c)$ in $\mathcal{L}_4$ and infinitude of
  fixed points for $n \ge 4$ (Example 17), ternary-kernel reconstruction and finiteness of regular
  fixed points in $\mathcal{L}_n$ (Lemma 18), norm-increasing curves from non-vertex fixed points
  (Proposition 19), and the equivalence between attractive fixed points and vertices of
  $\mathcal{L}_n$ together with closest-vertex SDP rounding and sign-pattern single-step stability
  (Theorem 20).
* **Informal prose commentary not formalized as separate general theorems**:
  the unnumbered smooth-boundary infinite-step and polytope finite-step convergence remarks in
  Section 3 (`iteration.tex`, lines 302–318), the heuristic principal-curvature discussion in
  Subsection 3.1 (`iteration.tex`, lines 366–383, illustrated concretely via balls, ellipses, and
  the parabolic cap), and the closing open-problem remarks on generic convergence basins $S(X)$ in
  Subsection 4.3 (`iteration.tex`, lines 929–935).
* **Statement discrepancies**: see `## Formalization Notes` for subtle boundary/origin
  cases and typographic corrections in `arXiv:2012.02213v1`, each paired with a compiling Lean
  counterexample and amended theorem.

## Section-to-Module Mapping

| Source section (`iteration.tex`) | Module | Contents |
|:--- |:--- |:--- |
| Sections 2–4 reusable elliptope & normal-cone foundations | `PaperLib/LinearAlgebra/Matrix/Elliptope/BlockIrreducible.lean`, `PaperLib/Optimization/Conic/Elliptope/{NormalCone,Vertices}.lean` | Support maximization `Optimization.linOptSet`, geometric vertices `Optimization.IsConvexVertex`, regular extreme points `Optimization.IsRegularExtremePt`, Frobenius elliptope `Matrix.SymmFrobenius.elliptope`, Laurent–Poljak normal-cone & vertex theorems, set-bipartition and eigenmatrix API for `Matrix.IsBlockIrreducible`, corank-one regular extreme points |
| Section 2 & Subsection 3.1 (, , lines 103–223, 247–251, 345–384) | `Papers/arxiv_2012_02213/IteratedOpt.lean` | `Papers.arxiv_2012_02213.IsLinOptIterSeq`, quadratic linearization, Theorem 1 (`Papers.arxiv_2012_02213.iterated_linOpt_converges`), finite-fixed-point convergence, boundary geometry, attractive / repelling / off-ray repelling predicates, interval and parabolic-cap witnesses |
| Section 3 examples (, , Cone, lines 252–343) | `Papers/arxiv_2012_02213/GeometricExamples.lean` | Off-centered & centered closed balls, origin-centered planar ellipses, and three-dimensional right circular cones |
| Section 4 & Subsection 4.1 (, , , , , , lines 385–663) | `Papers/arxiv_2012_02213/ElliptopeFixedPoints.lean` | Gram-vector optimality, non-diagonal rank drop & sharpness, diagonal-eigenmatrix necessity, Laurent–Poljak PSD counterexample, irreducible spectral characterization, connected-component block pasting, Theorem 15 |
| Subsection 4.1 inline examples & Subsection 4.2  (lines 414–421, 533–557, 671–758) | `Papers/arxiv_2012_02213/ElliptopeExamples.lean` | `Fin 3` off-diagonal parameterization, inline diagonal-factor counterexamples/repairs, complete `14`-boundary / `15`-total fixed-point classification in $\mathcal{L}_3$ |
| Subsection 4.2  & Lemma 18 (lines 760–811) | `Papers/arxiv_2012_02213/RegularFixedPoints.lean` | Curve $X(c)$ in $\mathcal{L}_4$, infinitude of fixed points for $n \ge 4$, ternary-kernel characterization and finiteness of regular fixed points in $\mathcal{L}_n$ |
| Subsection 4.3 (, , lines 813–936) | `Papers/arxiv_2012_02213/AttractiveVertices.lean` | Closest-vertex Frobenius identity and SDP rounding relaxation, norm-increasing curve from non-vertex fixed points, characterization of attractive fixed points as geometric vertices, sign-pattern stability |
| Paper umbrella | `Papers/arxiv_2012_02213.lean` | Public re-export of all paper modules |
