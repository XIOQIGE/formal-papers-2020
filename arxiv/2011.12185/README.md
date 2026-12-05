# A generalized Montel theorem for a class of first order elliptic equations with measurable coefficients

Formalization in Lean 4 (`v4.36.0`) of Erik Duse's preprint `arXiv:2011.12185`, proving all mathematical claims unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with explicit repairs and compiling counterexamples for mathematical discrepancies identified in the source text (see [Formalization Notes](#formalization-notes)).

## Formalization Notes

This document records mathematical discrepancies between the compiled preprint `main.tex` (`arXiv:2011.12185`, Erik Duse, 2020) and the verified Lean 4 formalization, together with compiling counterexamples and amended theorems under standard Lean axioms.

### Statement and Proof Discrepancies

### 1. Omitted uniform local boundedness and closedness in Theorem 0.1 (`main.tex:196-198`)

- **Source statement**: *"Let $\Omega \subset \mathbb{C}$ be a domain and let $\mathscr{F}$ be a family of bounded holomorphic functions on $\Omega$. The $\mathscr{F}$ contains a subsequence $\{f_n\} \subset \mathscr{F}$ that converge compactly to some $f \in \mathscr{F}$."*
- **Note**:
  1. Requiring only that each individual member $f \in \mathscr{F}$ is bounded on $\Omega$ does not yield uniform boundedness on compact subsets (`TauCeti.IsLocallyBoundedOn`). On the open unit disk $\Omega = B(0,1) \subset \mathbb{C}$, the constant functions $F_n(z) = n$ are individually holomorphic and bounded on $\Omega$, yet no subsequence converges pointwise at $0$ or locally uniformly on $\Omega$.
  2. Even if $\mathscr{F}$ is uniformly bounded on $\Omega$, a compactly convergent subsequence in $\mathscr{F}$ need not have its limit inside $\mathscr{F}$ unless $\mathscr{F}$ is closed under locally uniform convergence. On $\Omega = B(0,1)$, the family $\mathscr{F} = \{z \mapsto (n + 1)^{-1} : n \in \mathbb{N}\}$ is uniformly bounded by $1$, yet the only pointwise limit $0$ does not lie in $\mathscr{F}$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2011_12185.counterexample_thm1_unbounded_family` and `Papers.arxiv_2011_12185.counterexample_thm1_limit_not_in_family` in [`WeakHypoellipticity.lean`](Papers/arxiv_2011_12185/WeakHypoellipticity.lean).
  - Amended theorems: `Papers.arxiv_2011_12185.montel_repaired`, `montel_family_repaired`, and `montel_family_closed_repaired` in [`WeakHypoellipticity.lean`](Papers/arxiv_2011_12185/WeakHypoellipticity.lean).

### 2. Omitted dependence on $M_0 < 1$ in the Caccioppoli inequalities (`eq:Cap`, `eq:Cap2`, `main.tex:288-296, 340-343`)

- **Source statements**:
  - `eq:Cap` (`main.tex:288-291`) states that for every $\varphi \in C_0^\infty(\Omega)$, the cutoff gradient bound holds with a constant $C$ depending only on $n$.
  - `eq:Cap2` (`main.tex:292-296`) states that for $U \Subset V \Subset \Omega$, $\Vert F \Vert_{W^{1,2}(U,\Lambda)} \leq C' \Vert F \Vert_{L^2(V,\Lambda)}$ with a constant $C'$ depending only on $n$, $U$, and $V$ (and `main.tex:342` writes $\Vert F \Vert_{W^{1,2}(U)} \leq \Vert F \Vert_{L^2(V)}$ with constant $1$).
- **Note**: Both Caccioppoli constants necessarily depend on the ellipticity threshold $M_0 = \Vert \mathcal{M} \Vert_{L^\infty} < 1$ and blow up as $M_0 \to 1^-$. On $\Omega = B(0,3) \subset \mathbb{R}^2$ with $U = B(0,1) \Subset V = B(0,2) \Subset \Omega$, the explicit Dirac--Beltrami solutions
  $$F_m(x_0, x_1) = e^{x_0} \cos(m x_1) \, e_\emptyset - \frac{1}{m} e^{x_0} \sin(m x_1) \, e_{\{0,1\}} \qquad (m \ge 4)$$
  have constant Beltrami coefficient of operator norm $M_0(m) = (m^2 - 1)/(m^2 + 1) < 1$ and uniformly bounded $L^2(\Omega)$ norms, while $\Vert \nabla F_m \Vert_{L^2(B(0,1))}^2 \ge \frac{\pi}{12} m \to +\infty$. Consequently, no constant $C(n)$ in `eq:Cap` and no constant $C'(n, U, V)$ (nor $C' = 1$, for any $V' \Subset \Omega$ containing $\overline{U}$) in `eq:Cap2` can hold uniformly over $M_0 < 1$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2011_12185.counterexample_eq_Cap_constant_depends_on_n` and `Papers.arxiv_2011_12185.counterexample_eq_Cap2_constant_depends_on_nUV` in [`DiracBeltramiCounterexamples.lean`](Papers/arxiv_2011_12185/DiracBeltramiCounterexamples.lean).
  - Amended theorems: `Papers.arxiv_2011_12185.diracBeltrami_caccioppoli_cutoff`, `diracBeltrami_caccioppoli_cutoff_loc` (with explicit constant $(4 / (1 - M_0))^2$), `diracBeltrami_interior_h1_bound`, and `diracBeltrami_interior_h1_bound_loc` in [`DiracBeltramiMontel.lean`](Papers/arxiv_2011_12185/DiracBeltramiMontel.lean).

### 3. Global strong $W^{1,2}(\Omega, \Lambda)$ convergence in Proposition 0.1 (`prop:Mont`, `main.tex:299-331`)

- **Source statement and proof**: Proposition 0.1 (`main.tex:299-312`) assumes $\Omega \subset \mathbb{R}^n$ is a bounded $C^2$-domain and $\sup_j \Vert F_j \Vert_{W^{1,2}(\Omega)} < +\infty$, and states that a subsequence $\{F_{j_k}\}_k$ converges (in $W^{1,2}(\Omega, \Lambda)$) to a solution $F \in W^{1,2}(\Omega, \Lambda)$. In its proof (`main.tex:326`), locally uniform $C^\infty$ convergence of harmonic Hodge--Dirac solutions $H_k \to H$ on $\Omega$ is used to deduce strong convergence $H_k \to H$ in $W^{1,2}(\Omega, \Lambda)$.
- **Note**: Both the global strong convergence conclusion of Proposition 0.1 and the inference from locally uniform $C^\infty$ convergence on $\Omega$ to strong $W^{1,2}(\Omega, \Lambda)$ convergence are false. On the unit disk $\Omega = B(0,1) \subset \mathbb{R}^2$ with $\mathcal{M} = 0$, the solutions
  $$F_j(z) = (j + 1)^{-1/2}\bigl(\operatorname{Re}(z^{j+1}) e_\emptyset - \operatorname{Im}(z^{j+1}) e_{\{0,1\}}\bigr)$$
  solve $\mathcal{D}^- F_j = 0$, satisfy $\sup_j \Vert F_j \Vert_{H^1(\Omega)} < +\infty$, and converge strongly to $0$ in $L^2(\Omega, \Lambda)$ and in $H^1(U, \Lambda)$ on every $U \Subset \Omega$, yet satisfy $\Vert F_j \Vert_{H^1(\Omega)} \ge \sqrt{2\pi}$ for all $j$ and therefore possess no subsequence converging strongly in $H^1(\Omega, \Lambda)$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2011_12185.counterexample_prop1_no_global_h1_convergence` in [`DiracBeltramiCounterexamples.lean`](Papers/arxiv_2011_12185/DiracBeltramiCounterexamples.lean).
  - Amended theorems: `Papers.arxiv_2011_12185.prop1_diracBeltrami_montel` and `prop1_diracBeltrami_montel_c2Domain` in [`DiracBeltramiMontel.lean`](Papers/arxiv_2011_12185/DiracBeltramiMontel.lean) establish weak convergence in $H^1(\Omega; \Lambda)$ to a global Dirac--Beltrami solution $F_{\lim} \in H^1(\Omega; \Lambda)$ and strong convergence in $H^1(U; \Lambda)$ on every relatively compact open subset $U \Subset \Omega$, via reflexivity and interior Caccioppoli bounds, without requiring $C^2$ regularity of $\Omega$. This local strong convergence still suffices for Theorem 0.3 (`thm:main`).

### 4. Topological gap in the Hodge converse step of the proof of Proposition 0.2 (`main.tex:382-386`)

- **Source proof step**: In proving Proposition 0.2 (`thm:main2`), `main.tex:382-386` claims that on every smooth simply connected open set $U \Subset \Omega$, the divergence equation $\operatorname{div}(A(x) \nabla u_j) = 0$ is equivalent to $\mathcal{D}^- F_j = \mathcal{M} \mathcal{D}^+ F_j$ for some $F_j = u_j + v_j$ with $v_j \in W^{1,2}(U, \Lambda^2 \mathbb{R}^n)$ (written with $\Omega$ at `main.tex:386`).
- **Note**: While a Dirac--Beltrami solution $u_0 + v$ with $v$ a closed $2$-form always yields a weak divergence solution (`weakDivElliptic_of_diracBeltrami_zeroTwoForm`), the converse fails in dimension $n \ge 3$ on smooth, bounded, connected, simply connected subdomains $U \Subset \Omega$ whenever $H^{n-1}(U) \neq 0$ (or equivalently $H^2(U) \neq 0$). In $\mathbb{R}^3$, let $\Omega = B(0,3)$, $U = B(0,2) \setminus \overline{B(0,1)} \Subset \Omega$ (which deformation retracts onto $S^2$ and hence is simply connected), and $A = I$ (so $\mathcal{M} = 0$). Then $u_0(x) = \Vert x \Vert^{-1} \in W^{1,2}(U)$ solves $-\operatorname{div}(A \nabla u_0) = 0$ weakly on $U$, yet there exists no $2$-form $v \in H^1(U; \Lambda^2 \mathbb{R}^3)$ solving $\mathcal{D}^-(u_0 + v) = 0$, because testing against a smooth compactly supported radial gradient $1$-form $\eta = \nabla(\chi(\Vert x \Vert))$ gives $\int_U \langle \delta v, \eta \rangle = 0$ while $\int_U \langle \nabla u_0, \eta \rangle > 0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2011_12185.counterexample_hodge_converse_simplyConnected_dim3` in [`DivergenceElliptic.lean`](Papers/arxiv_2011_12185/DivergenceElliptic.lean).
  - Repaired proof of Proposition 0.2: `Papers.arxiv_2011_12185.prop2_div_elliptic_montel` and `prop2_div_elliptic_montel_domain` in [`DivergenceElliptic.lean`](Papers/arxiv_2011_12185/DivergenceElliptic.lean) prove Proposition 0.2 unconditionally via direct divergence-form Caccioppoli estimates (`PaperLib.Analysis.EllipticPDE.DivergenceCaccioppoli`), dropping the unnecessary hypotheses of normality of $A$, connectedness of $\Omega$, boundary smoothness of $U$, and simple connectedness of $U$.

### Notational and Presentation Notes

- `main.tex:267-268`: Reuses `\label{eq:Holo}` (previously defined at `main.tex:263`) and writes $f \in \mathscr{D}'(\Omega,\Lambda)$ before $F, dF, \delta F \in L^2(\Omega,\Lambda)$.
- `main.tex:274`: The Neumann series $(I - \mathcal{B}_T \mathcal{M})^{-1} G = \sum_{j=0}^\infty \mathcal{B}_T \mathcal{M} G$ omits the exponent $j$ on $\mathcal{B}_T \mathcal{M}$.
- `main.tex:304, 335`: Writes $\mathcal{M} \in L^\infty(\Omega, \mathcal{L}(\mathbb{R}^n))$ instead of $\mathcal{L}(\Lambda \mathbb{R}^n)$ (as at `main.tex:250`).
- `main.tex:318`: Writes $W^{1/2,2}(\Omega, \Lambda)$ for the boundary trace space $W^{1/2,2}(\partial\Omega, \Lambda)$ (as at `main.tex:320`).
- `main.tex:335`: Theorem 0.3 writes $F = F_U \in W^{1,2}(\Omega)$ instead of $F_U \in W^{1,2}(U, \Lambda)$ (compare `main.tex:348`).
- `main.tex:346`: Writes $\sup_n \Vert F_n \Vert_{W^{1,2}(U)} \leq +\infty$ instead of $< +\infty$.
- `main.tex:361, 363`: Uses `{u_n}_n` in line 361 and `u_j` inside `eq:Div`.
- `main.tex:386`: Writes $v_j \in W^{1,2}(\Omega, \Lambda^2 \mathbb{R}^n)$ instead of $W^{1,2}(U, \Lambda^2 \mathbb{R}^n)$.

## Source & Attribution

- **Title**: *A generalized Montel theorem for a class of first order elliptic equations with measurable coefficients*
- **Author(s)**: Erik Duse
- **Copyright**: Copyright © 2020 Erik Duse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.12185v1 (`arXiv:2011.12185v1`); arXiv math.AP (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axiom footprint**: Every declaration in `Papers/arxiv_2011_12185/` and its supporting `PaperLib/` modules depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- **Introduction (Montel, Weak Hypoellipticity, and Bär's Theorem)**:
  - Classical Montel selection theorem is formalized with the missing uniform local boundedness (`TauCeti.IsLocallyBoundedOn`) and sequential closedness hypotheses restored (`montel_repaired_of_isOpen`, `montel_repaired`, `montel_family_repaired`, `montel_family_closed_repaired`), paired with counterexamples (`counterexample_thm1_unbounded_family`, `counterexample_thm1_limit_not_in_family`) and non-vacuity witness (`witness_thm1_montel`).
  - Weak hypoellipticity (`MeasureTheory.SmoothLinearDiffOp`, `MeasureTheory.hypoellipticKernel`, `MeasureTheory.IsWeaklyHypoelliptic`), Bär's interior $C^k$-by-$L^1$ bounds (`bar_interior_ck_estimate`, `bar_interior_ck_estimate_exists_open`, `bar_interior_ck_estimate_of_relCompact`), sequential $C^\infty$-compactness (`thm2_bar_weak_hypoellipticity`, `thm2_bar_weak_hypoellipticity_of_relCompact`), and non-vacuity witness (`witness_thm2_bar`) are proved directly under standard Lean axioms.
- **Section 2 (Dirac--Beltrami Equations)**:
  - Hodge--Dirac operators $\mathcal{D}^\pm = d \pm \delta$ on exterior forms over Euclidean domains, anticommutation and Laplacian identities (`hodgeDirac_identities`), and formal adjointness (`hodgeDirac_formal_adjoints`) are proved.
  - Interior Caccioppoli cutoff and $H^1(U)$-by-$L^2$ bounds (`diracBeltrami_caccioppoli_cutoff`, `diracBeltrami_caccioppoli_cutoff_loc`, `diracBeltrami_interior_h1_bound`, `diracBeltrami_interior_h1_bound_loc`) are proved with explicit dependence on the ellipticity bound $M_0 < 1$, paired with counterexamples showing blow-up as $M_0 \to 1^-$ (`counterexample_eq_Cap_constant_depends_on_n`, `counterexample_eq_Cap2_constant_depends_on_nUV`).
  - Proposition 0.1 (`prop1_diracBeltrami_montel`, `prop1_diracBeltrami_montel_c2Domain`) is amended to establish weak convergence in $H^1(\Omega; \Lambda)$ to a global Dirac--Beltrami solution and strong convergence in $H^1(U; \Lambda)$ on every relatively compact open subset $U \Subset \Omega$ (without requiring $C^2$ boundary regularity), paired with a counterexample refuting global strong $H^1(\Omega; \Lambda)$ convergence (`counterexample_prop1_no_global_h1_convergence`). Theorem 0.3 (`thm3_diracBeltrami_montel_loc`, `thm3_diracBeltrami_montel_loc_smooth`) follows for $L^2_{\mathrm{loc}}$-bounded $W^{1,2}_{\mathrm{loc}}$ families, accompanied by a non-vacuity witness (`witness_diracBeltrami_montel`).
  - The paper's motivating discussion of the boundary Cauchy/Beurling singular-integral representation (`eq:StowG`) from the preprint `[D]` (`arXiv:2010.15699`) is bypassed: the Hilbert-space reflexivity, weak closedness, and interior Caccioppoli proof works directly on arbitrary open sets without boundary regularity or singular integral operators.
- **Section 3 (Applications to Divergence-Form Elliptic Equations)**:
  - Cayley transform contraction (`cayley_contraction_lemma_a3`, `cayleyBeltramiField_isUniformlyElliptic`) and the algebraic Hodge equivalence (`hodge_equivalence_zeroTwoForm`, `weakDivElliptic_of_diracBeltrami_zeroTwoForm`) are proved.
  - Proposition 0.2 (`prop2_div_elliptic_montel`, `prop2_div_elliptic_montel_domain`) is proved unconditionally—without assuming normality of $A$, connectedness of $\Omega$, boundary smoothness of $U$, or simple connectedness of $U$—using direct divergence-form Caccioppoli estimates, together with a non-vacuity witness (`witness_prop2_div_elliptic`) and a $3$-dimensional counterexample on $B(0,2) \setminus \overline{B(0,1)}$ (`counterexample_hodge_converse_simplyConnected_dim3`) showing why the converse step in the source proof via `2`-forms fails when $H^2(U) \neq 0$.
- **Informal Background Remarks**:
  - Motivating background exposition not stated as numbered claims—specifically planar Stoilow factorization (`[AIM, Thm. 5.5.1]`), the unproved boundary representation operators $\mathcal{C}_T^+, \mathcal{B}_T$ of `[D]`, and the open Remark on Hölder continuity (`main.tex:352-354`)—is not asserted as formal theorems.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2011_12185`)

- `Papers/arxiv_2011_12185.lean` — root umbrella re-exporting all four paper modules
- `Papers/arxiv_2011_12185/WeakHypoellipticity.lean` — Classical Montel repairs/counterexamples, weak hypoellipticity, Bär's interior estimates and sequential compactness, and witnesses
- `Papers/arxiv_2011_12185/DiracBeltramiMontel.lean` — Hodge--Dirac identities, repaired Caccioppoli inequalities, Proposition 0.1, Theorem 0.3, and non-vacuity witness
- `Papers/arxiv_2011_12185/DiracBeltramiCounterexamples.lean` — Counterexamples to $M_0$-independent Caccioppoli constants and global strong $H^1(\Omega)$ convergence in Proposition 0.1
- `Papers/arxiv_2011_12185/DivergenceElliptic.lean` — Cayley transform contraction, Hodge equivalence, dimension-3 simply connected Hodge counterexample, generalized Proposition 0.2, and non-vacuity witness
- `## Formalization Notes` — Statement and proof discrepancies documented against `main.tex`

### Reusable `PaperLib` Modules

- `PaperLib/Analysis/LocallyConvex/SmoothDiffOp.lean` — Smooth-coefficient linear differential operators, formal adjoints, weak solutions, `hypoellipticKernel`, and `IsWeaklyHypoelliptic`
- `PaperLib/Analysis/LocallyConvex/WeakHypoelliptic.lean` — Bär's interior $C^k$-by-$L^1$ estimates and sequential $C^\infty$ compactness for weakly hypoelliptic operators
- `PaperLib/Analysis/EllipticPDE/DiracBeltrami.lean` — Exterior-form Hilbert spaces $L^2(\Omega;\Lambda)$, $H^1(\Omega;\Lambda)$, Hodge--Dirac operators $\mathcal{D}^\pm$, Dirac--Beltrami solutions, Cayley transform contraction, and degree-$0+2$ Hodge equivalence
- `PaperLib/Analysis/EllipticPDE/HodgeDiracEnergy.lean` — Hodge--Dirac principal symbols, $(\mathcal{D}^+)^2 = -(\mathcal{D}^-)^2 = \Delta$, and global $L^2$ energy identity $\Vert \mathcal{D}^\pm G \Vert_{L^2}^2 = \Vert \nabla G \Vert_{L^2}^2$
- `PaperLib/Analysis/EllipticPDE/DiracBeltramiCaccioppoli.lean` — Cutoff Caccioppoli inequalities and interior $H^1$-by-$L^2$ bounds for global and local Dirac--Beltrami solutions
- `PaperLib/Analysis/EllipticPDE/DivergenceCaccioppoli.lean` — Uniformly elliptic divergence-form PDEs, Caccioppoli estimates, and Montel/Rellich sequential $W^{1,2}_{\mathrm{loc}}$ precompactness

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declarations (`Papers.arxiv_2011_12185`) |
|:--- |:--- |
| Theorem 0.1 (`main.tex:196-198`) | `montel_repaired_of_isOpen`, `montel_repaired`, `montel_family_repaired`, `montel_family_closed_repaired`, `counterexample_thm1_unbounded_family`, `counterexample_thm1_limit_not_in_family`, `witness_thm1_montel` |
| Definition 0.1 (`main.tex:204-210`) | `smoothKernel_eq_hypoellipticKernel`, `mem_hypoellipticKernel_isWeakSolution`, `isWeaklyHypoelliptic_iff_def`, `SmoothLinearDiffOp.restrict`, `hypoellipticKernelRestrict` |
| Theorem 0.2 (`thm:WHypo`, `main.tex:214-222`) | `bar_interior_ck_estimate`, `bar_interior_ck_estimate_exists_open`, `bar_interior_ck_estimate_of_relCompact`, `thm2_bar_weak_hypoellipticity`, `thm2_bar_weak_hypoellipticity_of_relCompact`, `witness_thm2_bar` |
| Sec. 2 Hodge--Dirac identities (`main.tex:242-250`) | `hodgeDirac_identities`, `hodgeDirac_formal_adjoints` |
| Sec. 2 Caccioppoli (`eq:Cap`, `eq:Cap2`, `main.tex:288-296, 342`) | `diracBeltrami_caccioppoli_cutoff`, `diracBeltrami_caccioppoli_cutoff_loc`, `diracBeltrami_interior_h1_bound`, `diracBeltrami_interior_h1_bound_loc`, `counterexample_eq_Cap_constant_depends_on_n`, `counterexample_eq_Cap2_constant_depends_on_nUV` |
| Proposition 0.1 (`prop:Mont`, `main.tex:299-331`) | `prop1_diracBeltrami_montel`, `prop1_diracBeltrami_montel_c2Domain`, `counterexample_prop1_no_global_h1_convergence` |
| Theorem 0.3 (`thm:main`, `main.tex:334-349`) | `thm3_diracBeltrami_montel_loc`, `thm3_diracBeltrami_montel_loc_smooth`, `witness_diracBeltrami_montel` |
| Sec. 3 Lemma A.3 (`main.tex:374-381`) | `cayley_contraction_lemma_a3`, `cayleyInverseField`, `cayleyBeltramiField`, `cayleyBeltramiField_isUniformlyElliptic` |
| Sec. 3 Theorem 6.2 Hodge equivalence (`main.tex:382-386`) | `hodge_equivalence_zeroTwoForm`, `weakDivElliptic_of_diracBeltrami_zeroTwoForm`, `counterexample_hodge_converse_simplyConnected_dim3` |
| Proposition 0.2 (`thm:main2`, `main.tex:360-387`) | `prop2_div_elliptic_montel`, `prop2_div_elliptic_montel_domain`, `witness_prop2_div_elliptic` |

## Verification

Verified on frozen `HEAD` with zero warnings, errors, `sorry`s, or extra axioms:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2011_12185
lake exe axioms --module Papers.arxiv_2011_12185
```
