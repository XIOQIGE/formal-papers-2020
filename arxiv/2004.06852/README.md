# On a Generalization of Strongly $\eta$-Convex Functions via Fractal Sets (`arXiv:2004.06852v1`)

## Formalization Notes

The notes below record mathematical discrepancies between the compiled LaTeX source `main.tex` (`arXiv:2004.06852v1`) and the verified statements formalized in Lean 4.

### 1. Theorem 2.5 (`main.tex` lines 279–289): Gamma constants in the lower bound

- **Printed statement**: Theorem 2.5 asserts for $f \in \eta\text{-}GSC_\alpha^c([a, b])$ with $\eta$ bounded above by $M_\eta^\alpha$ on $f([a, b]) \times f([a, b])$ that
  $$f\left(\frac{a+b}{2}\right) - \left(\frac{M_\eta}{2}\right)^\alpha \le \frac{\Gamma(1+\alpha)}{(b-a)^\alpha}\left[{}_a I_b^{(\alpha)} f(x) - \frac{c^\alpha}{4^\alpha}(b-a)^{3\alpha} A\right],$$
  where $A := \frac{\Gamma(1+2\alpha)}{\Gamma(1+3\alpha)}$ and $B := \frac{\Gamma(1+\alpha)}{\Gamma(1+2\alpha)}$.
- **Note**: In local fractional calculus as defined in `main.tex` lines 154–158, the integral ${}_a I_b^{(\alpha)} f$ is the mesh limit of Riemann sums $\frac{1}{\Gamma(1+\alpha)} \sum_{j=0}^{N-1} f(t_j) (\Delta t_j)^\alpha$. For bounded functions continuous on $(a, b)$, this limit agrees with $\frac{1}{\Gamma(1+\alpha)} \int_a^b f(t)\,dt$ (`localFracIntegral_eq_intervalIntegral`). Consequently, on $[0, 1]$,
  $${}_0 I_1^{(\alpha)} t^{2\alpha} = \frac{1}{3\Gamma(1+\alpha)}, \qquad {}_0 I_1^{(\alpha)} t^\alpha = \frac{1}{2\Gamma(1+\alpha)}, \qquad {}_0 I_1^{(\alpha)} (t(1-t))^\alpha = \frac{1}{6\Gamma(1+\alpha)},$$
  whereas Yang's formula $\frac{\Gamma(1+k\alpha)}{\Gamma(1+(k+1)\alpha)}$ satisfies $\Gamma(1+\alpha) \frac{\Gamma(1+2\alpha)}{\Gamma(1+3\alpha)} > \frac{1}{3}$ for $0 < \alpha < 1$, and even exceeds $\frac{5}{6}$ at $\alpha = 1/20$. Consequently, the printed leftmost lower bound of Theorem 2.5 fails for small $\alpha$, and Remark 2.9's reduction of Theorem 2.8 at $w = 1$ to Theorem 2.5 only aligns when Theorem 2.5 uses the Riemann-sum values.
- **Counterexample (`counterexample_teoHH_left_bound`)**: In [`Counterexamples.lean`](Papers/arxiv_2004_06852/Counterexamples.lean), taking $\alpha = 1/20$, $[a, b] = [0, 1]$, $c = 1$, $f(x) = (x - 1/2)^{2\alpha}$, $\eta(u, v) = u - v$, and $M_\eta = (1/4)^\alpha$ satisfies every standing and local assumption of Theorem 2.5, yet
  $$\frac{\Gamma(1+\alpha)}{(b-a)^\alpha}\left[{}_a I_b^{(\alpha)} f - \frac{c^\alpha}{4^\alpha}(b-a)^{3\alpha} \frac{\Gamma(1+2\alpha)}{\Gamma(1+3\alpha)}\right] < -\left(\frac{1}{8}\right)^\alpha = f\left(\frac{a+b}{2}\right) - \left(\frac{M_\eta}{2}\right)^\alpha.$$
- **Amended and partial printed results**:
  - `hermiteHadamard_genStronglyEtaConvex` in [`HermiteHadamard.lean`](Papers/arxiv_2004_06852/HermiteHadamard.lean) proves the complete four-term chain for all $\alpha > -1$ using the exact Riemann-sum constants $A = \frac{1}{3\Gamma(1+\alpha)}$ and $B = \frac{1}{2\Gamma(1+\alpha)}$.
  - `hermiteHadamard_genStronglyEtaConvex_gamma_upper` in [`HermiteHadamard.lean`](Papers/arxiv_2004_06852/HermiteHadamard.lean) proves that the upper three-term chain (second term $\le$ third term $\le$ fourth term) of the printed statement with Yang's Gamma ratios $A = \frac{\Gamma(1+2\alpha)}{\Gamma(1+3\alpha)}$ and $B = \frac{\Gamma(1+\alpha)}{\Gamma(1+2\alpha)}$ holds unconditionally for all $\alpha \in (0, 1]$.

### 2. Theorem 2.8 (`main.tex` lines 375–389): Missing integrability hypothesis for $L_\eta(a, b)$

- **Printed statement**: Theorem 2.8 assumes $f \in \eta\text{-}GSC_\alpha^c([a, b])$, $\eta$ bounded above on $f([a, b]) \times f([a, b])$, and $w : [a, b] \to \mathbb{R}_+^\alpha$ symmetric about $(a+b)/2$ with $w \in I_x^{(\alpha)}[a, b]$, and defines
  $$L_\eta(a, b) := \frac{1}{2^\alpha} {}_a I_b^{(\alpha)} \eta(f(a + b - x), f(x)) w(x)$$
  in the left-hand inequality.
- **Note**: While the stated assumptions imply that $f$ is bounded on $[a, b]$ and continuous on $(a, b)$ (`IsGenStronglyEtaConvex.bddOn_Icc`, `IsGenStronglyEtaConvex.continuousOn_Ioo`), and that $w$ is bounded on $[a, b]$ (`bdd_of_hasLocalFracIntegral_symm`), ensuring that ${}_a I_b^{(\alpha)} (f w)$ and $R_\eta(a, b)$ exist unconditionally (`fejer_genStronglyEtaConvex_right`), they impose no continuity or local fractional integrability on $\eta$ itself. Consequently, $x \mapsto \eta(f(a+b-x), f(x)) w(x)$ need not belong to $I_x^{(\alpha)}[a, b]$ and $L_\eta(a, b)$ need not exist.
- **Counterexample (`counterexample_teoF_nonintegrable_eta`)**: In [`Counterexamples.lean`](Papers/arxiv_2004_06852/Counterexamples.lean), taking $\alpha = 1/2$, $[a, b] = [0, 1]$, $c = 1$, $f(x) = -(x - 1/2)^{2\alpha}$, $w(x) = 1^\alpha$, and $\eta(u, v) = 3^\alpha$ if $u \in \mathbb{Q}^\alpha$ else $4^\alpha$ satisfies every printed hypothesis of Theorem 2.8 (with $f$ smooth, $c > 0$, $\eta$ bounded above and below, and $w \in I_x^{(\alpha)}[0, 1]$ symmetric), yet $x \mapsto \eta(f(1 - x), f(x)) w(x)$ is not locally fractionally integrable on $[0, 1]$ (its Riemann sums on rational versus shifted irrational-node partitions differ by at least $(2\Gamma(3/2))^{-1}$), so $L_\eta(0, 1)$ does not exist (and under totalization `localFracIntegral_of_not_integrable` the unguarded lower bound also fails strictly).
- **Amended and unconditional results**:
  - `fejer_genStronglyEtaConvex_right` in [`Fejer.lean`](Papers/arxiv_2004_06852/Fejer.lean) proves the upper bound of Theorem 2.8 without any extra hypotheses.
  - `fejer_genStronglyEtaConvex` in [`Fejer.lean`](Papers/arxiv_2004_06852/Fejer.lean) proves the full two-sided inequality under the added hypothesis `IsLocalFracIntegrable α (fun x ↦ η (f (a + b - x)) (f x) * w x) a b`.
  - `fejer_genStronglyConvex_remark` and `fejer_unit_weight_remark` in [`Fejer.lean`](Papers/arxiv_2004_06852/Fejer.lean) verify Remark 2.9 in full (with automatic integrability of $(f(a+b-x) - f(x))w(x)$ when $\eta(u, v) = u - v$, and direct derivation of the repaired Hermite–Hadamard chain when $w = 1$ and $\eta(f(a+b-x), f(x))$ is integrable).

## Source & Attribution

- **Title**: *On a Generalization of Strongly $\eta$-Convex Functions via Fractal Sets*
- **Author(s)**: Zaroni Robles, José Sanabria, Rainier Sánchez (listed in the preprint as Zaroni Robles, José E. Sanabria, and Rainier V. Sánchez C.)
- **Copyright**: Copyright © 2020 Zaroni Robles, José Sanabria, Rainier Sánchez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.06852 (`arXiv:2004.06852v1`); DOI: https://doi.org/10.1142/S0218348X21502030; Published (`math.FA`, DOI `10.1142/S0218348X21502030`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, examples, and theorems in `main.tex` (`arXiv:2004.06852v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s, organized under the Lean module root `Papers.arxiv_2004_06852`.

Two printed theorems in Section 2 require statement repairs documented with compiling counterexamples in `## Formalization Notes`:

1. **Theorem 2.5**: Yang's Beta-integral constants $A = \frac{\Gamma(1+2\alpha)}{\Gamma(1+3\alpha)}$ and $B = \frac{\Gamma(1+\alpha)}{\Gamma(1+2\alpha)}$ disagree with the actual Riemann-sum local fractional integrals of $t^{2\alpha}$, $t^\alpha$, and $(t(1-t))^\alpha$. The leftmost lower bound of printed Theorem 2.5 fails at $\alpha = 1/20$ (`counterexample_teoHH_left_bound`). We prove the full repaired Hermite–Hadamard chain with exact constants $A = (3\Gamma(1+\alpha))^{-1}$ and $B = (2\Gamma(1+\alpha))^{-1}$ (`hermiteHadamard_genStronglyEtaConvex`), as well as the unconditional upper chain of the printed Gamma-ratio statement for $\alpha \in (0, 1]$ (`hermiteHadamard_genStronglyEtaConvex_gamma_upper`).
2. **Theorem 2.8**: The printed statement omits the local fractional integrability hypothesis on $x \mapsto \eta(f(a+b-x), f(x)) w(x)$ needed for $L_\eta(a, b)$ to exist (`counterexample_teoF_nonintegrable_eta`). We prove the unconditional right-hand inequality (`fejer_genStronglyEtaConvex_right`) under the printed assumptions alone, and the full two-sided inequality (`fejer_genStronglyEtaConvex`) with the explicit integrability hypothesis on $x \mapsto \eta(f(a+b-x), f(x)) w(x)$.

## Section-to-Module Map

| Source section (`main.tex`) | Lean module | Main formal content |
|:--- |:--- |:--- |
| Supporting infrastructure | [`IntervalSubdivision.lean`](Papers/arxiv_2004_06852/IntervalSubdivision.lean) | Finite monotone interval subdivisions `IntervalSubdivision`, `uniform`, `mesh`, `cellIdx` |
| Section 1, Definitions 1.2–1.4 (lines 111–160) | [`FractalCalculus.lean`](Papers/arxiv_2004_06852/FractalCalculus.lean) | `FractalReal α` ($\mathbb{R}^\alpha$), $\mathbb{Z}^\alpha, \mathbb{Q}^\alpha, \mathbb{J}^\alpha, \mathbb{R}_+^\alpha$, axioms (1)–(7), $C_\alpha$, $D_{(k+1)\alpha}$, ${}_a I_b^{(\alpha)} f$, comparison with `intervalIntegral` |
| Supporting infrastructure | [`SubdivisionOps.lean`](Papers/arxiv_2004_06852/SubdivisionOps.lean) | Affine pushforward, point insertion, joining, and splitting of `IntervalSubdivision` |
| Supporting infrastructure | [`IntegralProperties.lean`](Papers/arxiv_2004_06852/IntegralProperties.lean) | Affine substitution, boundedness of symmetric integrable weights, reflection invariance, product integrability |
| Sections 1–2, Defs 1.1, 1.5–1.6, Def 2.1–Theorem 2.4 (lines 99–274) | [`GeneralizedConvex.lean`](Papers/arxiv_2004_06852/GeneralizedConvex.lean) | `IsStronglyEtaConvex`, `IsGenEtaConvex`, `IsGenStronglyConvex`, `IsGenStronglyEtaConvex`, Remark 2.2, Example 2.3, automatic $[a,b]$-regularity, optimality at a minimum (Theorem 2.4) |
| Section 2, Theorem 2.5–Remark 2.6 (lines 279–366) | [`HermiteHadamard.lean`](Papers/arxiv_2004_06852/HermiteHadamard.lean) | `hermiteHadamard_genStronglyEtaConvex`, `hermiteHadamard_genStronglyEtaConvex_gamma_upper`, `hermiteHadamard_genStronglyConvex_remark` |
| Section 2, Def 2.7–Remark 2.9 (lines 368–439) | [`Fejer.lean`](Papers/arxiv_2004_06852/Fejer.lean) | `IsSymmetricAboutMid`, `fejer_genStronglyEtaConvex_right`, `fejer_genStronglyEtaConvex`, `fejer_unit_weight_remark`, `fejer_genStronglyConvex_remark` |
| Section 2 witnesses & formalization notes | [`Counterexamples.lean`](Papers/arxiv_2004_06852/Counterexamples.lean) | `intendedDomain_joint_witness`, `counterexample_teoHH_left_bound`, `counterexample_teoF_nonintegrable_eta` |
