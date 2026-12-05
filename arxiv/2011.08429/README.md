# Functional Equations for Selberg Zeta Functions with Tate Motives (`arXiv:2011.08429v1`)

Lean 4 formalization of Shin-ya Koyama and Nobushige Kurokawa, *Functional equations for Selberg
zeta functions with Tate motives* (`arXiv:2011.08429v1`), in namespace `Papers.arxiv_2011_08429`
(`Papers/arxiv_2011_08429/{AbsoluteAutomorphy,SelbergFunctionalEq,TateMotivesFunctionalEq}.lean`).

## Formalization Notes

**Paper**: Shin-ya Koyama and Nobushige Kurokawa, *Functional equations for Selberg zeta functions
with Tate motives*, `arXiv:2011.08429v1` (<https://arxiv.org/abs/2011.08429>,
`main.tex`; published in *Journal of Number Theory* 231 (2022),
189–196, DOI <https://doi.org/10.1016/j.jnt.2021.05.012>).

All numbered theorems of the paper (Theorem 1 in Section 1 and Theorems 2 and 3 in Section 2,
together with the Introduction Theorem) hold as stated. Below we record three minor typographical
and sign discrepancies in auxiliary displayed remarks at the end of the Introduction in
`arXiv:2011.08429v1`, each verified on the genus-$2$ compact hyperbolic Riemann surface
$\Gamma_2 \backslash \mathbb{H}$ (`TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl`).

---

### 1. Shift Argument `s + D` vs `s + 1` in the Introduction Formula for `S_M(s)`

1. **Compiled source location (`arXiv:2011.08429v1`)**:
   `main.tex`, Introduction, line 205:
   $$S_M(s) = \frac{\Gamma_M(s)}{\Gamma_M(1 - s)} = (S_2(s)\,S_2(s + D))^{2 - 2g}.$$
2. **Mathematical note**:
   Because $\Gamma_M(s) = (\Gamma_2(s)\,\Gamma_2(s + 1))^{2g - 2}$ (`main.tex` line 98) and
   $S_2(s) = \Gamma_2(2 - s)/\Gamma_2(s)$ (`main.tex` line 209), the ratio
   $S_M(s) = \Gamma_M(s)/\Gamma_M(1 - s)$ depends only on $M$ and $s$ (not on the motive reflection
   center $D$), with second factor $S_2(s + 1)$ rather than $S_2(s + D)$ (as written in Section 1,
   equation `(1.1)`, line 287, and lines 312–315). For $D = -1$ (the motive $f(x) = x^{-1} - 1$ on
   line 212), $g = 2$, and $s = 1/2$, we have $S_M(1/2) = 1$, whereas
   $(S_2(1/2)\,S_2(1/2 + (-1)))^{2 - 2g} = (\sqrt{2}\cdot(-2\sqrt{2}))^{-2} = 1/16 \ne 1$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2011_08429.selbergSineFactor_shift_erratum_counterexample`
   (`Papers/arxiv_2011_08429/SelbergFunctionalEq.lean`) evaluates both expressions on the genus-$2$
   surface group `TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl` at $D = -1$ and
   $s = 1/2$, proving $S_M(1/2) = 1$ while $(S_2(1/2)\,S_2(1/2 + D))^{2 - 2g} = 1/16 \ne 1$.
4. **Formalized statement**:
   `Papers.arxiv_2011_08429.selbergSineFactor_eq_normSineTwo_pow`
   (`Papers/arxiv_2011_08429/SelbergFunctionalEq.lean`) proves
   $S_M(s) = (S_2(s)\,S_2(s + 1))^{2 - 2g}$ for every $s \notin \mathbb{Z}$.

---

### 2. Exponent Sign `4 - 4g` vs `4g - 4` in `S_{M(f)}(s)` for `f(x) = x⁻¹ - 1`

1. **Compiled source location (`arXiv:2011.08429v1`)**:
   `main.tex`, Introduction, line 222:
   $$S_{M(f)}(s) = \frac{S_M(s + 1)}{S_M(s)} = \left(\frac{S_2(s + 2)}{S_2(s)}\right)^{2 - 2g} = (2\sin(\pi s))^{4 - 4g}.$$
2. **Mathematical note**:
   Since $S_2(s + 2)/S_2(s) = -(2\sin(\pi s))^{-2}$ (`main.tex` lines 346–355) and $2 - 2g$ is
   even, raising $S_2(s + 2)/S_2(s)$ to the power $2 - 2g$ gives
   $$S_{M(f)}(s) = \left(-(2\sin(\pi s))^{-2}\right)^{2 - 2g} = (2\sin(\pi s))^{4g - 4}$$
   (compare Section 1, line 342, where the reciprocal $(S_2(s + 2)/S_2(s))^{2g - 2}$ equals
   $(2\sin(\pi s))^{4 - 4g}$). Because $f(x) = x^{-1} - 1$ has sign $C = -1$ and $D = -1$ in the
   functional equation $Z_{M(f)}(D + 1 - s) = Z_{M(f)}(s)^C S_{M(f)}(s)^C$ (`main.tex` line 197),
   taking the $C = -1$ power inverts $S_{M(f)}(s) = (2\sin(\pi s))^{4g - 4}$ to
   $S_{M(f)}(s)^{-1} = (2\sin(\pi s))^{4 - 4g}$, recovering the intended functional equation
   $\zeta_M(-s) = \zeta_M(s)^{-1}(2\sin(\pi s))^{4 - 4g}$ on line 218. At $g = 2$ and $s = 1/4$,
   $S_M(5/4)/S_M(1/4) = (\sqrt{2})^4 = 4$, whereas $(2\sin(\pi/4))^{4 - 4g} = (\sqrt{2})^{-4} = 1/4$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2011_08429.selbergSineFactor_erratum_counterexample`
   (`Papers/arxiv_2011_08429/SelbergFunctionalEq.lean`) proves on
   `TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl` at $s = 1/4$ that
   $S_M(s + 1)/S_M(s) = 4 \ne 1/4 = (2\sin(\pi s))^{4 - 4g}$.
4. **Amended statements**:
   `Papers.arxiv_2011_08429.selbergSineFactor_add_one_div` (`SelbergFunctionalEq.lean`) and
   `Papers.arxiv_2011_08429.selbergSineFactorTwist_T_neg_one_sub_one` (`TateMotivesFunctionalEq.lean`)
   prove $S_{M(x^{-1} - 1)}(s) = S_M(s + 1)/S_M(s) = (2\sin(\pi s))^{4g - 4}$, and
   `Papers.arxiv_2011_08429.selbergZetaTwist_T_neg_one_sub_one_functionalEq` derives line 218 from the
   general $Z_{M(f)}$ functional equation `Papers.arxiv_2011_08429.selbergZetaTwist_functionalEq`.

---

### 3. Omitted Square on `Z_M(s + 1)` in the First Fraction for `Z_{M(f²)}(s)`

1. **Compiled source location (`arXiv:2011.08429v1`)**:
   `main.tex`, Introduction, line 226:
   $$Z_{M(f^2)}(s) = \frac{Z_M(s + 2)\,Z_M(s)}{Z_M(s + 1)} = \frac{\zeta_M(s + 1)}{\zeta_M(s)} = \zeta_{M(f)}(s).$$
2. **Mathematical note**:
   For $f(x) = x^{-1} - 1$, $f(x)^2 = x^{-2} - 2 x^{-1} + 1$ has coefficient $a(-1) = -2$, so by
   definition $Z_{M(f^2)}(s) = \prod_k Z_M(s - k)^{a(k)} = \frac{Z_M(s + 2)\,Z_M(s)}{Z_M(s + 1)^2}$,
   which then equals $\frac{Z_M(s + 2)/Z_M(s + 1)}{Z_M(s + 1)/Z_M(s)} = \frac{\zeta_M(s + 1)}{\zeta_M(s)} = \zeta_{M(f)}(s)$.
   The exponent $2$ on $Z_M(s + 1)$ was omitted in the first fraction only. On any compact Riemann
   surface of genus $g \ge 2$ at real $s = 3/2$ (so $s + 1 = 5/2 > 1$), the Euler product gives
   $0 < Z_M(5/2) < 1$ (`Z_M(5/2) \ne 0, 1`) while $Z_M(7/2), Z_M(3/2) \ne 0$, so
   $\frac{Z_M(7/2)\,Z_M(3/2)}{Z_M(5/2)^2} \ne \frac{Z_M(7/2)\,Z_M(3/2)}{Z_M(5/2)}$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2011_08429.selbergZetaTwist_sq_erratum_counterexample`
   (`Papers/arxiv_2011_08429/TateMotivesFunctionalEq.lean`) proves on
   `TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl` at $f = T(-1) - 1$ and $s = 3/2$
   that `selbergZetaTwist Γ (f ^ 2) s ≠ selbergZeta Γ (s + 2) * selbergZeta Γ s / selbergZeta Γ (s + 1)`.
4. **Amended statements**:
   `Papers.arxiv_2011_08429.selbergZetaTwist_T_neg_one_sub_one_sq` and
   `Papers.arxiv_2011_08429.selbergZetaTwist_T_neg_one_sub_one_sq_eq_simple`
   (`Papers/arxiv_2011_08429/TateMotivesFunctionalEq.lean`) prove
   $Z_{M(f^2)}(s) = \frac{Z_M(s + 2)\,Z_M(s)}{Z_M(s + 1)^2} = \frac{\zeta_M(s + 1)}{\zeta_M(s)}$.

## Source & Attribution

- **Title**: *Functional equations for Selberg zeta functions with Tate motives*
- **Authors / Creators**: Shin-ya Koyama and Nobushige Kurokawa
- **Source**: <https://arxiv.org/abs/2011.08429> (`arXiv:2011.08429v1`, `main.tex`); published in *Journal of Number Theory* 231 (2022),
  189–196, DOI <https://doi.org/10.1016/j.jnt.2021.05.012>
- **Copyright**: Copyright © 2020 Shin-ya Koyama and Nobushige Kurokawa (retained under the
  source license)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/>
  (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of warranties**: As set forth in Section 5 of `CC BY 4.0`, the licensed source
  material is provided on an "as-is" and "as-available" basis, without warranties or conditions of
  any kind.
- **Adaptation / Modification notice**: The Lean 4 formalization modules in
  `Papers/arxiv_2011_08429/` (together with `README.md` and
  `## Formalization Notes`) are an AI-generated mathematical formalization adapted from `arXiv:2011.08429v1`.
- **Non-endorsement**: Neither Shin-ya Koyama, Nobushige Kurokawa, nor any affiliated institution
  endorse this adaptation or the formalization choices made herein.

## Mathematical Scope

This formalization covers all definitions, theorems, examples, and mathematical remarks across the
Introduction, Section 1, and Section 2 of `arXiv:2011.08429v1`:

- Compact Riemann surfaces $M = \Gamma \backslash \mathbb{H}$ of genus $g \ge 2$ are modeled by
  cocompact torsion-free Fuchsian subgroups $\Gamma \le \mathrm{PSL}(2, \mathbb{R})$
  (`TauCeti.Fuchsian.IsCocompactTorsionFree`), instantiated for every $g \ge 2$ by the regular
  hyperbolic $4g$-gon surface groups `TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup` (with proved
  Gauss–Bonnet covolume $4\pi(g - 1)$, positive systole, and nonempty primitive closed geodesics
  `TauCeti.Fuchsian.PrimitiveGeodesic`).
- Normalized multiple gamma and multiple sine functions of orders $1$ and $2$ ($\Gamma_1$, $S_1$,
  $\Gamma_2$, $S_2$) and the Selberg phase integral $\int_0^{s - 1/2} \pi t \tan(\pi t)\,dt$ are
  constructed and proved under standard Lean axioms in
  `PaperLib.Analysis.SpecialFunctions.MultipleSine.Basic` on top of the entire complex Barnes $G$
  function `AutomorphicForm.barnesG`.
- Tate motives $f(x) = \sum_{k \in \mathbb{Z}} a(k) x^k \in \mathbb{Z}[x, x^{-1}]$ are modeled
  directly as `LaurentPolynomial ℤ`.
- **Expository remarks**: The Introduction's motivational comparison between the prime number
  theorem and the prime geodesic asymptotic $\pi_M(x) \sim x / \log x$ (`main.tex` ll. 111–122) is
  historical context not invoked in any proof of the paper; Section 2 uses only analyticity and
  nonvanishing of $\zeta_M(s)$ on $\mathrm{Re}(s) > 1$ together with its simple pole at $s = 1$,
  both established in `PaperLib.NumberTheory.SelbergZeta.Defs` and
  `PaperLib.NumberTheory.SelbergZeta.CompactSurfacePillar`.

## Section-to-Module Mapping

| Paper section (`arXiv:2011.08429v1`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Reusable foundations: normalized $\Gamma_1, S_1, \Gamma_2, S_2$, logarithmic derivative ODE $S_2'(s) = \pi(1 - s)\cot(\pi s) S_2(s)$, and Selberg phase integral | `PaperLib/Analysis/SpecialFunctions/MultipleSine/Basic.lean` | `Complex.normGammaOne`, `Complex.normSineOne`, `Complex.normGammaTwo`, `Complex.normSineTwo`, `Complex.hasDerivAt_normSineTwo`, `Complex.selbergPhaseIntegral`, `Complex.exp_mul_selbergPhaseIntegral_eq_normSineTwo` |
| Reusable foundations: cocompact torsion-free Fuchsian groups, primitive closed geodesics, norms, Euler products, and Selberg's analytic continuation pillar | `PaperLib/NumberTheory/SelbergZeta/{Defs,CompactSurfacePillar}.lean` | `TauCeti.Fuchsian.IsCocompactTorsionFree`, `TauCeti.Fuchsian.PrimitiveGeodesic`, `TauCeti.Fuchsian.selbergZeta`, `TauCeti.Fuchsian.simpleSelbergZeta`, `TauCeti.Fuchsian.selberg_compactSurface_analyticContinuation`, `TauCeti.Fuchsian.meromorphicOrderAt_simpleSelbergZeta_one` |
| Introduction & Section 2 algebra: absolute automorphy $f(x^{-1}) = C x^{-D} f(x)$ $\iff$ $a(D - k) = C a(k)$, $f(1) = 0$ for odd $f$, and motives $(x - 1)^r$, $x^{-1} - 1$, $(x^{-1} - 1)^2$ | `Papers/arxiv_2011_08429/AbsoluteAutomorphy.lean` | `Papers.arxiv_2011_08429.invert_eq_C_mul_T_neg_mul_iff_coeff`, `Papers.arxiv_2011_08429.invert_eq_neg_T_neg_mul_iff_coeff`, `Papers.arxiv_2011_08429.invert_eq_T_neg_mul_iff_coeff`, `Papers.arxiv_2011_08429.evalOne_eq_zero_of_invert_eq_neg_T_neg_mul`, `Papers.arxiv_2011_08429.invert_T_sub_one_pow`, `Papers.arxiv_2011_08429.coeff_T_sub_one_pow_nat` |
| Introduction (`\Gamma_M`, `\hat{Z}_M`, `S_M`) and Section 1: equation `(1.1)`, Theorem `1(1)` (`\hat{Z}_M(1 - s) = \hat{Z}_M(s)`), and Theorem `1(2)` (`\zeta_M(-s) = \zeta_M(s)^{-1}(2\sin(\pi s))^{4 - 4g}`) | `Papers/arxiv_2011_08429/SelbergFunctionalEq.lean` | `Papers.arxiv_2011_08429.selbergGammaFactor`, `Papers.arxiv_2011_08429.completedSelbergZeta`, `Papers.arxiv_2011_08429.selbergSineFactor`, `Papers.arxiv_2011_08429.exp_selbergPhaseIntegral_eq_normSineTwo`, `Papers.arxiv_2011_08429.completedSelbergZeta_one_sub`, `Papers.arxiv_2011_08429.completedSelbergZeta_one_sub_codiscrete`, `Papers.arxiv_2011_08429.simpleSelbergZeta_neg`, `Papers.arxiv_2011_08429.simpleSelbergZeta_neg_codiscrete` |
| Introduction (`Z_{M(f)}`, `\zeta_{M(f)}`, examples) and Section 2: equation `(2.1)`, Theorem 2 (odd Tate motives), Theorem 3 (even Tate motives), `(x - 1)^r` example & remark, and genus-$2$ witness | `Papers/arxiv_2011_08429/TateMotivesFunctionalEq.lean` | `Papers.arxiv_2011_08429.simpleSelbergZetaTwist`, `Papers.arxiv_2011_08429.selbergZetaTwist`, `Papers.arxiv_2011_08429.selbergZetaTwist_functionalEq`, `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_div_eq`, `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_self_codiscrete_tfae`, `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_inv_mul_sin_codiscrete_tfae`, `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_T_sub_one_pow`, `Papers.arxiv_2011_08429.genusTwo_tateMotives_witness` |

Notice that Theorems 1, 2, and 3 are provided in **both** global meromorphic form on $\mathbb{C}$
(`=ᶠ[Filter.codiscreteWithin Set.univ]`, matching equality of meromorphic functions with no integer
exclusion hypothesis) and pointwise form for all $s \in \mathbb{C} \setminus \mathbb{Z}$.

## Statement Notes

See `## Formalization Notes` for three minor typographical/sign notes in auxiliary displayed
formulas of the Introduction (`main.tex` lines 205, 222, and 226), accompanied by genus-$2$
counterexamples and exact amended identities. All numbered theorems in Sections 1 and 2 hold as
stated.
