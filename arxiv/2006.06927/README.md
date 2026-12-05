# Classical Inequalities for Pseudo-Integral (`arXiv:2006.06927v1`)

A complete Lean 4 formalization of Pankaj Jain's preprint *"Classical inequalities for pseudo-integral"* (`arXiv:2006.06927v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all compiled sections (`main.tex`, lines 1–913).

## Formalization Notes

All references below cite the compiled text of Pankaj Jain, *"Classical inequalities for pseudo-integral"* (`arXiv:2006.06927v1`, `main.tex` lines 1–913). Post-`\end{document}` lines (915–932) are excluded.

### 1. Limit Point and Decreasing-Generator Integral Monotonicity (§2.2, `main.tex` lines 186 and 214)

- **Compiled statements**: Section 2.2 defines the $g$-derivative difference quotient as $\lim_{h \to 0} [f(x \oplus h) \ominus f(x)] \oslash h$ (`main.tex` line 186) and lists property (d) of the $g$-integral as $f \le_g h \Rightarrow \int^g_{[a,b]} f \otimes dt \le_g \int^g_{[a,b]} h \otimes dt$ (`main.tex` line 214) without restricting $g$ to be increasing.
- **Note**: Because $x \oplus h = g^{-1}(g(x) + g(h))$ equals $x$ at $h = 0_g = g^{-1}(0)$ rather than at $h = 0$ whenever $0_g \ne 0$, the difference quotient approaches $D_g f(x)$ as $h \to 0_g$ ($h \ne 0_g$). For property (d), when $g$ is strictly decreasing ($g'(x) \le 0$) and $a \le b$, $f \le_g h$ gives $g(h(x)) \le g(f(x))$, multiplying by $g'(x) \le 0$ reverses the inequality to $g(f(x)) g'(x) \le g(h(x)) g'(x)$, and applying the decreasing inverse $g^{-1}$ reverses it a second time, giving $\int^g_{[a,b]} h \otimes dt \le_g \int^g_{[a,b]} f \otimes dt$.
- **Example**: [`gIntegral_decreasing_reversal_example`](Papers/arxiv_2006_06927/PseudoAlgebra.lean) takes $g(x) = -x$ on $[0, 1]$ with $f(x) = 0 \le 1 = h(x)$: $\int^g_{[0,1]} h \otimes dt = -1 < 0 = \int^g_{[0,1]} f \otimes dt$.
- **Formalized statements**: [`tendsto_gDeriv_quotient`](Papers/arxiv_2006_06927/PseudoAlgebra.lean) takes the punctured limit along `𝓝[≠] (gZero g)`, [`gIntegral_mono_of_strictMono`](Papers/arxiv_2006_06927/PseudoAlgebra.lean) proves property (d) for strictly increasing $g$, and [`gIntegral_anti_of_strictAnti`](Papers/arxiv_2006_06927/PseudoAlgebra.lean) proves the reversed inequality for strictly decreasing $g$.

### 2. Piecewise Formula for Pseudo-Absolute Value (§2.4, `main.tex` lines 247–255)

- **Compiled statement**: Section 2.4 (`main.tex` lines 247–252) writes $|x|_g := x$ if $0_g \le_g x$ and $-x$ if $x <_g 0_g$, and then writes $|x|_g = g^{-1}(|g(x)|)$ (`main.tex` line 255).
- **Note**: When $0_g \ne 0$, classical negation $-x$ differs from pseudo-negation $\ominus x = g^{-1}(-g(x))$, so the piecewise formula matches $g^{-1}(|g(x)|)$ for strictly increasing $g$ only when $-x$ is read as $\ominus x = g^{-1}(-g(x))$ (for strictly decreasing $g$, $0_g \le_g x$ corresponds to $g(x) \le 0$, so the two branches swap).
- **Example**: [`gAbs_shiftedAffine_ne_neg_example`](Papers/arxiv_2006_06927/PseudoAlgebra.lean) takes the shifted affine generator $g(x) = 2x - 1$ ($0_g = 1/2$): $0 <_g 0_g$ and $|0|_g = g^{-1}(|g(0)|) = 1 = \ominus 0 \ne -0$.
- **Formalized statements**: [`gAbs`](Papers/arxiv_2006_06927/PseudoAlgebra.lean) is defined as $g^{-1}(|g(x)|)$ (`main.tex` line 255), and [`gAbs_eq_ite_of_strictMono`](Papers/arxiv_2006_06927/PseudoAlgebra.lean) proves $|x|_g = x$ if $0_g \le x$ and `gNeg g x` otherwise for strictly increasing surjective $g$.

### 3. Decreasing-Generator Sign & Domain in Pseudo-Young's Inequality (§3.1, Theorem 3.1(b), `main.tex` line 320)

- **Compiled statement**: Theorem 3.1(b) states that for $1 < p < \infty$, decreasing generator $g$, and all $a, b \in \mathbb{R}_g^+$ ($0_g \le_g a, b$), the reversed inequality $(a^{(p)} \oslash g^{-1}(p)) \oplus (b^{(p')} \oslash g^{-1}(p')) \le_g a \otimes b$ holds.
- **Note**: For strictly decreasing surjective $g$ with $g(0_g) = 0$, membership $a \in \mathbb{R}_g^+$ means $0_g \le_g a$, equivalently $g(a) \le 0$. On negative inputs $g(a), g(b) < 0$, non-integer powers $g(a)^p$ and $g(b)^{p'}$ are generally non-real, and even at integer exponents $p$ where $g(a)^p$ is real-valued while $b = 0_g$ gives $g(b)^{p'} = 0$, the reversed inequality fails on $\mathbb{R}_g^+$.
- **Counterexample**: [`gYoung_decreasing_gNonneg_counterexample`](Papers/arxiv_2006_06927/Inequalities.lean) takes $g(x) = -x$, $a = 1 \in \mathbb{R}_g^+$ ($g(a) = -1$), $b = 0 = 0_g \in \mathbb{R}_g^+$ ($g(b) = 0$), and $p = 3$ ($p' = 3/2$): then $g(a)^3 = (-1)^3 = -1$ and $g(b)^{3/2} = 0$, giving $a \otimes b = 0 < 1/3 = (a^{(3)} \oslash g^{-1}(3)) \oplus (b^{(3/2)} \oslash g^{-1}(3/2))$, giving a counterexample to $\mathrm{RHS} \le_g \mathrm{LHS}$ (`¬ gLe g RHS LHS`) without evaluating any fractional powers of negative numbers.
- **Formalized statement**: [`gYoung_ge_of_strictAnti`](Papers/arxiv_2006_06927/Inequalities.lean) proves the reversed inequality under $0 \le g(a)$ and $0 \le g(b)$ (equivalently $a, b \le_g 0_g$).

### 4. Decreasing-Generator Domain in Reverse Pseudo-Young's Inequality (§3.1, Theorem 3.2(b), `main.tex` line 391)

- **Compiled statement**: Theorem 3.2(b) states that for $p < 1, p \ne 0$, decreasing generator $g$, and all $a, b \in \mathbb{R}_g^+$ ($0_g \le_g a, b$), the inequality $a \otimes b \le_g (a^{(p)} \oslash g^{-1}(p)) \oplus (b^{(p')} \oslash g^{-1}(p'))$ holds.
- **Note**: As in Theorem 3.1(b), $a, b \in \mathbb{R}_g^+$ corresponds to $g(a), g(b) \le 0$ rather than $0 < g(a), 0 < g(b)$. When $g(a) < 0$ and $b = 0_g$, the reversed inequality fails even at integer exponents $p < 0$ ($(-1)^{-1} = -1$) with zero non-real fractional powers. (For both Theorems 3.2(a) and 3.2(b), strict positivity $0 < g(a), 0 < g(b)$ avoids zero in negative powers.)
- **Counterexample**: [`gYoung_reverse_decreasing_gNonneg_counterexample`](Papers/arxiv_2006_06927/Inequalities.lean) takes $g(x) = -x$, $p = -1$ ($p' = 1/2$), $a = 1 \in \mathbb{R}_g^+$ ($g(a) = -1$), and $b = 0 = 0_g \in \mathbb{R}_g^+$ ($g(b) = 0$), giving $g(a)^{-1} = (-1)^{-1} = -1$ and $g(b)^{1/2} = 0$, hence $(a^{(-1)} \oslash g^{-1}(-1)) \oplus (b^{(1/2)} \oslash g^{-1}(1/2)) = -1 < 0 = a \otimes b$, giving a counterexample to $a \otimes b \le_g \mathrm{RHS}$.
- **Amended statements**: [`gYoung_reverse_ge_of_strictMono`](Papers/arxiv_2006_06927/Inequalities.lean) and [`gYoung_reverse_le_of_strictAnti`](Papers/arxiv_2006_06927/Inequalities.lean) state the strict positivity condition $0 < g(a)$ and $0 < g(b)$.

### 5. Weight Sign in Decreasing-Generator Pseudo-$L^p$ Functionals (§3.2–3.3, Equation (3.10) & Theorems 3.5(b), 3.6(b), 3.7(b), 3.8(b), 3.10(b), 3.11(b), `main.tex` lines 431–438, 477, 538, 576, 609, 629, 674)

- **Compiled statement**: Equation (3.10) (`main.tex` line 432) defines $[f]_{p, \mathbb{R}_g}^g := (\int_{\mathbb{R}_g}^g |f(x)|_g^{(p)} \otimes dx)^{(1/p)}$ with $\int_{\mathbb{R}_g}^g \cdot \otimes dx = g^{-1}(\int_{\mathbb{R}} g(\cdot) g'(x)\,dx)$, and Theorems 3.5(b), 3.6(b), 3.7(b), 3.8(b), 3.10(b), and 3.11(b) claim reversed inequalities in terms of $[\cdot]_{p, \mathbb{R}_g}^g$ when $g$ is decreasing.
- **Note**: As noted in Remark 3.3 (`main.tex` lines 435–438), when $g$ is strictly decreasing, $g'(x) \le 0$ everywhere, so $\int_{\mathbb{R}} |g(f(x))|^p g'(x)\,dx \le 0$. Consequently, $[f]_{p, g, \mathbb{R}} = (\int_{\mathbb{R}} |g(f(x))|^p g'(x)\,dx)^{1/p}$ has a negative radicand whenever $p > 1$ (e.g. $p = 2$), and even for rational $p < 1$ with integer $1/p, 1/p'$ (where real powers are well-defined without fractional-power or $0^{-1}$ totalization), using signed $g'(x)$ breaks Theorems 3.8(b) ($p = 1/2, p' = -1$) and 3.11(b) ($p = 1/3$).
- **Counterexample**: [`gLpNorm_decreasing_negative_weight_counterexample`](Papers/arxiv_2006_06927/Minkowski.lean) takes $g(x) = -x$ and establishes all three obstructions without negative-base fractional-power or $0^{-1}$ totalization:
  1. For $f_1 = -\mathbf{1}_{[0, 1]}$ ($0 \le g(f_1(x))$, i.e. $f_1 \le_g 0_g$) and $p = 2$, $\int |g(f_1)|^2 g'(x)\,dx = -1 < 0$ (negative radicand in $(-1)^{1/2}$).
  2. For $p = 1/2$ ($p' = -1$, integer $1/p = 2$, $1/p' = -1$) and strictly-positive-everywhere $f_2(x) = -(\text{if } x \le 0 \text{ then } 4 \text{ else } 1)/(1 + x^2)^2$ and $h_2(x) = -(1 + x^2)$ ($0 < g(f_2(x)), 0 < g(h_2(x))$ for every $x \in \mathbb{R}$, with all three integrals finite), $[f_2]_{1/2}^g = -(-3\pi/2)^2 = -9\pi^2/4$, $[h_2]_{-1}^g = -(-\pi)^{-1} = 1/\pi$, $[f_2]_{1/2}^g \otimes [h_2]_{-1}^g = 9\pi/4$, and $[f_2 \otimes h_2]_1^g = 5\pi/2 > 9\pi/4$, refuting $[f_2 \otimes h_2]_1^g \le_g [f_2]_{1/2}^g \otimes [h_2]_{-1}^g$.
  3. For $p = 1/3$ ($1/p = 3$), disjoint-support $f_3 = -\mathbf{1}_{[0, 1)}$, and $h_3 = -\mathbf{1}_{[1, 2]}$ ($0 \le g(f_3(x)), 0 \le g(h_3(x))$, matching the repaired nonnegativity hypothesis), $[f_3]_{1/3}^g = [h_3]_{1/3}^g = 1$ and $[f_3 \oplus h_3]_{1/3}^g = 8$, refuting $[f_3 \oplus h_3]_{1/3}^g \le_g [f_3]_{1/3}^g \oplus [h_3]_{1/3}^g$.
- **Amended statements**: [`gAbsWeightedLpNorm`](Papers/arxiv_2006_06927/Inequalities.lean) replaces the signed weight $g'(x)$ with the nonnegative weight $|g'(x)| = -g'(x)$ for strictly decreasing $g$; the decreasing-generator Theorems 3.5(b), 3.6(b), 3.7(b), 3.8(b), 3.10(b), and 3.11(b) are proved against `gAbsWeightedLpNorm`.

### 6. Conjugate-Exponent Typo in Generalized Pseudo-Hölder's Inequality (§3.2, Theorem 3.6(a), `main.tex` line 533)

- **Compiled statement**: Theorem 3.6(a) takes $1 < p, q, r < \infty$ with $1/p + 1/q = 1/r$ and assumes $[f]_{p, \mathbb{R}_g}^g <_g \infty$ and $[h]_{p', \mathbb{R}_g}^g <_g \infty$ (with $p'$ instead of $q$), concluding $[f \otimes h]_{r, \mathbb{R}_g}^g <_g \infty$ and $[f \otimes h]_{r, \mathbb{R}_g}^g \le_g [f]_{p, \mathbb{R}_g}^g \otimes [h]_{q, \mathbb{R}_g}^g$.
- **Note**: In the hypothesis of Theorem 3.6(a), $[h]_{p', \mathbb{R}_g}^g <_g \infty$ is a typographic carry-over from Theorem 3.5; the integrability hypothesis needed for $h$ is $[h]_{q, \mathbb{R}_g}^g <_g \infty$. Under $1/p + 1/q = 1/r$ with $r > 1$, we have $p' < q$ (for instance $p = q = 4, r = 2$ gives $p' = 4/3 < 4$), so $h \in L^{p'}$ does not imply $f \otimes h \in L^r$ or $h \in L^q$.
- **Counterexample**: [`gHolder_general_conjExp_typo_counterexample`](Papers/arxiv_2006_06927/Inequalities.lean) takes $g(x) = x$, $p = 4$, $q = 4$, $r = 2$ ($p' = 4/3$), $f = \mathbf{1}_{(0, 1]}$, and $h(x) = x^{-1/2} \mathbf{1}_{(0, 1]}$. Here $f \in L^4$ and $|h|^{4/3} = x^{-2/3} \in L^1((0, 1])$, yet $|f \otimes h|^2 = x^{-1} \notin L^1((0, 1])$.
- **Amended statements**: [`gHolder_general_le_of_strictMono`](Papers/arxiv_2006_06927/Inequalities.lean) and [`gHolder_general_ge_of_strictAnti`](Papers/arxiv_2006_06927/Inequalities.lean) assume finite $L^q$ integrability for $h$.

### 7. Nonnegativity Hypothesis in Reverse Pseudo-Minkowski's Inequality (§3.3, Theorem 3.11, `main.tex` lines 666–676)

- **Compiled statement**: Theorem 3.11 states for $0 < p < 1, p \ne 0$ that for all measurable functions $f$ (and $h$) on $\mathbb{R} \to \mathbb{R}_g$, $[f \oplus h]_{p, \mathbb{R}_g}^g \ge_g [f]_{p, \mathbb{R}_g}^g \oplus [h]_{p, \mathbb{R}_g}^g$ (for increasing $g$, and reversed for decreasing $g$). (Notice also line 669 prints `"for all measurable functions f:\R\to \Rg"` omitting $h$, and Theorem 3.11 limits the header to $0 < p < 1, p \ne 0$ despite the abstract and Section 5 mentioning $p < 1, p \ne 0$.)
- **Note**: Even in classical $L^p$ ($g(x) = x$), the reverse Minkowski inequality requires $f, h \ge 0$ (i.e. $f, h : \mathbb{R} \to \mathbb{R}_g^+$ for increasing $g$, or $0 \le g(f(x)), g(h(x))$ for decreasing $g$); for signed functions, cancellation $f \oplus h = 0_g$ makes $[f \oplus h]_p^g = 0_g <_g [f]_p^g \oplus [h]_p^g$. When $p < 0$, strict positivity $0 < g(f(x)), 0 < g(h(x))$ is additionally required so negative powers remain finite and non-degenerate.
- **Counterexample**: [`gMinkowski_reverse_signed_counterexample`](Papers/arxiv_2006_06927/Minkowski.lean) takes $g(x) = x$, $p = 1/2$, $f = \mathbf{1}_{[0, 1]}$, and $h = -\mathbf{1}_{[0, 1]}$, giving $f \oplus h = 0$ and $[f \oplus h]_{1/2} = 0 < 2 = [f]_{1/2} \oplus [h]_{1/2}$.
- **Amended statements**: [`gMinkowski_reverse_ge_of_strictMono`](Papers/arxiv_2006_06927/Minkowski.lean) assumes $f(x), h(x) \in \mathbb{R}_g^+$, [`gMinkowski_reverse_le_of_strictAnti`](Papers/arxiv_2006_06927/Minkowski.lean) assumes $0 \le g(f(x)), 0 \le g(h(x))$, and [`gMinkowski_reverse_neg_ge_of_strictMono`](Papers/arxiv_2006_06927/Minkowski.lean) / [`gMinkowski_reverse_neg_le_of_strictAnti`](Papers/arxiv_2006_06927/Minkowski.lean) treat the $p < 0$ regime under $0 < g(f(x)), 0 < g(h(x))$.

### 8. Typographic Slips in El Farissi Refinement (§4, Theorem 4.5, `main.tex` lines 771 and 814)

- **Compiled statement**: In Theorem 4.5, `main.tex` line 771 defines
  $$\ell(\lambda) := \lambda \odot f\left(\frac{\lambda b + (2 - \lambda)a}{2}\right) \oplus (1 - \lambda) \odot f\left(\frac{1 + \lambda b + (1 - \lambda)a}{2}\right)$$
  (missing parentheses around $(1 + \lambda)$ in $(1 + \lambda)b$), and `main.tex` line 814 prints `\le_e` in place of `\le_g`.
- **Note**: The literal numerator $(1 + \lambda b + (1 - \lambda) a) / 2$ does not equal $(\sigma + b) / 2 = ((1 + \lambda) b + (1 - \lambda) a) / 2$ used in the proof (`main.tex` lines 785, 790) unless $b = 1$. In general it breaks $f((a + b) / 2) \le_g \ell(\lambda)$.
- **Counterexample**: [`elFarissi_source_typo_counterexample`](Papers/arxiv_2006_06927/HermiteHadamard.lean) takes $g(x) = x$, $[a, b] = [1, 3]$, $f(x) = x^2$, and $\lambda = 1/2$, where $f((a + b) / 2) = 4$ while the literal formula gives $\ell(1/2) = (1/2)(3/2)^2 + (1/2)(3/2)^2 = 9/4 < 4$.
- **Amended statements**: [`gElFarissiLower`](Papers/arxiv_2006_06927/HermiteHadamard.lean), [`gElFarissi_le`](Papers/arxiv_2006_06927/HermiteHadamard.lean), and [`gElFarissi_concave_ge`](Papers/arxiv_2006_06927/HermiteHadamard.lean) use the intended point $((1 + \lambda) b + (1 - \lambda) a) / 2$ and the pseudo-order $\le_g$.

## Source & Attribution

- **Title**: *Classical inequalities for pseudo-integral*
- **Author(s)**: Pankaj Jain
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2006.06927 (`arXiv:2006.06927v1`); arXiv math.FA (2020-06-11)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all formalizable definitions, algebraic and analytic properties, theorems, propositions, corollaries, and remarks in Sections 2, 3.1, 3.2, 3.3, 4, and 5 of `arXiv:2006.06927v1` (`main.tex` lines 1–913, strictly stopping at `\end{document}`).
- **Statement clarifications & formalization notes**: Several statements in `arXiv:2006.06927v1` omit domain/sign conditions (such as $h \to 0_g$ and decreasing-$g$ integral reversal in Section 2.2, $\ominus x$ for $-x$ in Section 2.4, $0 \le g(a), g(b)$ for decreasing generators in Theorem 3.1(b), $0 < g(a), 0 < g(b)$ in Theorem 3.2(b), nonnegativity in reverse Minkowski Theorem 3.11, and replacing $g'(x) \le 0$ by $|g'(x)|$ in decreasing-generator $L^p$ functionals) or contain typographic slips ($p'$ for $q$ in Theorem 3.6(a), and $1 + \lambda b$ for $(1 + \lambda) b$ in Theorem 4.5). Each discrepancy is documented with a compiling Lean example/counterexample and an amended theorem in `## Formalization Notes`. Routine domain side conditions ($0 < g(a), 0 < g(b)$ for increasing reverse Young and $0 < |g(h(x))|$ a.e. in reverse Hölder, where classical negative powers diverge at zero) are recorded directly on the corresponding Lean theorem signatures.
- **Intended-domain witnesses**: Concrete satisfiability witnesses check the main theorems jointly on the shifted affine generator $2x - 1$ ($0_g = 1/2 \ne 0$) and on the nonlinear smooth generators `cubicLinearGen(x) = x^3 + x` (increasing) and `negCubicLinearGen(x) = -(x^3 + x)` (decreasing).

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module | Main formalized declarations |
|:--- |:--- |:--- |
| §2.1–2.5 (`141–298`, Remark 2.3, Proposition 2.4) | `Papers.arxiv_2006_06927.PseudoAlgebra` | `gInv`, `gAdd`, `gSub`, `gMul`, `gDiv`, `gSmul`, `gLe`, `gNonneg`, `gDeriv`, `gIntegral`, `gIntegralOp`, `tendsto_gDeriv_quotient`, `gIntegral_mono_of_strictMono`, `gIntegral_anti_of_strictAnti`, `gPowNat`, `gRpow`, `gAbs`, `gAbs_eq_ite_of_strictMono`, `gExp`, `gLog`, `gExp_lt_gZero_of_strictAnti`, `gExp_gLe_gZero_of_strictAnti`, Proposition 2.4 (`gDeriv_gExp`, `gIntegral_gExp`, `gExp_gAdd`, `gExp_gLog`, `gLog_gExp`, `gLog_gMul`) |
| §3.1 (`304–414`, Theorem 3.1, Theorem 3.2) | `Papers.arxiv_2006_06927.Inequalities` | `conjExp`, `gYoung_le_of_strictMono`, `gYoung_ge_of_strictAnti`, `gYoung_reverse_ge_of_strictMono`, `gYoung_reverse_le_of_strictAnti` |
| §3.2 (`418–617`, Equation (3.10), Proposition 3.4, Theorems 3.5–3.8) | `Papers.arxiv_2006_06927.Inequalities` | `gLpNorm`, `gWeightedLpNorm`, `gAbsWeightedLpNorm`, `gIntegrable`, `gLpNorm_eq_gInv_gWeightedLpNorm`, `gHolder_le_of_strictMono`, `gHolder_ge_of_strictAnti`, `gHolder_general_le_of_strictMono`, `gHolder_general_ge_of_strictAnti`, `gLp_interpolation_le_of_strictMono`, `gLp_interpolation_ge_of_strictAnti`, `gHolder_reverse_ge_of_strictMono`, `gHolder_reverse_le_of_strictAnti`, `gHolder_reverse_neg_ge_of_strictMono`, `gHolder_reverse_neg_le_of_strictAnti` |
| §3.3 (`619–677`, Theorem 3.10, Theorem 3.11) | `Papers.arxiv_2006_06927.Minkowski` | `gMinkowski_le_of_strictMono`, `gMinkowski_ge_of_strictAnti`, `gMinkowski_reverse_ge_of_strictMono`, `gMinkowski_reverse_le_of_strictAnti`, `gMinkowski_reverse_neg_ge_of_strictMono`, `gMinkowski_reverse_neg_le_of_strictAnti` |
| §4 (`678–830`, Definition 4.1, Theorem 4.2, Corollary 4.3, Theorem 4.5, Remark 4.6) | `Papers.arxiv_2006_06927.HermiteHadamard` | `IsPseudoConvexOn`, `IsPseudoConcaveOn`, `gHermiteHadamard_le`, `gHermiteHadamard_concave_ge`, `gGeomLogArithMean_le`, `gElFarissiLower`, `gElFarissiUpper`, `gElFarissi_le`, `gElFarissi_concave_ge` |
| §5 (`831–849`, Remark 5.1) | `Papers.arxiv_2006_06927.PseudoAlgebra` | `gWeightedIntegral` |
