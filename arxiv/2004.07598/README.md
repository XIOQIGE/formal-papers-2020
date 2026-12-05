# A Uniform Set with Fewer Than Expected Arithmetic Progressions of Length 4

Lean 4 formalization of W. T. Gowers, *A uniform set with fewer than expected arithmetic
progressions of length 4* (`arXiv:2004.07598v2`, *Acta Mathematica Hungarica* 161 (2020), 756–765),
verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
additional axioms or megatheorems.

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered when formalizing
W. T. Gowers, *A uniform set with fewer than expected arithmetic progressions of length 4*
(`arXiv:2004.07598v2`, `quadraticexample.tex`), under standard Lean axioms.

### 1. Lemma 3: Modulus Lower Bound $N \ge 3$ and Invertibility of $2a$ in $\mathbb{Z}_N$

- **Source location**: `arXiv:2004.07598v2` (`quadraticexample.tex`, Section 2, Lemma 3, lines
  300–325).
- **Source statement**: For any interval $I \subseteq \mathbb{Z}_N$ of length $t$ and any quadratic
  polynomial $q(x) = a x^2 + b x + c$ (with $a \neq 0$ in line 306), every Fourier coefficient of
  $I(x)\,\omega^{q(x)}$ has modulus at most $2 N^{-1/2} \log N$.
- **Note**: Two tacit hypotheses from the proof are needed for the stated bound
  $2 N^{-1/2} \log N$ to hold literally:
  1. **Modulus bound $N \ge 3$**: Line 324 bounds $1 + \sum_{1 \le r \le N/2} r^{-1}$ by
     $2 \log N$, which uses $1 \le \log N$ (failing at $N = 2$ since $\log 2 \approx 0.693 < 1$),
     and $2 \equiv 0 \pmod 2$ makes $2a = 0$ in $\mathbb{Z}_2$. At the prime modulus $N = 2$ with
     interval $I = \mathbb{Z}_2$, quadratic polynomial $q(x) = x^2$ ($a = 1 \neq 0$), and frequency
     $r = 1$, we have $x^2 - x = 0$ for all $x \in \mathbb{Z}_2$, so the Fourier coefficient at
     $r = 1$ equals $1 > \sqrt{2}\,\log 2 \approx 0.9802$.
  2. **Invertibility of $2a$ in $\mathbb{Z}_N$ (`IsUnit (2 * a)`)**: Line 311 states that for fixed
     $z \in \mathbb{Z}_N$, the character average $\mathbb{E}_x \omega^{-(2ax - az + b + r)z}$
     vanishes except when $z = 0$ (as when $N$ is an odd prime, made explicit on line 447). For
     composite or even $N$, if $\gcd(2a, N) > 1$, non-zero solutions to $2az = 0$ contribute to
     the Weyl-differencing sum. For instance, at $N = 100$ with $I = \mathbb{Z}_{100}$,
     $q(x) = 50 x^2$ ($a = 50 \neq 0$), and $r = 50$, we have $50 x^2 - 50 x \equiv 0 \pmod{100}$
     for every $x \in \mathbb{Z}_{100}$, so the Fourier coefficient at $r = 50$ has modulus
     $1 > 2 \cdot 100^{-1/2} \log 100 \approx 0.9210$.
- **Formalization in `QuadraticPhase.lean`**:
  - Counterexamples: `lemma3_counterexample_prime_two` ($N = 2$, $a = 1$, $r = 1$) and
    `lemma3_counterexample_composite_hundred` ($N = 100$, $a = 50$, $r = 50$).
  - Amended statements: `lemma3_norm_dftCoeff_interval_mul_quadPhase_le` assumes `3 ≤ N` and
    `IsUnit (2 * a)`; `lemma3_odd_prime` specializes this to odd primes $N$ with $a \neq 0$; and
    `norm_dftCoeff_interval_mul_quadPhase_le_int` proves the sharper unconditional bound
    $\sqrt{\gcd(2|a|, N)}\,(|I|/N + \log N)\,N^{-1/2}$ (which is at most
    $2\sqrt{\gcd(2|a|, N)}\,N^{-1/2} \log N$ for $N \ge 3$) for every integer $a$ and every
    modulus $N \ge 3$.

### 2. Formalization Note: Unconditional Validity of Lemma 4, Corollary 5, and Theorem 6 Across Composite Moduli

In the proofs of Lemma 4 (lines 355–384), Corollary 5 (lines 430–460, where line 447 writes
*"Since $N$ is prime"*), and Theorem 6 (lines 491–496), the exposition implicitly treats $N$ as a
prime coprime to $6$ (so that $2$, $3$, and the nonzero leading coefficients in $\{-3, -1, 1, 3\}$
and $u, w$ are invertible modulo $N$, and $x, x+d, x+2d, x+3d$ are distinct for every $d \neq 0$).
Their theorem statements, however, quantify over all sufficiently large $N$ without restricting $N$
to primes.

By combining the $\sqrt{\gcd(2|a|, N)}$ quadratic-phase bound across the specific leading
coefficients in Lemma 4 (`QuadraticModulation.lean`), tracking the exact $\gcd(k, N)$ fiber
multiplicities in the 16-term expansion of Corollary 5 (`UniformFunction.lean`), and bounding the
at most four 2- and 3-torsion steps ($2d = 0$ or $3d = 0$) by $+ 4 / N$ in the Bernoulli sampling
argument (`BernoulliSampling.lean`), **Lemma 4, Corollary 5, and Theorem 6 are proved in full as
stated for all sufficiently large integers $N$ (both prime and composite)** without adding any
primality or coprimality hypothesis.

## Source & Attribution

- **Title**: *A uniform set with fewer than expected arithmetic progressions of length 4*
- **Author(s)**: W. T. Gowers
- **Copyright**: Copyright © 2020 W. T. Gowers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.07598 (`arXiv:2004.07598v2`, submitted 2020-04-16, updated 2020-07-24); DOI: https://doi.org/10.1007/s10474-020-01072-z; *Acta Mathematica Hungarica* 161 (2020), 756–765
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, corollaries, remarks, and main theorems of
`arXiv:2004.07598v2` are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Subset Fourier uniformity (`ZMod.IsCyclicFourierUniform`),
cyclic four-term progression counts (`ZMod.ap4Count`), and Ruzsa's open problem
(`ZMod.RuzsaUniformAP4ProblemAt`, `ZMod.RuzsaUniformAP4Problem`) are stated on the shared carriers
in `PaperLib.Combinatorics.Additive.UniformProgression` (built on `ZMod.stdAddCharEquiv` and
`AddChar.fourierTransform`).

Ruzsa's Problem (Section 2, lines 512–521; Problem 3.2 in Croot and Lev, *Open problems in
additive combinatorics*, 2007) is an open problem in the source paper rather than a claimed
theorem: its statement is captured as the `Prop` predicates `ZMod.RuzsaUniformAP4ProblemAt` and
`ZMod.RuzsaUniformAP4Problem`, and `MainResults.lean` proves under standard Lean axioms that
`¬ ZMod.RuzsaUniformAP4ProblemAt K` holds for every exponent $K \le 4$
(`not_ruzsaUniformAP4ProblemAt_of_le_four`), showing that any valid polynomial density exponent
must satisfy $K \ge 5$.

See `## Formalization Notes` for a collegial note on the hypotheses $N \ge 3$ and `IsUnit (2 * a)` in Lemma 3
(with compiling counterexamples at $N = 2$ and $N = 100$) and on how the downstream results
(Lemma 4, Corollary 5, and Theorem 6) hold unconditionally for all large moduli $N$ (prime or
composite).

## Module Structure & Main Results

All paper-specific declarations live inside `namespace Papers.arxiv_2004_07598` across the modules
under `Papers/arxiv_2004_07598/`:

| Module | Mathematical content & key declarations |
|:--- |:--- |
| `Defs.lean` | Cyclic Fourier coefficients `dftCoeff` and `setDftCoeff` bridged to `AddChar.fourierTransform` and `ZMod.IsCyclicFourierUniform` (`isCyclicFourierUniform_iff_setDftCoeff`); normalized 3-AP and 4-AP expectations `expectAP3`, `expectAP3Set`, `expectAP4`, `expectAP4Set` (`expectAP4Set_eq_ap4Count_div_sq`); 3-AP uniformity estimate `abs_expectAP3Set_sub_density_cube_le`; quadratic identity `quad_ap4_diff_eq_zero`; Fourier positivity `expect_linear_quadruple_eq_sum_setDftCoeff` and `pow_four_density_le_expect_linear_quadruple`; cyclic intervals `cyclicInterval`, `IsCyclicInterval`, `IsSignedIntervalComb`. |
| `CubeProjection.lean` | **Lemma 1**: signed indicator `gowersGridSign` on $\{1, 2, 3, 4\}^3 \subset \mathbb{Z}^3$ with 4-AP sum $-72$ (`finsum_ap4_gowersGridSign_eq`), Freiman $2$-isomorphism `gowersFreimanProj` ($\phi(a,b,c) = a + 8b + 64c$), projected function `gowersIntSign` supported in $\{1, \dots, 300\}$, and `lemma1_exists_int_sign_ap4_neg`. |
| `IntervalFunction.lean` | **Corollary 2**: block intervals `gowersBlock` of length $\lfloor N / 1200 \rfloor$, 64-interval function `gowersF`, exact factorization `expectAP4_gowersF_eq`, quantitative bound `expectAP4_gowersF_le` ($\le -1/100000$ for $N \ge 6000$), and `corollary2_exists_signed_interval_comb_ap4_neg`. |
| `QuadraticPhase.lean` | **Lemma 3**: Weyl-differencing quadratic-phase bounds (`norm_dftCoeff_quadPhase_le_int`, `norm_dftCoeff_quadPhase_eq_of_isUnit`), cyclic-interval $L^1$ Fourier bounds (`sum_norm_setDftCoeff_isCyclicInterval_le_two_log` for $N \ge 3$), convolution estimates (`lemma3_norm_dftCoeff_interval_mul_quadPhase_le`, `lemma3_odd_prime`, `norm_dftCoeff_interval_mul_quadPhase_le_int`), and sharpness counterexamples (`lemma3_counterexample_prime_two`, `lemma3_counterexample_composite_hundred`). |
| `IntervalDecomposition.lean` | General cyclic-interval decomposition for no-sign-jump $\{-1, 0, 1\}$ functions (`cyclic_interval_decomp_of_no_sign_jump`) and slice bounds for $F_d$ ($\le 256$ intervals, `exists_interval_decomp_gowersF_d`) and $F_x$ ($\le 384$ intervals, `exists_interval_decomp_gowersF_x`). |
| `QuadraticModulation.lean` | **Lemma 4**: quadratically modulated function `gowersG` ($[-4, 4]$-valued), uniform Fourier bound `norm_dftCoeff_gowersG_le` ($512 N^{-1/2} \log N$), and 256-tuple expansion `lemma4_abs_expectAP4_gowersG_sub_le` ($2^{18} N^{-1/2} \log N$) unconditional for all $N \ge 6000$. |
| `UniformFunction.lean` | **Corollary 5**: normalized $[0, 1]$-valued function `gowersP` ($P = (G + 4)/8$), 16-term 4-AP expansion `expectAP4_gowersP_eq`, quantitative threshold `expectAP4_gowersP_le_threshold` ($\le 1/16 - 2^{-29}$ for $N \ge 2^{136}$), and `corollary5_exists_uniform_function_ap4_lt`. |
| `BernoulliSampling.lean` | Product Bernoulli random subset model `bernoulliProdMeasure` and `sampledSet`, complex Hoeffding tail and union bounds (`measureReal_norm_setDftCoeff_sub_ge_le`, `measureReal_exists_norm_setDftCoeff_sub_gt_le`), expected 4-AP upper bounds (`integral_expectAP4Set_le`, `integral_expectAP4Set_le_of_coprime_six`), and Markov extraction `exists_sampledSet_fourier_close_and_expectAP4_le`. |
| `MainResults.lean` | **Theorem 6** (`exists_uniformSet_ap4_lt_threshold`, `exists_uniformSet_ap4Count_le_threshold`, `theorem6_exists_uniformSet_ap4_lt`, `theorem6_exists_uniformSet_seq_tendsto`), disproof of Gowers's uniform 4-AP conjecture (`GowersUniformAP4Conjecture`, `not_gowersUniformAP4Conjecture`), Wolf's 18-point $\pm 1$ remark (`wolf_remark_exists_pm1_18_ap4_eq_neg_36`), and `not_ruzsaUniformAP4ProblemAt_of_le_four`. |
