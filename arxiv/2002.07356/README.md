# Formalization of arXiv:2002.07356 — *Density of Metric Small Cancellation in Finitely Presented Groups*

- **Paper**: Alex Bishop and Michal Ferov, *Density of Metric Small Cancellation in Finitely Presented Groups* ([arXiv:2002.07356](https://arxiv.org/abs/2002.07356), updated `2020-09-08`; published in J. Groups Complex. Cryptol. **12** (2020), no. 2, `gcc:6200`, DOI: [10.46298/jgcc.2020.12.2.6200](https://doi.org/10.46298/jgcc.2020.12.2.6200))
- **Source**: `small_cancellation.tex` (published jGCC camera-ready revision `10.46298/jgcc.2020.12.2.6200`, updated `2020-09-08`)
- **Lean module root**: `Papers.arxiv_2002_07356` (`Papers/arxiv_2002_07356/*.lean`)
- **Scope**: Formalizes all 12 numbered theoretical results (Theorems 1.1–1.2, Proposition 2.1, Lemmas 3.1 and 3.3, Corollaries 3.2, 3.4, and 3.6, Proposition 3.5, and Propositions 4.1–4.3), Equation (3.1), Subsection 2.2 random-group density models, and Subsection 4.1 relator-length plateaus. Appendix A (*Experimental Results*, computational heatplots) is not formalized.
- **Shared library dependencies**:
  - `PaperLib.GroupTheory.FreeGroup.CyclicallyReducedCount`
  - `PaperLib.GroupTheory.SmallCancellation.FreeGroupMetric`
  - `PaperLib.GroupTheory.FreeGroup.CentralTree`
  - `PaperLib.GroupTheory.Equations.PowerEquation`
  - `TauCeti.GroupTheory.FreeGroup.ProperPower.Basic` and `TauCeti.GroupTheory.PresentedGroup`

## Source & Attribution

- **Title**: *Density of Metric Small Cancellation in Finitely Presented Groups*
- **Author(s)**: Alex Bishop, Michal Ferov
- **Copyright**: Copyright © 2020 Alex Bishop, Michal Ferov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.07356 (`arXiv:2002.07356`, updated `2020-09-08`); DOI: https://doi.org/10.46298/jgcc.2020.12.2.6200; *Journal of Groups, Complexity, Cryptology*, Volume 12, Issue 2 (September 9, 2020), `gcc:6200`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All clarified hypotheses, convention choices, and statement discrepancies relative to `small_cancellation.tex` (*Density of Metric Small Cancellation in Finitely Presented Groups*, Alex Bishop and Michal Ferov) are documented below: (1) exact source location, (2) mathematical explanation, (3) compiling Lean 4 witness under standard Lean axioms satisfying all remaining original hypotheses, and (4) amended theorem(s).

---

### 1. Off-by-one Case 2 multiplier in Lemma 3.1 (Subsection 3.1, lines 295–310 and 352–360)

1. **Source location**: `small_cancellation.tex`, Subsection 3.1, Lemma 3.1 (lines 295–310) and its proof (lines 352–360: *"$\ell - 2\lceil\lambda\ell\rceil - 2$ choices for $|a|$"*).
2. **Explanation**: In Case 2 of the proof, a cyclic permutation $w'$ factors as $w' = x a y b$ with $|x| = |y| = c = \lceil \lambda \ell \rceil$ and $|a|, |b| \ge 1$. Since $|a| + |b| = \ell - 2c$ and $|b| \ge 1$, the length $|a|$ ranges over $1 \le |a| \le \ell - 2c - 1$, giving $\max(\ell - 2c - 1, 0)$ choices rather than $\ell - 2c - 2$.
   - When $\ell = 3$, $r = 2$, $\lambda = 1/6$ ($c = 1$), $\ell - 2c - 2 = -1 < 0$, so the printed formula evaluates to $-36 < 0 \le \mathrm{NC}^1_{1/6}(2, 3)$.
   - Even in the regime $2c + 2 \le \ell$ where the printed multiplier is nonnegative, at $\ell = 4$, $r = 3$, $\lambda = 1/6$ ($c = 1$, $2c + 2 = 4 \le \ell$), every cyclically reduced word of length $4$ over $3$ generators repeats a generator by pigeonhole and hence belongs to $\mathrm{NC}^1_{1/6}$, giving $\mathrm{NC}^1_{1/6}(3, 4) = \mathrm{CR}(3, 4) = 630$, whereas the printed formula evaluates to $2 \cdot 4 \cdot (4 - 2 - 2) \cdot 6 \cdot 5^2 + 4 \cdot 6 \cdot 5^2 = 600 < 630$.
3. **Compiling Lean witnesses** (`Papers/arxiv_2002_07356/LowerBound.lean`):
   - `Papers.arxiv_2002_07356.erratum_nc1_printed_neg_witness`
   - `Papers.arxiv_2002_07356.erratum_nc1_off_by_one_witness`
4. **Sharp amended declarations** (`Papers/arxiv_2002_07356/LowerBound.lean`):
   - `Papers.arxiv_2002_07356.nc1UpperBound` (replaces the Case 2 multiplier with the truncated natural factor `(l - 2 * c - 1 : ℕ)`)
   - `Papers.arxiv_2002_07356.nc1Count_le`
   - `Papers.arxiv_2002_07356.nc1Count_cast_le`

---

### 2. Empty relator omission at $\ell_1 = 0$ in Equation (3.1) (Subsection 3.1, lines 277–290; also invoked at $\ell_1 = 0$ in Subsection 2.2, lines 200–212)

1. **Source location**: `small_cancellation.tex`, Subsection 3.1, Equation (3.1) (lines 277–290), and Subsection 2.2 (lines 200–204 and 208–212).
2. **Explanation**: Equation (3.1) states
   $$p_\lambda(r,\ell_1,\ell_2,m) \ge 1 - m\cdot\frac{\mathrm{NC}^1_\lambda(r,\ell_1,\ell_2)}{\mathrm{CR}(r,\ell_1,\ell_2)} - \binom{m}{2}\cdot\frac{\mathrm{NC}^2_\lambda(r,\ell_1,\ell_2)}{\mathrm{CR}(r,\ell_1,\ell_2)^2}$$
   without requiring $\ell_1 \ge 1$. When $\ell_1 = 0$, the identity word $1$ lies in the ball of cyclically reduced words of length $\le \ell_2$ (`cycWordBallFinset α 0 l₂`), and any presentation containing $1$ fails `IsMinimalRelatorList` (and hence `IsMetricSmallCancellation`), yet $1$ satisfies neither `HasSelfOverlap` ($\mathrm{NC}^1_\lambda$) nor `HasPairOverlap` ($\mathrm{NC}^2_\lambda$). At $r = 2$, $\lambda = 1/6$, $\ell_1 = 0$, $\ell_2 = 1$, $m = 1$, there are $5$ cyclically reduced words of length $\le 1$ ($1$ and the $4$ signed generators), of which $4$ satisfy $C'(1/6)$, so $p_{1/6}(2, 0, 1, 1) = 4/5$, whereas $\mathrm{NC}^1_{1/6}(2, 0, 1) = 0$ makes the printed right-hand side evaluate to $1 > 4/5$.
3. **Compiling Lean witness** (`Papers/arxiv_2002_07356/Presentations.lean`):
   - `Papers.arxiv_2002_07356.erratum_eq_overall_bound_zero_witness`
4. **Sharp amended declarations** (`Papers/arxiv_2002_07356/Presentations.lean` and `Papers/arxiv_2002_07356/LowerBound.lean`):
   - `Papers.arxiv_2002_07356.overall_lower_bound_of_pos` (exact printed inequality for `1 ≤ l₁`)
   - `Papers.arxiv_2002_07356.overall_lower_bound` (amended inequality valid for all `l₁ ≤ l₂`, adding `if l₁ = 0 then 1 else 0` to the numerator of the `m` term)
   - `Papers.arxiv_2002_07356.one_sub_lowerProbBound_zero_le` and `Papers.arxiv_2002_07356.one_sub_smallCancProb_zero_le` (recover the $8 m^2 r \ell^3 (2r-1)^{-\lambda\ell-1}$ estimate for $\ell_1 = 0, \ell \ge 1$ by folding $+1$ into the $\ell = 1$ term)

---

### 3. Missing positive-denominator condition $\lambda e \ln(2r - 1) > 3$ in Proposition 4.1 (Section 4, lines 799–823 and 833–852)

1. **Source location**: `small_cancellation.tex`, Section 4, Proposition 4.1 (lines 799–823) and proof (lines 837–851).
2. **Explanation**: The first disjunct of Proposition 4.1 asserts that
   $$\ell_2 \ge e\cdot\frac{\ln(8rm^2) - \ln(1-p) - \ln(2r-1)}{\lambda e \ln(2r-1) - 3}$$
   implies $p \le p^\leqslant_\lambda(r,\ell_1,\ell_2,m) \le p_\lambda(r,\ell_1,\ell_2,m)$, without requiring $\lambda e \ln(2r - 1) - 3 > 0$. In the proof (lines 837–851), dividing the inequality $(\lambda e \ln(2r - 1) - 3)\ell_2 \ge e(\ln(8rm^2) - \ln(1-p) - \ln(2r-1))$ by $\lambda e \ln(2r - 1) - 3$ is valid only when this denominator is positive (at $\lambda = 1/6$, this excludes ranks $2 \le r \le 376$). Whenever $\lambda e \ln(2r - 1) < 3$ (including $r = 2$ at $\lambda = 1/6$, since $\frac{1}{6} e \ln 3 < 1 < 3$) and the numerator is positive, the printed right-hand side is negative, so the hypothesis holds trivially for $\ell_1 = \ell_2 = 1$ regardless of $m$. In particular, at $r = 2$, $\lambda = 1/6$, $\ell_1 = \ell_2 = 1$, $m = 3$, $p = 1/2$, the printed bound holds ($\mathrm{RHS} < 0 \le 1$) while $p_{1/6}(2, 1, 1, 3) = 0 < 1/2$ and $p^\leqslant_{1/6}(2, 1, 1, 3) < 1/2$. The second disjunct of Proposition 4.1 (the rank bound in $r$) holds unconditionally.
3. **Compiling Lean witness** (`Papers/arxiv_2002_07356/ParameterBounds.lean`):
   - `Papers.arxiv_2002_07356.erratum_prop_various_bounds_neg_denom_witness`
4. **Amended declarations** (`Papers/arxiv_2002_07356/ParameterBounds.lean`):
   - `Papers.arxiv_2002_07356.lowerProbBound_ge_of_length_ge`
   - `Papers.arxiv_2002_07356.smallCancProb_ge_of_length_ge`
   - `Papers.arxiv_2002_07356.lowerProbBound_ge_of_length_or_rank`
   - `Papers.arxiv_2002_07356.smallCancProb_ge_of_length_or_rank`
   - Realization witness for the positive-denominator regime ($r = 1025$, $\lambda = 1/6$): `Papers.arxiv_2002_07356.prop_various_bounds_length_nonempty_witness`

---

### 4. Undercounting of block $a_{i,1}$ in Proposition 3.5 when $\ell \equiv 0 \pmod{\lceil \lambda \ell \rceil}$ (Subsection 3.2, lines 585–638 and 684–692)

1. **Source location**: `small_cancellation.tex`, Subsection 3.2, Proposition 3.5 (lines 585–638) and proof (lines 684–692).
2. **Explanation**: Proposition 3.5 bounds the number of choices for $w_i = b_i a_{i,1}\cdots a_{i,\ell_1}$ using $\beta(r,\ell,m) = \mathrm{FR}(r, \ell_2)$ for $b_i$ (where $\ell_2 = \ell \bmod \lceil \lambda\ell \rceil$) and caps each block $a_{i,k}$ ($1 \le k \le \ell_1$) at $\min\bigl((2r-1)^{\lceil\lambda\ell\rceil}, \alpha_{i,k}(r,\ell,m)\bigr)$. However, when $\ell_2 = 0$, the remainder prefix $b_i$ is the empty word $\varepsilon$ (with exact count $\mathrm{FR}(r, 0) = 1$), so $a_{i,1}$ begins at offset $0$ of $w_i$ with no preceding letter and therefore admits $\mathrm{FR}(r, c) = 2r(2r-1)^{c-1}$ freely reduced choices ($c = \lceil\lambda\ell\rceil$) rather than $(2r-1)^c$. Evaluating the printed formula (`upperProbBoundPrinted`) with exact $\beta = \mathrm{frCount}(r, \ell_2)$ and cap $(2r-1)^c$ strictly underestimates $p_\lambda(r,\ell,\ell,m)$:
   - At $r = 2$, $\lambda = 1/6$, $\ell = 1$, $m = 1$: `upperProbBoundPrinted = 3/4 < 1 = smallCancProb`.
   - At $r = 2$, $\lambda = 1/6$, $\ell = 2$, $m = 1$: `upperProbBoundPrinted = 1/2 < 2/3 = smallCancProb`.
   By contrast, evaluating the real closed-form expression $2r(2r-1)^{\ell_2 - 1}$ at $\ell_2 = 0$ yields $2r/(2r-1)$, which matches the exact missing ratio on $a_{i,1}$, while in `ℕ` the truncated closed-form expression `frFormula r 0 = 2 * r` exceeds `1` by a factor of `2 * r`, strictly exceeding and thereby absorbing the real factor $2r/(2r-1)$ and restoring validity of the literal formula variant (`upperProbBoundFormula`). Repairing the $(k = 1, \ell \bmod c = 0)$ block cap via `upperRepairedCap` gives the sharp bound `upperProbBound` (attaining exact equality $1$ and $2/3$ on both witnesses).
3. **Compiling Lean witnesses** (`Papers/arxiv_2002_07356/UpperBound.lean`):
   - `Papers.arxiv_2002_07356.erratum_prop_upper_bound_exact_fr_witness_one`
   - `Papers.arxiv_2002_07356.erratum_prop_upper_bound_exact_fr_witness_two`
4. **Sharp amended declarations** (`Papers/arxiv_2002_07356/UpperBound.lean`):
   - `Papers.arxiv_2002_07356.upperRepairedCap`
   - `Papers.arxiv_2002_07356.upperProbBound` and `smallCancProb_le_upperProbBound`
   - `Papers.arxiv_2002_07356.upperProbBoundFormula`, `upperProbBound_le_upperProbBoundFormula`, and `smallCancProb_le_upperProbBoundFormula`

---

### Domain Clarifications & Minor Typographical Slips

* **Closed-form counting formulas at $\ell = 0$ (Section 3, lines 230–243)**:
  Both `frFormula r 0 = 2 * r` (`card_wordSphereFinset_zero_ne_frFormula` in `Presentations.lean`) and Rivin's `crFormulaReal r 0 = 2 * r` (`card_cycWordSphereFinset_zero_ne_rivin` in `PaperLib.GroupTheory.FreeGroup.CyclicallyReducedCount`) differ from the exact $\ell = 0$ count `1` whenever `2 ≤ r`; exact sphere/ball counts `frCount` and `crCount` handle $\ell = 0$ explicitly.
* **Gromov density relator count and line 213 typo (Subsection 2.2 / Proposition 2.1, lines 184–219)**:
  $f_{X,d}(\ell) = (2r-1)^{d\ell}$ is real-valued in general and rounded to `ℕ` via `Nat.floor` in `gromovRelatorCount` (with general bounded sequences handled in `tendsto_smallCancProb_ball_of_density_lt` and `tendsto_smallCancProb_ashcroftRoneyDougal_of_le`); line 213 also prints $f_{X,d}(d\ell)$ as a typo for $f_{X,d}(\ell)$. Because `smallCancPres` requires $m \ge 1$ and $C'(\lambda)$ at $\ell = 0$ fails minimality when $m \ge 1$, the `presModelProb` density statements explicitly require `0 ≤ d` and `1 ≤ l`.
* **Proof typos in Subsection 3.2 (line 690) and Section 4 (line 1015)**:
  Line 690 prints $\alpha_{i,1}(r,\ell,m) = \mathrm{FR}(r, \ell) - 2(i-1)\ell$ instead of $\mathrm{FR}(r, \lceil\lambda\ell\rceil) - 2(i-1)\ell$ (correctly stated on line 621), and line 1015 prints $(2r-1)^{1 - \lceil\lambda\ell\rceil}$ in the denominator instead of $(2r-1)^{1 + \lceil\lambda\ell\rceil}$ (the final inequality on lines 77 and 1021 is unaffected).
* **Logarithm at zero probability in Theorem 1.2 (`small_cancellation.tex`, lines 73–78)**:
  When $\mathrm{FR}(r, \lceil\lambda\ell\rceil) < 2m\ell$, $p^\geqslant_\lambda(r,\ell,m) = 0$ so $1/p^\geqslant$ is $+\infty$. Guarding `0 < upperProbBound r lam l m` (`log_inv_upperProbBound_ge`) or working in `EReal` (`ereal_log_inv_upperProbBound_ge`) avoids Mathlib's totalized `Real.log (1 / 0) = 0` (`log_inv_upperProbBound_zero_hazard_witness`).

## Mathematical Overview & Highlights

1. **Free-Group Counting, Presentation Spaces & Overall Lower Bound (`Presentations.lean`)**:
   - Connects the exact combinatorial counting formulas `frCount` / `frFormula` and Rivin's `crCount` / `crFormulaReal` / `crRange` to `wordSphereFinset`, `cycWordSphereFinset`, and `cycWordBallFinset` on `FreeGroup α`.
   - Constructs the finite uniform random presentation spaces `presSpace α l₁ l₂ m` (`presSphereSpace`, `presBallSpace`), the small-cancellation subset `smallCancFinset`, exact probability `smallCancProb`, and failure sets `nc1Finset` / `nc1Count` / `nc1BallCount` ($\mathrm{NC}^1_\lambda$) and `nc2PairFinset` / `nc2Count` / `nc2SelfCount` ($\mathrm{NC}^2_\lambda$), proving alphabet-cardinality and relator-permutation invariance.
   - Proves the union-bound estimate Equation (3.1) (`overall_lower_bound_of_pos` for `1 ≤ l₁`, and `overall_lower_bound` amended with `+ 1` when `l₁ = 0`, together with the Note 2 witness `erratum_eq_overall_bound_zero_witness`).
2. **Random Group Density Models (`DensityModels.lean`)**:
   - Formalizes the presentation universe $\mathcal{W}$ (`allPresentations` and its exhaustion `allPresentations_eq_iUnion`), `smallCancPres`, and `presModelProb`.
   - Defines `IsGenericFewRelators` and `IsStronglyGenericFewRelators` in the few-relations model, deriving the explicit $\ell^3$ error bound and exponential strong genericity of $C'(\lambda)$ for $0 < \lambda \le 1/6$ and $|\alpha| \ge 2$ (`smallCancPres_isStronglyGenericFewRelators`).
   - Defines Gromov density genericity/negligibility (`gromovRelatorCount`, `IsGenericAtDensity`, `IsNegligibleAtDensity`), proves the exact line-211 error bound `one_sub_lowerProbBound_gromov_le`, and establishes genericity at all densities $0 \le d < \lambda/2$ (`smallCancPres_isGenericAtDensity` and `tendsto_smallCancProb_ball_of_density_lt`).
   - Defines Ashcroft–Roney-Dougal fixed-length growing-rank genericity (`IsGenericAshcroftRoneyDougal`) and proves Proposition 2.1 (`smallCancPres_isGenericAshcroftRoneyDougal`, `tendsto_smallCancProb_sphere_ashcroftRoneyDougal`), backed by the intended-domain witness `smallCancPres_intended_domain_witness`.
3. **Lower Bounds on $\mathrm{NC}^1_\lambda$, $\mathrm{NC}^2_\lambda$, and $p_\lambda$ (`LowerBound.lean`)**:
   - Proves the single-relator failure bound Lemma 3.1 (`nc1UpperBound`, `nc1Count_le`, `nc1Count_cast_le`), amending the Case 2 off-by-one factor from $(\ell - 2\lceil\lambda\ell\rceil - 2)$ to $(\ell - 2\lceil\lambda\ell\rceil - 1)_+$ alongside Note 1 witnesses `erratum_nc1_printed_neg_witness` and `erratum_nc1_off_by_one_witness`.
   - Proves the rough exponential bound Corollary 3.2 (`nc1UpperBound_rough_le`, `nc1BallCount_rough_le`, and the sharp $\ell_1 = 0$ bound `one_add_nc1Ball_sum_zero_rough_le`).
   - Proves the pair-relator failure bounds Lemma 3.3 (`nc2PairUpperBound`, `nc2Count_le`) and Corollary 3.4 (`nc2SelfCount_rough_le`, `nc2Count_rough_le`).
   - Defines `lowerProbBound` ($p^\leqslant_\lambda$) and proves Theorem 1.1 (`lowerProbBound_le_smallCancProb`, `one_sub_lowerProbBound_le`, `one_sub_lowerProbBound_zero_le`, `tendsto_lowerProbBound`, and `tendsto_smallCancProb_of_lower`).
4. **Upper Probability Bounds (`UpperBound.lean`)**:
   - Formalizes Proposition 3.5 (`upperOmega`, `upperBeta`, `upperBetaFormula`, `upperAlpha`, `upperRepairedCap`, `upperFactor`, `upperProbBound`, `upperProbBoundFormula`), proving `smallCancProb_eq_zero_of_frCount_lt`, `smallCancProb_le_upperProbBound`, and `smallCancProb_le_upperProbBoundFormula`, along with Note 4 witnesses `erratum_prop_upper_bound_exact_fr_witness_one` and `erratum_prop_upper_bound_exact_fr_witness_two`.
   - Proves Corollary 3.6 (`upperProbBound_le_rough_upper`, `smallCancProb_le_rough_upper`).
5. **Parameter Trade-offs, Upper Asymptotics & Plateaus (`ParameterBounds.lean`)**:
   - Proves Proposition 4.1 (`lowerProbBound_ge_of_length_ge`, `lowerProbBound_ge_of_rank_ge`, `smallCancProb_ge_of_length_or_rank`) with the Note 3 positive-denominator guard `3 < lam * Real.exp 1 * Real.log (2 * r - 1)`, Note 3 witness `erratum_prop_various_bounds_neg_denom_witness`, and realization witness `prop_various_bounds_length_nonempty_witness`.
   - Proves Proposition 4.2 (`lowerProbBound_ge_of_relatorCount_le`, `smallCancProb_ge_of_relatorCount_le`) and Proposition 4.3 (`relatorCount_le_of_upperProbBound_ge`, `relatorCount_le_of_smallCancProb_ge`).
   - Completes Theorem 1.2 (`log_inv_upperProbBound_ge`, `ereal_log_inv_upperProbBound_ge`, `log_inv_upperProbBound_zero_hazard_witness`, `upperProbBound_lt_one_of_two_le`, `tendsto_upperProbBound`, `tendsto_log_inv_upperProbBound`), proves the Subsection 4.1 relator-length plateau lemmas (`ceil_mul_eq_succ_iff`, `ceil_inv_nat_mul_eq_succ`, `smallCancProb_le_smallCancProb_one`), and verifies joint satisfiability on `(Fin 3, 1/6, 48, 2, 1/2)` in `joint_bounds_intended_domain_witness`.

## Source-to-Lean Correspondence

All paper declarations live in `namespace Papers.arxiv_2002_07356`.

| Paper Item (`small_cancellation.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 (lines 56–66) | `LowerBound.lean` | `lowerProbBound`, `lowerProbBound_le_smallCancProb`, `one_sub_lowerProbBound_le`, `tendsto_lowerProbBound`, `tendsto_smallCancProb_of_lower` |
| Section 1, Theorem 1.2 (lines 70–85) | `UpperBound.lean`, `ParameterBounds.lean` | `upperProbBound`, `smallCancProb_le_upperProbBound`, `log_inv_upperProbBound_ge`, `ereal_log_inv_upperProbBound_ge`, `upperProbBound_lt_one_of_two_le`, `tendsto_upperProbBound`, `tendsto_log_inv_upperProbBound` |
| Subsection 2.1, Defs. $F(X)$, $\|w\|$, $w_{\ll d}$, $\mathrm{CR}$, $W^S$, minimal, power-free, $C'(\lambda)$ (lines 96–157) | `PaperLib` (`FreeGroupMetric.lean`, `CyclicallyReducedCount.lean`), `Presentations.lean` | `FreeGroup.cyclicRotate`, `FreeGroup.cyclicSymmFinset`, `FreeGroup.IsMinimalRelatorList`, `FreeGroup.IsMetricSmallCancellation`, `IsCyclicallyReduced.card_cyclicSymmFinset_singleton_eq_iff` |
| Subsection 2.2, Random groups & Proposition 2.1 (lines 158–220) | `DensityModels.lean` | `allPresentations`, `allPresentations_eq_iUnion`, `smallCancPres`, `presModelProb`, `IsGenericFewRelators`, `IsStronglyGenericFewRelators`, `smallCancPres_isStronglyGenericFewRelators`, `gromovRelatorCount`, `IsGenericAtDensity`, `IsNegligibleAtDensity`, `smallCancPres_isGenericAtDensity`, `IsGenericAshcroftRoneyDougal`, `smallCancPres_isGenericAshcroftRoneyDougal` |
| Section 3, $\mathrm{FR}$, $\mathrm{CR}$, $\mathrm{NC}^1_\lambda$, $\mathrm{NC}^2_\lambda$, $p_\lambda$ (lines 222–270) | `Presentations.lean` | `frCount`, `frFormula`, `crCount`, `crRange`, `crFormulaReal`, `presSpace`, `presSphereSpace`, `presBallSpace`, `smallCancFinset`, `smallCancProb`, `nc1Finset`, `nc1Count`, `nc1BallCount`, `nc2PairFinset`, `nc2Count`, `nc2SelfCount` |
| Subsection 3.1, Equation (3.1) (lines 277–290) | `Presentations.lean` | `overall_lower_bound_of_pos`, `overall_lower_bound`, `erratum_eq_overall_bound_zero_witness` |
| Subsection 3.1, Lemma 3.1 & Corollary 3.2 (lines 295–449) | `LowerBound.lean` | `nc1UpperBound`, `nc1Count_le`, `nc1Count_cast_le`, `erratum_nc1_printed_neg_witness`, `erratum_nc1_off_by_one_witness`, `nc1UpperBound_rough_le`, `nc1BallCount_rough_le`, `one_add_nc1Ball_sum_zero_rough_le` |
| Subsection 3.1, Lemma 3.3 & Corollary 3.4 (lines 451–546) | `LowerBound.lean` | `nc2PairUpperBound`, `nc2Count_le`, `nc2PairUpperBound_self_rough_le`, `nc2SelfCount_rough_le`, `nc2PairUpperBound_rough_le`, `nc2Count_rough_le` |
| Subsection 3.2, Proposition 3.5 & Corollary 3.6 (lines 580–790) | `UpperBound.lean` | `upperOmega`, `upperBeta`, `upperAlpha`, `upperRepairedCap`, `upperFactor`, `upperProbBound`, `upperProbBoundFormula`, `smallCancProb_eq_zero_of_frCount_lt`, `smallCancProb_le_upperProbBound`, `smallCancProb_le_upperProbBoundFormula`, `erratum_prop_upper_bound_exact_fr_witness_one`, `erratum_prop_upper_bound_exact_fr_witness_two`, `upperProbBound_le_rough_upper`, `smallCancProb_le_rough_upper` |
| Section 4, Propositions 4.1, 4.2, and 4.3 (lines 791–1025) | `ParameterBounds.lean` | `erratum_prop_various_bounds_neg_denom_witness`, `lowerProbBound_ge_of_length_ge`, `lowerProbBound_ge_of_rank_ge`, `smallCancProb_ge_of_length_or_rank`, `prop_various_bounds_length_nonempty_witness`, `lowerProbBound_ge_of_relatorCount_le`, `smallCancProb_ge_of_relatorCount_le`, `relatorCount_le_of_upperProbBound_ge`, `relatorCount_le_of_smallCancProb_ge` |
| Subsection 4.1, Optimal relator length (lines 1026–1043) | `ParameterBounds.lean` | `ceil_mul_eq_succ_iff`, `ceil_inv_nat_mul_eq_succ`, `smallCancProb_one_one`, `smallCancProb_le_smallCancProb_one`, `joint_bounds_intended_domain_witness` |
