# *On the Expressiveness of Büchi Arithmetic* (`arXiv:2010.12892v3`)

Lean 4 formalization of Christoph Haase and Jakub Różycki, *On the Expressiveness of Büchi
Arithmetic* (`arXiv:2010.12892v3`, updated 2021-03-02, FoSSaCS'21; originally submitted 2020-10-24).

## Source & Attribution

- **Title**: *On the Expressiveness of Büchi Arithmetic*
- **Author(s)**: Christoph Haase, Jakub Różycki
- **Copyright**: Copyright © 2020 Christoph Haase, Jakub Różycki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.12892 (`arXiv:2010.12892v3`, updated 2021-03-02, FoSSaCS'21; submitted 2020-10-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and the Section 5 remark
in the compiled paper (`main.tex`, `arXiv:2010.12892v3`) are formalized in Lean 4 with zero
`sorry`s and depend strictly on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Minor formula and notation discrepancies in `arXiv:2010.12892v3` are documented
with machine-checked counterexamples and amended statements in `## Formalization Notes`.

## Formalization Notes

The notes below record minor formula and notation discrepancies identified in the compiled LaTeX
source (`main.tex`, `arXiv:2010.12892v3`) during formalization, together with Lean 4 witnesses on
instances satisfying the paper's standing assumptions ($p \ge 2$) and the corresponding amended
formal statements.

---

### 1. Swapped State Vectors and State Bound in Lemma 1 (`lem:reach-char`, Section 3, `main.tex:551-568`)

- **Source location**: `arXiv:2010.12892v3`, Section 3 (*The inexpressiveness of existential Büchi
  arithmetic*), state bound at `main.tex:551-553` and Lemma 1 (`lem:reach-char`) at
  `main.tex:562-568` (equation at `main.tex:566-567`).
- **Note**:
  1. For a system $\mat{A}\cdot\vec{x} = \vec{c}$ with $d$ variables and transition rule
     $\vec{q} \xrightarrow{\vec{u}} p\vec{q} + \mat{A}\cdot\vec{u}$, Lemma 1 (`main.tex:566-567`)
     states that $\vec{q} \xrightarrow{w} \vec{r}$ for $|w| = n$ and $y = p^n$ if and only if
     $\vec{q} = \vec{r}\cdot y + \mat{A}\cdot\vec{x}$ with $\|\vec{x}\|_\infty < y$. Expanding the
     forward recurrence over $n$ steps gives
     $$\vec{r} = p^n\vec{q} + \mat{A}\cdot\llbracket w\rrbracket_p = y\cdot\vec{q} + \mat{A}\cdot\vec{x},$$
     so the printed equation swaps $\vec{q}$ and $\vec{r}$.
  2. Just before Lemma 1 (`main.tex:551-553`), the text writes that only states satisfying
     $\|\vec{q}\|_\infty \le \|\mat{A}\|_{1,\infty}$ *and* $\|\vec{q}\|_\infty \le \|\vec{c}\|_\infty$
     can reach the accepting state. When $\vec{c} = \vec{0}$ (e.g., $x - 2y = 0$), intermediate
     states along accepting runs can have nonzero coordinates (such as $\vec{q} = (1)$), violating
     $\|\vec{q}\|_\infty \le \|\vec{c}\|_\infty = 0$; the additive bound
     $\|\vec{q}\|_\infty \le \|\mat{A}\|_{1,\infty} + \|\vec{c}\|_\infty$ holds for all systems.
- **Lean 4 witness** (`Papers/arxiv_2010_12892/AutomatonCounting.lean`):
  - `erratum_reach_char_swapped_states` exhibits the $1 \times 1$ system $x_0 = 1$ in base $p = 2$
    with word $w = [1]$ ($n = 1$, $y = 2$, $\llbracket w \rrbracket_2 = (1)$), initial state
    $\vec{q} = (0)$, and target state $\vec{r} = (1)$: the automaton reaches $\vec{r} = (1)$ from
    $\vec{q} = (0)$ in one step, whereas $\vec{q} = y\cdot\vec{r} + \mat{A}\cdot\vec{x}$ yields
    $(0) = 2 \cdot (1) + 1 \cdot (1) = (3)$, which is false.
- **Amended formalization**: `reach_linearSystemPartialDFA_iff` (proving the exact invariant
  $\vec{r} = p^{|w|}\vec{q} + \mat{A}\cdot\llbracket w\rrbracket_p$) and `BoundedLinearState` /
  `mem_boundedLinearState_of_reaches_rhs` (using
  $\|\vec{q}\|_\infty \le \|\mat{A}\|_{1,\infty} + \|\vec{c}\|_\infty$) in
  `Papers/arxiv_2010_12892/AutomatonCounting.lean`.

---

### 2. Universal Formula $\widetilde{\Phi}_{p, j}(x, y)$ (Section 4, `main.tex:865-868`)

- **Source location**: `arXiv:2010.12892v3`, Section 4 (*Expressive completeness of the
  $\Sigma_2$-fragment of Büchi arithmetic*), `main.tex:865-868`.
- **Note**: To give a universal $\Pi_1$-formula $\widetilde{\Phi}_{p, j}(x, y)$ equivalent to
  $\Phi_{p, j}(x, y)$ (`main.tex:850-853`), the source writes
  $$\widetilde{\Phi}_{p, j}(x, y) := P_p(x) \wedge \forall s\,\forall t\,\forall u\,\forall z\colon \Big(\neg(s = z + j\cdot x + t) \vee (z \ge x) \vee ((\neg V_p(u, t) \vee x \ge u) \wedge \neg(t = 0))\Big) \to \neg(s = y).$$
  Because the universal quantifiers $\forall s\,\forall t\,\forall u\,\forall z$ sit outside the
  implication and the antecedent contains the disjunct $z \ge x$, the formula
  $\widetilde{\Phi}_{p, j}(x, y)$ is in fact identically false for every $p, j, x, y$: choosing
  $(s, t, u, z) = (y, 0, 0, x)$ makes $z \ge x$ hold while falsifying $\neg(s = y)$. In
  particular, on the valid instance $(p, j, x, y) = (2, 0, 2, 4)$ (where $4 = 100_2$ has digit $0$
  at $2^1 = 2$), the intended digit predicate holds, whereas $\widetilde{\Phi}_{2,0}(2, 4)$ fails
  (both at $(s, t, u, z) = (4, 4, 1, 0)$ via $x \ge u$ and $t \ne 0$, and at
  $(s, t, u, z) = (4, 0, 0, 2)$ via $z \ge x$).
- **Lean 4 witnesses** (`Papers/arxiv_2010_12892/SigmaTwoCompleteness.lean`):
  - `sourceTildePhi_pj` defines the source formula from `main.tex:865-868`.
  - `erratum_sourceTildePhi_pj` proves both that `(digitPosPi1 0 (.ofConst 2) (.ofConst 4)).Realize 2 Fin.elim0`
    holds while `¬ (sourceTildePhi_pj 0 (.ofConst 2) (.ofConst 4)).Realize 2 Fin.elim0`, and that
    `∀ p j x y, ¬ (sourceTildePhi_pj j (.ofConst x) (.ofConst y)).Realize p Fin.elim0`.
- **Amended formalization**: `digitPosPi1`, `isPi_one_digitPosPi1`, and `realize_digitPosPi1` in
  `Papers/arxiv_2010_12892/SigmaTwoCompleteness.lean`.

---

### 3. Off-by-One Base Exponents in $\Phi_{U, w^+}(x)$, $\Psi_{k+1}(x)$, and $\Phi_{k+1}(x)$ (Section 5, `main.tex:990`, `main.tex:1028-1029`, `main.tex:1044-1045`)

- **Source location**: `arXiv:2010.12892v3`, Section 5 (*Existential Büchi arithmetic defines
  regular languages of polynomial growth*), proof of Lemma 8 (`main.tex:987-990`, equation at
  `main.tex:990`) and proof of Proposition 2 (`prop:poly-growth-re-ba`, `main.tex:1026-1029` and
  `main.tex:1044-1046`).
- **Note**: When $w = w' \cdot w_0$ with $w'$ ending in a nonzero digit and $w_0 \in 0^*$, a word
  in $w^+ 0^u$ ($u \in U$) ends with $|w_0| + u$ trailing zeros, so its maximal dividing power of
  $p$ is $p^{|w_0| + u} = p^{|w_0|} \cdot p^u$. In the proof of Lemma 8 (`main.tex:990`),
  $\Phi_{U, w^+}(x)$ instead writes $t = p^{|w_0| + 1} \cdot s$, introducing an extraneous factor
  of $p$; likewise, the proof of Proposition 2 writes $V_p(p^{|w_0| + 1} \cdot t, z)$ in
  $\Psi_{k+1}(x)$ (`main.tex:1028-1029`) and $x = y + p \cdot z \cdot \llbracket v_0 \rrbracket_p$
  in $\Phi_{k+1}(x)$ (`main.tex:1044-1045`), where $s = W_p(y, s)$ is already the smallest power
  of $p$ strictly greater than $y$ (so $z = p^{|w_y| + t}$ needs no extra factor of $p$).
- **Lean 4 witnesses** (`Papers/arxiv_2010_12892/PolyGrowthWords.lean`):
  - `sourceWordPlusZerosUPFormula` defines the source formula at `main.tex:987-990`.
  - `erratum_sourcePhi_UwPlus` proves in base $p = 2$ with $w = [1, 0]$ ($|w_0| = 1$) and
    $U = \{0\}$ that $x = \llbracket [1, 0] \rrbracket_2 = 2$ lies in $\llbracket w^+ 0^U \rrbracket_2$,
    yet fails `sourceWordPlusZerosUPFormula` because $V_2(t, 2)$ forces $t = 2 \ne 2^{1+1} \cdot 1 = 4$.
  - `sourcePrefixConcatFormula` and `erratum_sourcePhi_kplus1` exhibit the corresponding failure at
    `main.tex:1044-1045` for $p = 2$, $v_0 = [1]$, $N = \{[1]\}$, and
    $x = \llbracket [1, 1] \rrbracket_2 = 3$.
- **Amended formalization**: `wordPlusZerosUPFormula`, `definableSigma1_evalWordPlusZerosUP`,
  and `prefixConcatFormula` in `Papers/arxiv_2010_12892/PolyGrowthWords.lean`, and
  `definableSigma1_evalPlusChain` / `definableSigma1_evalStarChain` in
  `Papers/arxiv_2010_12892/PolyGrowthDefinability.lean`.

## Section-to-Module Mapping

### Paper Modules (`Papers/arxiv_2010_12892/`)

| Paper Section | Source Result | Lean Module & Key Declarations |
|---|---|---|
| §2 Preliminaries | Base-$p$ Büchi arithmetic $\mathbf{BA}_p$, MSD word evaluation $\llbracket w \rrbracket_p$, bit-length density $d_M(n)$, $\Sigma_i$/$\Pi_i$ hierarchy, negation elimination | [BuchiSyntax.lean](Papers/arxiv_2010_12892/BuchiSyntax.lean): `evalWordMSD`, `evalLangMSD`, `bitLengthCount`, `BuchiRelFormula`, `definableSigmaBA`, `definableBA`, `definablePA`, `realize_negPowPredRepaired`, `realize_negVpRepaired` |
| §3 Inexpressiveness (Automaton Model) | Lemma 1 (`lem:reach-char`), Lemma 2 (`lem:eq-eqp`), Lemma 3 (`lem:eqv-eqp`), Lemma 4 (`lem:dfa-properties`) | [AutomatonCounting.lean](Papers/arxiv_2010_12892/AutomatonCounting.lean): `LinearDiophantineSystem`, `linearSystemPartialDFA`, `reach_linearSystemPartialDFA_iff`, `SystemEqVal`, `SystemEqVal.toDFA`, `mem_toDFA_accepts_iff`, `cycleProjCount_val_eventuallyQuasiPoly`, `valDFA_cycle_dichotomy` |
| §3 Inexpressiveness (Normal Form Reduction) | Reduction of unary $\Sigma_1$-$\mathbf{BA}_p$ formulas to finite unions of `SystemEqVal.toDFA` projections | [FormulaToSystem.lean](Papers/arxiv_2010_12892/FormulaToSystem.lean): `exists_isPosExistential_of_isQF`, `SystemEqValDisjunct`, `exists_list_systemEqVal_of_isPosExistential`, `SystemEqVal.projZeroLang`, `exists_fin_systemEqVal_of_isSigmaOne` |
| §3 Inexpressiveness (Main Theorem) | Lemma 5 (`lem:eqv-growth`), Corollary 1 (`cor:eba-density`), Corollary 2 (`cor:eba-definability`), Theorem 1 (`thm:main`): $\Sigma_1\text{-}\mathbf{BA}_p \neq \mathbf{BA}_p$ | [Inexpressiveness.lean](Papers/arxiv_2010_12892/Inexpressiveness.lean): `valDFA_proj_growth_dichotomy`, `sigmaOneBA_density_dichotomy`, `not_mem_sigmaOneBA_of_intermediate_growth`, `twoPairsAltLang`, `bitLengthCount_evalLangMSD_twoPairsAltLang_odd`, `intermediate_growth_evalLangMSD_twoPairsAltLang`, `sigmaOneBA_ne_BA` |
| §4 $\Sigma_2$-Completeness | Theorem 2: $\Sigma_2\text{-}\mathbf{BA}_p = \mathbf{BA}_p$ for all $p \ge 2$ | [SigmaTwoCompleteness.lean](Papers/arxiv_2010_12892/SigmaTwoCompleteness.lean): `digitPosSigma1`, `realize_digitPosSigma1`, `digitPosPi1`, `realize_digitPosPi1`, `buchiFormulaToRel`, `relToBuchiFormula`, `mem_definableBA_iff_isPRecognizable`, `sigmaTwoBA_eq_BA` |
| §5 Poly-Growth Regular Languages (Building Blocks) | $W_p(x,y)$, $S_\ell(x,y)$, Lemma 6 ($S_U(x,y)$), Lemma 7 (`lem:w-star`), Lemma 8 ($\Phi_{U, w^+}(x)$), prefix concatenation | [PolyGrowthWords.lean](Papers/arxiv_2010_12892/PolyGrowthWords.lean): `pregSet`, `nextPowFormula`, `powerShiftPeriodFormula`, `powerShiftUPFormula`, `definableSigma1_powerShiftUP`, `wordStarFormula`, `definableSigma1_evalWordStar`, `wordPlusZerosUPFormula`, `definableSigma1_evalWordPlusZerosUP`, `prefixConcatFormula` |
| §5 Poly-Growth Regular Languages (Main Theorem) | Proposition 2 (`prop:poly-growth-re-ba`), Theorem 3 (`thm:preg-ba`): $\mathbf{PREG}_p \subseteq \Sigma_1\text{-}\mathbf{BA}_p$ and $\mathbf{PREG}_p \not\subseteq \mathbf{PA}$ | [PolyGrowthDefinability.lean](Papers/arxiv_2010_12892/PolyGrowthDefinability.lean): `exists_ultimatelyPeriodicTuple_lengths_of_isRegular`, `plusChain`, `definableSigma1_evalPlusChain`, `definableSigma1_evalStarChain`, `preg_subset_sigmaOneBA`, `preg_not_subset_PA` |

### Reusable Mathematical Foundations (`PaperLib/`)

| Topic | Lean Module & Key Declarations |
|---|---|
| Polynomial-growth regular languages ($v_0 w_1^* v_1 \cdots w_k^* v_k$) | `PaperLib/Computability/Automata/PolyGrowth.lean`: `RegularExpression.word`, `RegularExpression.starChain`, `Language.starChain`, `Language.HasPolyGrowth`, `Language.hasPolyGrowth_iff_isBigO`, `Language.IsRegular.hasPolyGrowth_iff_exists_finset_starChain` |
| Cooper quantifier elimination for Presburger arithmetic | `PaperLib/ModelTheory/Arithmetic/CooperQE.lean`: `CooperFormula`, `CooperFormula.eval`, `cooperQE`, `realize_cooperQE` |
| Quasi-polynomial fiber counting for Presburger / semilinear sets & growth on powers | `PaperLib/ModelTheory/Arithmetic/ParametricCounting.lean`: `FirstOrder.Language.presburger.eventuallyIsQuasiPolynomial_ncard_fiber`, `IsSemilinearSet.eventuallyIsQuasiPolynomial_ncard_fiber`, `EventuallyIsQuasiPolynomial.exists_linear_bound_on_powers` |
