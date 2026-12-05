# Number of $A + B \ne C$ Solutions in Abelian Groups and Application to Counting Independent Sets in Hypergraphs

Lean 4 formalization of Aliaksei Semchankau, Dmitry Shabanov, and Ilya Shkredov, *"Number of $A+B\ne C$ solutions in abelian groups and application to counting independent sets in hypergraphs"*, `arXiv:2012.13433` (`arXiv:2012.13433v1`, submitted 2020-12-24).

## Formalization Notes

This section records mathematical statement discrepancies identified in the compiled source `main.tex` (`arXiv:2012.13433v1`, submitted 2020-12-24) during formalization in Lean 4, together with compiling Lean counterexamples on genuine carriers and the repaired statements proved in this repository.

### 1. Exact vs. Lower-Bound Densities in the Intermediate $L^q$ Convolution Bound (Theorem 4, line 310)

- **Source statement (`arXiv:2012.13433v1`, `main.tex`, lines 295–315)**: Theorem 4 assumes $|A| \ge \alpha N$, $|B| \ge \beta N$, and $\kappa = \sqrt{\alpha\beta}$ in a finite abelian group $\mathbf{G}$ of order $N = |\mathbf{G}|$, and its justification (line 310) cites Croot, Łaba, and Sisask (*Combin. Probab. Comput.* 22 (2013), Theorem 1.2) for a Bohr set $\mathcal{B} = \mathrm{Bohr}(\Gamma, c\varepsilon)$ ($|\Gamma| \ll q / \varepsilon^2$) satisfying
  $$\sum_{x \in \mathbf{G}} \sum_{t \in \mathcal{B}} |(A * B)(x + t) - (A * B)(x)|^q \le (\varepsilon \kappa N)^q |\mathcal{B}| N.$$
- **Discrepancy**: In Croot–Łaba–Sisask (Theorem 1.2), the right-hand side $(\varepsilon \kappa N)^q |\mathcal{B}| N$ holds with absolute constants $c, C > 0$ for the **exact** densities $\alpha = |A|/N$ and $\beta = |B|/N$. Under loose density lower bounds $|A| \ge \alpha N$ and $|B| \ge \beta N$, taking $\alpha, \beta > 0$ arbitrarily small while keeping $A, B$ fixed makes $(\varepsilon \kappa N)^q |\mathcal{B}| N$ arbitrarily small while $|\mathcal{B}| \ge (c'\varepsilon / (2\pi))^{|\Gamma|} N \ge 2$ for large $N$.
- **Counterexample (`not_exists_abs_const_rpow_norm_addConvolution_sub_le_of_le` in `Papers/arxiv_2012_13433/AlmostPeriodicity.lean`)**: For any $c, C > 0$, setting $q = 2$, $\varepsilon = 1/2$, $M = \max(2, \lfloor (2\pi / \min(c/2, 1))^{\lfloor 8C \rfloor} \rfloor + 2)$, $\mathbf{G} = \mathbb{Z}/M\mathbb{Z}$, $A = B = \{0\}$, and $\alpha = \beta = \kappa = 1/M^3$ satisfies $|A| \ge \alpha M$ and $|B| \ge \beta M$, forces $|\mathcal{B}| \ge 2$ (yielding $t_0 \in \mathcal{B} \setminus \{0\}$ with $|(A * B)(t_0) - (A * B)(0)|^2 \ge 1$), and bounds the right-hand side by $1/(4M^2) < 1$.
- **Repaired statements (`Papers/arxiv_2012_13433/AlmostPeriodicity.lean`)**:
  - `exists_bohrFinset_rpow_norm_addConvolution_sub_le` proves line 310 with genuine absolute constants $c = 1/2 > 0$ and $C = 769 > 0$ (quantified outside $\forall G$) under exact densities $|A| = \alpha |\mathbf{G}|$ and $|B| = \beta |\mathbf{G}|$.
  - `exists_bohrFinset_cls_almostPeriod` proves Theorem 4 (Eq. (8)) with the same genuine absolute constants $c, C > 0$ outside $\forall G$ under the source density lower bounds $|A| \ge \alpha |\mathbf{G}|$ and $|B| \ge \beta |\mathbf{G}|$, applying the exact-density bound to $\alpha' = |A|/|\mathbf{G}| \ge \alpha$, $\beta' = |B|/|\mathbf{G}| \ge \beta$, $\kappa' = \sqrt{\alpha'\beta'} \ge \kappa$ and using $1 - (\varepsilon/\kappa)^q \le 1 - (\varepsilon/\kappa')^q$.

### 2. Ceiling-Rounding Term in Pollard's Popular-Sumset Bound (Theorem 8, lines 576–583)

- **Source statement (`arXiv:2012.13433v1`, `main.tex`, lines 576–583)**: For a prime $p$, subsets $A, B \subseteq \mathbb{F}_p$, and $\varepsilon \in (0, 1)$ with $\sqrt{\varepsilon} p < |A|, |B|$, the paper states
  $$|A +_\varepsilon B| \ge \min\{p, |A| + |B|\} - 2p\sqrt{\varepsilon}.$$
- **Discrepancy**: In the proof via Pollard's theorem at threshold $r = \lceil \sqrt{\varepsilon} p \rceil$, the ceiling introduces a $-1$ rounding term ($r < \sqrt{\varepsilon} p + 1$) that is not absorbed when $0 < \sqrt{\varepsilon} p < 1/2$.
- **Counterexample (`exists_card_popularSumset_zmod7_counterexample` in `Papers/arxiv_2012_13433/PollardGeneral.lean`)**: In $\mathbb{Z}/7\mathbb{Z}$ with $\varepsilon = 1/400 \in (0, 1)$ and $A = B = \{0\}$, we have $\sqrt{\varepsilon} \cdot 7 = 7/20 = 0.35 < 1 = |A| = |B|$ and $A +_\varepsilon B = \{0\}$ of cardinality $1$, whereas
  $$\min(7, |A| + |B|) - 2 \cdot 7 \sqrt{\varepsilon} = 2 - \frac{7}{10} = 1.3 > 1.$$
- **Repaired statements (`Papers/arxiv_2012_13433/PollardGeneral.lean`)**:
  - `card_popularSumset_zmod_sub_one_ge` proves the unconditional bound
    $$|A +_\varepsilon B| \ge \min(p, |A| + |B|) - 2p\sqrt{\varepsilon} - 1$$
    for all $\varepsilon \in (0, 1)$ with $\sqrt{\varepsilon} p < |A|, |B|$.
  - `card_popularSumset_zmod_ge` proves the exact unshifted bound
    $$|A +_\varepsilon B| \ge \min(p, |A| + |B|) - 2p\sqrt{\varepsilon}$$
    under the additional hypothesis $1 \le \sqrt{\varepsilon} p$.

### 3. Boundary Interval Width in Level-Set Decomposition (Lemma 11, lines 630–656)

- **Source statement (`arXiv:2012.13433v1`, `main.tex`, lines 630–656)**: Given functions $f, g : \mathbf{G} \to \mathbb{C}$ (real-valued in the application to $f = A * B$) with $\|f - g\|_\infty \le \delta$ outside $Y$ and oscillation at most $\delta$ of $g$ on each covering set $S_j$, Lemma 11 defines $X = \{x \in \mathbf{G} : f(x) \in [\alpha, \beta]\}$,
  $$E^- = \{x \in \mathbf{G} : f(x) \in [\alpha - \delta, \alpha)\}, \qquad E^+ = \{x \in \mathbf{G} : f(x) \in (\beta, \beta + \delta]\},$$
  and asserts that $\bigcup_{j : S_j \cap (X \setminus Y) \ne \emptyset} S_j = ((X \setminus Y) \cup Y') \cup E' \cup E''$ for some $Y' \subseteq Y$, $E' \subseteq E^-$, and $E'' \subseteq E^+$.
- **Discrepancy**: For $x_0 \in S_j \cap (X \setminus Y)$ and $x \in S_j \setminus Y$, the triangle inequality combines three $\delta$-errors:
  $$|f(x) - f(x_0)| \le |f(x) - g(x)| + |g(x) - g(x_0)| + |g(x_0) - f(x_0)| \le 3\delta,$$
  so $f(x)$ lies in $[\alpha - 3\delta, \beta + 3\delta]$ rather than $[\alpha - \delta, \beta + \delta]$.
- **Counterexample (`exists_semchankau_levelSet_one_delta_counterexample` in `Papers/arxiv_2012_13433/StructuralCovering.lean`)**: On $\mathbb{Z}/3\mathbb{Z}$ with $Y = \emptyset$, single-set cover $S_0 = \mathbb{Z}/3\mathbb{Z}$, $\alpha = \beta = 0$, $\delta = 1$, $f(1) = 3$, $f(0) = f(2) = 0$, and $g(1) = 2$, $g(0) = g(2) = 1$, every hypothesis holds ($\|f - g\|_\infty = 1$ and $\mathrm{osc}_{S_0}(g) = 1$), yet $1 \in S_0$ satisfies $f(1) = 3 \notin [-1, 1]$, so $S_0 \ne ((X \setminus Y) \cup Y') \cup E' \cup E''$ for any $E' \subseteq [-1, 0)$ and $E'' \subseteq (0, 1]$.
- **Repaired statement (`Papers/arxiv_2012_13433/StructuralCovering.lean`)**: `semchankau_levelSet_decomp` proves the exact decomposition with
  $$E^- = \{x \in \mathbf{G} : f(x) \in [\alpha - 3\delta, \alpha)\}, \qquad E^+ = \{x \in \mathbf{G} : f(x) \in (\beta, \beta + 3\delta]\}.$$

### 4. Parameter Thresholds, Exceptional Set, and Cardinality Bound in Bohr-Union Covering (Propositions 13 & 14, lines 693–775)

- **Source statements (`arXiv:2012.13433v1`, `main.tex`, lines 693–714 and 753–775)**: For $A, B \subseteq \mathbb{F}_p$ with $|A| = \alpha p$, $|B| = \beta p$, parameters $\delta, \varepsilon \in (0, 1]$ (and $\eta \in (0, 1]$ in Proposition 14), and $C = \mathbb{F}_p \setminus (A + B) \ne \emptyset$ (resp. $C \cap (A +_\eta B) = \emptyset$), Propositions 13 and 14 state the existence of $Y, W \subseteq \mathbb{F}_p$ with $C \setminus Y \subseteq W$, $|Y| \le \varepsilon^2 \alpha^2 \beta \delta^{-2} p$, $W = \bigcup_{j=1}^t S_j$ for shifts $S_j$ of a Bohr set of dimension $\le 2\varepsilon^{-2}\log_2(\alpha^{-1})$ and radius $\delta(\alpha\beta)^{-1/2}$, $W \cap (A +_\delta B) = \emptyset$ (resp. $W \cap (A +_{\eta + \delta} B) = \emptyset$), and
  $$|W| \le p - |A| - |B| + 2p\sqrt{\delta} \qquad \bigl(\text{resp. } |W| \le p - |A| - |B| + 2p\sqrt{\eta + \delta}\bigr).$$
- **Discrepancies**:
  1. **Factor of $9$ in $|Y|$**: Because Lemma 11 incurs a $3\times$ error across two $L^\infty$ deviations and one Bohr-translate oscillation, keeping total deviation below $\delta p$ uses threshold $(\delta/3)p$ on $Y = \{x : |f(x) - g(x)| \ge (\delta/3)p\}$, so Markov's $L^2$ inequality yields $|Y| \le 9\varepsilon^2 \alpha^2 \beta \delta^{-2} p$.
  2. **Bohr radius division by $6 \max(1, |\Gamma|)$**: Proposition 13's statement writes radius $\delta(\alpha\beta)^{-1/2}$ without dividing by the Bohr dimension $|\Lambda|$, whereas line 731 of its proof explicitly sets $\mathcal{B} = \mathrm{Bohr}(\Lambda, \zeta / |\Lambda|)$; with oscillation $(\delta/6)p$ around each shift center $s_j$ (so any two points in $s_j + \mathcal{B}$ differ by at most $(\delta/3)p$) and $\max(1, |\Gamma|)$ handling $\Gamma = \emptyset$, the Bohr radius is $(\delta/6)(\alpha\beta)^{-1/2} / \max(1, |\Gamma|)$.
  3. **$W \setminus Y$ vs. $W$**: In Lemma 11, the union $W$ of translates $S_j$ meeting $C \setminus Y$ equals $((C \setminus Y) \cup Y') \cup E''$ with $Y' = W \cap Y \subseteq Y$; on $Y'$, $|f - g|$ can exceed $(\delta/3)p$, so disjointness from $A +_\delta B$ (resp. $A +_{\eta + \delta} B$) and the resulting Pollard complement bound apply to $W \setminus Y$ (while $|W| \le |W \setminus Y| + |Y|$).
  4. **Density hypotheses from Theorem 8**: Line 727 invokes Pollard's popular-sumset bound (Theorem 8), which requires $\sqrt{\delta} \le \alpha, \beta$ in Proposition 13 and $\sqrt{\eta + \delta} \le \alpha, \beta$, $\eta + \delta \le 1$ in Proposition 14.
  5. **Clamp $\max(0, p - |A| - |B|)$ and $+1$ ceiling term**: Even when $\sqrt{\delta} \le \alpha, \beta$ and $Y = \emptyset$, the printed upper bounds omit the $+1$ ceiling-rounding term from Theorem 8 and (when $|A| + |B| > p$ in Proposition 14) clamping $p - |A| - |B|$ to $\max(0, p - |A| - |B|)$.
- **Counterexamples (`Papers/arxiv_2012_13433/StructuralCovering.lean`)**:
  - `exists_bohrUnion_compl_add_zmod5_counterexample` (Proposition 13): in $\mathbb{Z}/5\mathbb{Z}$ with $A = \{0, 1, 2\}$ ($\alpha = 3/5$), $B = \{0, 1\}$ ($\beta = 2/5$), $C = (\mathbb{Z}/5\mathbb{Z}) \setminus (A + B) = \{4\} \ne \emptyset$, $\delta = 1/400$, and $\varepsilon = 1/1200$, we have $\sqrt{\delta} = 1/20 \le \min(\alpha, \beta)$ and $9\varepsilon^2\alpha^2\beta\delta^{-2} \cdot 5 = 18/25 < 1$, forcing $Y = \emptyset$ and $|W| = |W \setminus Y| \ge 1$, whereas $5 - |A| - |B| + 2 \cdot 5\sqrt{\delta} = 1/2 < 1$.
  - `exists_bohrUnion_popularAdd_zmod5_counterexample` (Proposition 14, ceiling term): the same $A, B, C$ in $\mathbb{Z}/5\mathbb{Z}$ with $\eta = \delta = 1/800$ and $\varepsilon = 1/2400$ satisfy $C \cap (A +_\eta B) = \emptyset$ and $\sqrt{\eta + \delta} = 1/20 \le \min(\alpha, \beta)$, forcing $Y = \emptyset$ and $|W| = |W \setminus Y| \ge 1 > 1/2 = 5 - |A| - |B| + 2 \cdot 5\sqrt{\eta + \delta}$.
  - `exists_bohrUnion_popularAdd_neg_rhs_zmod5_counterexample` (Proposition 14, $\max(0, \cdot)$ clamp): in $\mathbb{Z}/5\mathbb{Z}$ with $A = B = \mathbb{Z}/5\mathbb{Z}$, $C = \emptyset$, and $\eta = \delta = \varepsilon = 1/50$ (where $1 \le \sqrt{\eta + \delta} \cdot 5$), $5 - |A| - |B| + 2 \cdot 5\sqrt{\eta + \delta} = -3 < 0 \le |W \setminus Y| \le |W|$.
- **Repaired statements (`Papers/arxiv_2012_13433/StructuralCovering.lean`)**: `exists_bohrUnion_cover_compl_add` (Proposition 13), `exists_bohrUnion_cover_disjoint_popularAdd` (Proposition 14 in $\mathbb{Z}/p\mathbb{Z}$), and `exists_bohrUnion_cover_disjoint_popularAdd_group` (general finite abelian groups, used directly in the dense three-step cascade of `RefinedAsymptotic.lean`).

### 5. Maximum-Cardinality vs. Inclusion-Maximal Proper Subgroup (Theorem 19, lines 969–978)

- **Source statement (`arXiv:2012.13433v1`, `main.tex`, lines 969–978)**: For a finite abelian group $\mathbf{G}$, subsets $A, B \subseteq \mathbf{G}$, and $\varepsilon \in (0, 1)$ with $\sqrt{\varepsilon}|\mathbf{G}| < |A|, |B|$, Theorem 19 states that for a "maximal proper subgroup $H$ of $\mathbf{G}$",
  $$|A +_\varepsilon B| \ge \min(|\mathbf{G}|, |A| + |B| - |H|) - 3\sqrt{\varepsilon}|\mathbf{G}|.$$
- **Discrepancy**: In Green and Ruzsa (*Israel J. Math.* 147 (2005), Corollary 6.2), "maximal proper subgroup" means a proper subgroup $H < \mathbf{G}$ of **maximum cardinality** ($|K| \le |H|$ for every proper subgroup $K < \mathbf{G}$), rather than an inclusion-maximal proper subgroup (`IsCoatom H`). In composite groups with proper subgroups of different prime indices, an inclusion-maximal proper subgroup can have strictly smaller order and violate the inequality.
- **Counterexample (`exists_card_popularSumset_zmod6_coatom_counterexample` in `Papers/arxiv_2012_13433/PollardGeneral.lean`)**: In $\mathbb{Z}/6\mathbb{Z}$, the subgroup $H = \{0, 3\}$ of cardinality $2$ is inclusion-maximal among proper subgroups (`IsCoatom H`). Taking $A = B = \{0, 2, 4\}$ and $\varepsilon = 1/400 \in (0, 1)$, we have $\sqrt{\varepsilon} \cdot 6 = 0.3 < 3 = |A| = |B|$ and $|A +_\varepsilon B| = |\{0, 2, 4\}| = 3$, whereas
  $$\min(6, |A| + |B| - |H|) - 3\sqrt{\varepsilon} \cdot 6 = \min(6, 4) - 0.9 = 3.1 > 3.$$
- **Repaired statement (`Papers/arxiv_2012_13433/PollardGeneral.lean`)**: `card_popularSumset_ge_of_maxCardProperAddSubgroup` proves the bound for any proper subgroup $H < \top$ maximizing `Nat.card H` among all proper subgroups of $G$, and `exists_isCoatom_addSubgroup_two_mul_card_le` proves that every finite abelian group $G$ with $|G| > 1$ admits such a subgroup $H$ (which is simultaneously a coatom and satisfies $2|H| \le |G|$).

## Source & Attribution

- **Title**: *Number of $A+B\ne C$ solutions in abelian groups and application to counting independent sets in hypergraphs*
- **Author(s)**: Aliaksei Semchankau, Dmitry Shabanov, Ilya Shkredov
- **Copyright**: Copyright © 2020 Aliaksei Semchankau, Dmitry Shabanov, Ilya Shkredov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.13433 (`arXiv:2012.13433v1`); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Coverage & Scope**: All compiled definitions, lemmas, propositions, theorems, and corollaries in `main.tex` (`arXiv:2012.13433v1`, Sections 1–5) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
  - Conjecture 1 (`CohenPerkinsSarantisTetaliConjecture`), the mod hypergraph $H^{\mathrm{mod}}_d$ (`modHypergraph`), Theorem 2 (`exists_const_hypergraphIndepSetCount_modHypergraph_sub_le`, `exists_const_hypergraphIndepSetCount_modHypergraph_refined_sub_le`), the disjoint-union log-density upper and lower bounds (`exists_const_logb_indepSetCount_disjointCopies_le`, `exists_const_logb_indepSetCount_disjointCopies_ge`), and the explicit refutation of unperturbed Conjecture 1 at $k = d = 3$ (`not_cohenPerkinsSarantisTetaliConjecture`);
  - Theorem 3 (`exists_bohrFinset_card_add_inter_ge`, Green's Bohr-set almost-periodicity in $\mathbb{Z}/p\mathbb{Z}$) and Theorem 4 (`exists_bohrFinset_cls_almostPeriod` and `exists_bohrFinset_rpow_norm_addConvolution_sub_le`, Croot–Łaba–Sisask $L^q$-almost-periodicity in general finite abelian groups with absolute constants $c, C > 0$ quantified outside $\forall G$);
  - Eq. (6) (`cauchy_davenport_sum_avoiding`, Cauchy–Davenport), Theorem 5 (`exists_const_sumAvoidingTripleCount_zmod_prime_sub_le`), Theorem 6 (`kneser_stabilizer_bound`), the subgroup-index counting bound (`card_addSubgroup_index_le_bound`), and Theorem 7 (`exists_const_sumAvoidingTripleCount_sub_le`);
  - Theorem 8 (`card_popularSumset_zmod_sub_one_ge`, `card_popularSumset_zmod_ge`), Lemma 9 (`exists_subset_sdiff_disjoint_popularSub`), Theorem 10 (`addDim_largeSpectrum_le`, Chang's theorem), Lemma 11 & Remark 12 (`semchankau_levelSet_decomp`, `semchankau_levelSet_decomp_pairwiseDisjoint`), Propositions 13 & 14 (`exists_bohrUnion_cover_compl_add`, `exists_bohrUnion_cover_disjoint_popularAdd`, `exists_bohrUnion_cover_disjoint_popularAdd_group`), Theorem 15 (`chernoff_abs_sum_sub_mean_ge_le`, Chernoff's inequality), and Theorem 16 (`exists_const_sumAvoidingTripleCount_zmod_prime_refined_sub_le`);
  - Theorem 19 (`card_popularSumset_ge_of_maxCardProperAddSubgroup`, Green–Ruzsa popular-sumset bound), Remark 20 (`card_add_card_add_card_le_of_disjoint_popularSumset`), Theorem 21 (`exists_const_sumAvoidingTripleCount_refined_sub_le`, $3 \cdot 4^N + 3N \cdot 3^N + O((3 - c_*)^N)$ for arbitrary finite abelian groups $G$), and Remark 22 (`card_sumAvoidingTriple_index_two_ge`, the $(2\sqrt{2})^N$ witness when $G$ has an index-$2$ subgroup).
- **Statement Repairs**: Five statement discrepancies in `arXiv:2012.13433v1` (exact vs. lower-bound densities in the intermediate $L^q$ convolution bound of Theorem 4, the $-1$ ceiling term in Theorem 8 when $\sqrt{\varepsilon} p < 1/2$, the $3\delta$ boundary width in Lemma 11, parameter/exceptional-set/cardinality adjustments in Propositions 13 & 14, and maximum-cardinality vs. inclusion-maximal proper subgroups in Theorem 19) are documented with compiling Lean counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Structure

| Module | Source Section(s) | Main Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2012_13433/Defs.lean` | Sections 1.2, 2, 4 | `IsSumAvoidingTriple`, `sumAvoidingTripleCount`, empty/singleton triple counts, `popularSumset`, Bohr set volume bound (`card_bohrFinset_ge_div_two_pi_pow`) & covering (`exists_bohrFinset_cover`), discrete Fourier identities, binomial tail bound |
| `Papers/arxiv_2012_13433/AlmostPeriodicity.lean` | Section 2 (Theorem 4) | Empirical Fourier $L^q$-almost-periodicity with genuine absolute constants (`exists_bohrFinset_cls_almostPeriod`, `exists_bohrFinset_rpow_norm_addConvolution_sub_le`), loose-density counterexample (`not_exists_abs_const_rpow_norm_addConvolution_sub_le_of_le`), and convolution $L^q$ reduction |
| `Papers/arxiv_2012_13433/GreenAlmostPeriodicity.lean` | Section 2 (Theorem 3) | Green's Bohr-set almost-periodicity in $\mathbb{Z}/p\mathbb{Z}$ (`exists_bohrFinset_card_add_inter_ge`) via empirical Fourier $L^{2m}$ approximation |
| `Papers/arxiv_2012_13433/FirstAsymptotic.lean` | Sections 2–3 (Eq. (6), Theorem 6) | Cauchy–Davenport & Kneser sum-avoiding bounds (`cauchy_davenport_sum_avoiding`, `kneser_stabilizer_bound`), small-set tail bound (`card_sumAvoidingTriple_min_le_div_sixteen_le`), subgroup-index count (`card_addSubgroup_index_le_bound`) |
| `Papers/arxiv_2012_13433/FirstAsymptoticBounds.lean` | Sections 2–3 (Theorems 5, 7) | First asymptotic $3 \cdot 4^N + O((4 - c_*)^N)$ in general finite abelian groups (`exists_const_sumAvoidingTripleCount_sub_le`) and prime cyclic groups (`exists_const_sumAvoidingTripleCount_zmod_prime_sub_le`) |
| `Papers/arxiv_2012_13433/PollardGeneral.lean` | Sections 4–5 (Theorems 8, 19, Remark 20) | Pollard's popular-sumset bound in $\mathbb{Z}/p\mathbb{Z}$, Green–Ruzsa popular-sumset bound in general finite abelian groups, Remark 20 triple bound, and compiling counterexamples for Theorems 8 and 19 |
| `Papers/arxiv_2012_13433/StructuralCovering.lean` | Section 4 (Lemma 9, Theorem 10, Lemma 11, Remark 12, Propositions 13–14) | Robust popular difference lemma, Chang's spectrum-dimension theorem, Semchankau level-set decomposition + `ZMod 3` counterexample, and Bohr-union covering of sumset complements + `ZMod 5` counterexamples |
| `Papers/arxiv_2012_13433/ChernoffShift.lean` | Section 4 (Theorem 15, Eq. (24)) | Chernoff's inequality (`chernoff_abs_sum_sub_mean_ge_le`) and cyclic-coset matching bound $\sum_{C \subseteq G} 2^{|G| - |C \cup (b + C)|} \le (29/10)^{|G|}$ |
| `Papers/arxiv_2012_13433/RefinedAsymptotic.lean` | Sections 4–5 (Theorems 16, 21, Remark 22) | Refined second-order asymptotic $3 \cdot 4^N + 3N \cdot 3^N + O((3 - c_*)^N)$ in general finite abelian groups and $\mathbb{Z}/p\mathbb{Z}$, plus the $(2\sqrt{2})^N$ index-$2$ witness |
| `Papers/arxiv_2012_13433/HypergraphIndSets.lean` | Section 1.1 (Conjecture 1, Theorem 2) | `CohenPerkinsSarantisTetaliConjecture`, `modHypergraph`, Theorem 2 asymptotics for $i(H^{\mathrm{mod}}_d)$, disjoint-union log-density bounds, and refutation of unperturbed Conjecture 1 at $k = d = 3$ |
| `Papers/arxiv_2012_13433.lean` | All sections | Root module re-exporting all formalization submodules |
