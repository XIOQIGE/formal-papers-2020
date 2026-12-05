# Formalization of arXiv:2001.07397: *On open well-filtered spaces*

Formalization of Chong Shen, Xiaoyong Xi, Xiaoquan Xu, and Dongsheng Zhao, *"On open well-filtered spaces"* (arXiv:2001.07397v3, *Logical Methods in Computer Science* 16(4), 2020) from `On_Open_well-filtered_spaces_v3_.tex` (and `jhonstone.pdf`).

## Formalization Notes

Source files consulted: `On_Open_well-filtered_spaces_v3_.tex` and `jhonstone.pdf`.

Two differences from the literal statements in the source LaTeX were discovered and handled.

---

### Note 1: Missing nonemptiness hypothesis (`\setminus \{\emptyset\}`) in Propositions 4.5 and 4.6

1. **Exact source location**:
   `On_Open_well-filtered_spaces_v3_.tex`, Section 4:
   - Proposition 4.5 (lines 363–365): *"Let $X$ be an open well-filtered space. Then for any $\{U_i : i \in I\} \subseteq_{flt} \mathcal O(X)$, $\bigcap_{i \in I} U_i$ is a nonempty compact saturated set."*
   - Proposition 4.6 (lines 367–369): *"Let $X$ be an open $\omega$-well-filtered space. Then for any $\{U_n : n < \omega\} \subseteq_{flt} \mathcal O(X)$, $\bigcap_{n < \omega} U_n$ is a nonempty compact saturated set."*

2. **Counterexample and mathematical explanation**:
   Unlike Section 3's Propositions 3.4 (line 233) and 3.5 (line 246), which explicitly quantify over $\mathcal S(X) \setminus \{\emptyset\}$, Propositions 4.5 and 4.6 omit `\setminus \{\emptyset\}` from $\mathcal O(X)$. Because $\emptyset \in \mathcal O(X)$ satisfies $\emptyset \ll \emptyset$, the singleton family $\mathcal U = \{\emptyset\}$ (and the constant sequence $U_n = \emptyset$ for $n < \omega$) is $\ll$-filtered in $\mathcal O(X)$ on **every** topological space, including Sierpiński space `Prop` (`T0Space Prop`, `QuasiSober Prop`, `IsOpenWellFilteredSpace Prop`, `IsOpenOmegaWellFilteredSpace Prop`). Its intersection is $\emptyset$, contradicting the asserted nonemptiness of the intersection.

3. **Compiling Lean disproofs** (`Papers/arxiv_2001_07397/WellFilteredHierarchy.lean`):
   - `Papers.arxiv_2001_07397.TopologicalSpace.prop45_p1_witness_prop` exhibits `T0Space Prop`, `IsOpenWellFilteredSpace Prop`, `IsRelCompactFilteredFamily {(∅ : Set Prop)}`, `∀ U ∈ {(∅ : Set Prop)}, IsOpen U`, and `⋂₀ {(∅ : Set Prop)} = ∅`.
   - `Papers.arxiv_2001_07397.TopologicalSpace.prop45_p1_disproof` and `Papers.arxiv_2001_07397.TopologicalSpace.prop45_p1_disproof_indexed` prove the negation of the literal set-family and indexed-family statements of Proposition 4.5 on $T_0$ open well-filtered spaces.
   - `Papers.arxiv_2001_07397.TopologicalSpace.prop46_p2_witness_prop` and `Papers.arxiv_2001_07397.TopologicalSpace.prop46_p2_disproof` prove the negation of the literal statement of Proposition 4.6 on $T_0$ open $\omega$-well-filtered spaces.

4. **Sharp amended theorems**:
   - **Guardless compactness** (matching the actual usage in the paper's proof of Theorem 4.9):
     `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p1_compactSaturated`, `repaired_p1_compactSaturated_sInter`, `repaired_p2_compactSaturated`, and `repaired_p2_compactSaturated_sInter` prove `IsCompactSaturated` of the intersection without any nonemptiness hypothesis (`PaperLib/Topology/DomainTopology/OpenWellFiltered.lean` and `Papers/arxiv_2001_07397/WellFilteredHierarchy.lean`).
   - **Nonempty compact saturated intersection** (restoring `\setminus \{\emptyset\}` as in Propositions 3.4 and 3.5):
     `repaired_p1_nonempty_compactSaturated`, `repaired_p1_nonempty_compactSaturated_sInter`, `repaired_p2_nonempty_compactSaturated`, and `repaired_p2_nonempty_compactSaturated_sInter`.

---

### Note 2: Non-transitive prose relation in clause `(iii)` of Example 4.13

1. **Exact source location**:
   `On_Open_well-filtered_spaces_v3_.tex`, Section 4, Example 4.13 (lines 437–442, specifically clause `(iii)` on line 441), contrasted with Figure 1 (`jhonstone.pdf`, included on line 445).

2. **Counterexample and mathematical explanation**:
   On $P = \mathbb J \cup \mathbb N$ with $\mathbb J = \mathbb N \times (\mathbb N \cup \{\omega\})$ and $\mathbb N = \{1, 2, 3, \dots\}$, the prose defines $x \le y$ by:
   - `(i)` $x, y \in \mathbb N$ and $x \le y$ in $\mathbb N$;
   - `(ii)` $x, y \in \mathbb J$ and $x \le y$ in $\mathbb J$;
   - `(iii)` $x \in \mathbb N$, $y \in \mathbb J$, and $y = (x, \omega)$.

   Taking $x = 1 \in \mathbb N$, $y = 2 \in \mathbb N$, and $z = (2, \omega) \in \mathbb J$, clauses `(i)` and `(iii)` give $1 \le 2$ and $2 \le (2, \omega)$, whereas neither `(i)`, `(ii)`, nor `(iii)` holds for $(1, (2, \omega))$ because $(2, \omega) \neq (1, \omega)$. Thus the literal prose relation fails transitivity and does not define a poset. Moreover, Figure 1 (`jhonstone.pdf`) explicitly draws the vertical chain $1 \le 2 \le 3 \le \cdots$ beneath the cross-edges $1\text{---}(1, \omega)$, $2\text{---}(2, \omega)$, $3\text{---}(3, \omega)$, confirming that the intended poset order is the transitive closure replacing clause `(iii)` with $x \in \mathbb N$, $y = (n, \omega) \in \mathbb J$, and $x \le n$. This stronger inequality $k \le (n, \omega)$ for $k \le n$ is also relied upon in `(c1)` Case 2 (line 461: finding an upper bound of $k \in \mathbb N$ and $(m, n) \in \mathbb J$ must produce $(n_0, \omega)$ with $n_0 \ge \max(k, n)$) and in verifying that upper sets of column elements are closed under Scott-open saturation.

3. **Compiling Lean disproof** (`Papers/arxiv_2001_07397/JohnstonePoset.lean`):
   - `Papers.arxiv_2001_07397.Order.literalJohnstoneRel` formalizes the exact literal prose clauses `(i)`–`(iii)`.
   - `Papers.arxiv_2001_07397.Order.not_isTrans_literalJohnstoneRel` proves `¬ IsTrans ModifiedJohnstonePoset literalJohnstoneRel` using the counterexample `.ofNat 1`, `.ofNat 2`, `.ofJ ⟨2, ⊤⟩`.

4. **Sharp amended definition and theorems** (`Papers/arxiv_2001_07397/JohnstonePoset.lean` & `JohnstoneExample.lean`):
   - `Papers.arxiv_2001_07397.Order.instPartialOrderModifiedJohnstonePoset` defines the transitive closure on `ModifiedJohnstonePoset` (`ofNat m ≤ ofJ y ↔ y.snd = ⊤ ∧ m ≤ y.fst`) and establishes a genuine `PartialOrder`.
   - Using this transitive-closure poset, every subsequent claim `(c1)`–`(c4)`, open well-filteredness, failure of $\omega$-well-filteredness, failure of the $d$-space property, and Conclusions 1–2 hold unconditionally.

## Source & Attribution

- **Title**: *On open well-filtered spaces*
- **Author(s)**: Chong Shen, Xiaoyong Xi, Xiaoquan Xu, Dongsheng Zhao
- **Copyright**: Copyright © 2020 Chong Shen, Xiaoyong Xi, Xiaoquan Xu, Dongsheng Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.07397v3 (`arXiv:2001.07397v3`); DOI: https://doi.org/10.23638/LMCS-16(4:18)2020; Logical Methods in Computer Science, Volume 16, Issue 4 (December 18, 2020) lmcs:6041
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Shared Domain Topology Modules (`PaperLib/Topology/DomainTopology/`)

Reusable non-Hausdorff and domain-theoretic topology infrastructure in `PaperLib`:

- `PaperLib/Topology/DomainTopology/RelCompact.lean`:
  - `TopologicalSpace.RelCompact` ($A \ll B$), `TopologicalSpace.Opens.wayBelow_iff_relCompact`
  - `TopologicalSpace.IsRelCompactFilteredFamily`, `TopologicalSpace.IsRelCompactChain`
  - Countable chain extraction (`TopologicalSpace.IsFilteredFamily.exists_antitone_sInter_eq`, `TopologicalSpace.IsRelCompactFilteredFamily.exists_isRelCompactChain_sInter_eq`)
  - Zorn $\ll$-Rudin lemma (`TopologicalSpace.exists_minimalHitCloseds_subset_of_isRelCompactFilteredFamily`, `TopologicalSpace.exists_minimal_isIrreducible_hitCloseds_of_isRelCompactFilteredFamily`)
- `PaperLib/Topology/DomainTopology/OpenWellFiltered.lean`:
  - Typeclasses `IsOmegaWellFilteredSpace`, `IsSaturatedWellFilteredSpace`, `IsSaturatedOmegaWellFilteredSpace`, `IsOpenWellFilteredSpace`, `IsOpenOmegaWellFilteredSpace` with `iff`, `iff_range`, `iff_antitone`, and `iff_isRelCompactChain` APIs
  - Guardless and memberwise-nonempty compact saturated intersection theorems (`isCompactSaturated_sInter`, `nonempty_and_isCompactSaturated_sInter`, `_iInter`)
  - Shen–Xi–Xu–Zhao equivalences (`isSaturatedOmegaWellFilteredSpace_iff_isOmegaWellFilteredSpace`, `isSaturatedWellFilteredSpace_iff_isWellFilteredSpace`)
  - Sobriety of core-compact (open) well-filtered spaces, local compactness of core-compact open $\omega$-well-filtered spaces, core-compact $\iff$ locally compact on well-filtered spaces, and Kou's countable directed join theorems

### Paper Formalization Modules (`Papers/arxiv_2001_07397/`)

- `Papers/arxiv_2001_07397/JohnstonePoset.lean`: Johnstone's dcpo `Papers.arxiv_2001_07397.Order.JohnstoneDcpo`, the modified Johnstone poset `Papers.arxiv_2001_07397.Order.ModifiedJohnstonePoset`, Note 2 transitivity disproof (`not_isTrans_literalJohnstoneRel`), transitive-closure `PartialOrder`, $T_0$ Scott space, failure of directed completeness and `IsDSpace`, and `(c1)`–`(c3)` plus tail downsets for `(c4)`.
- `Papers/arxiv_2001_07397/WellFilteredHierarchy.lean`: Formalization of Sections 2–4 (excluding Example 4.13), including Note 1 disproofs and amended formulations for Propositions 4.5 and 4.6, Kou's Proposition 4.12 with `[T0Space X]` uniqueness, and intended-domain joint non-vacuity on Sierpiński space `Prop` and uncountable `CocountableSetNat`.
- `Papers/arxiv_2001_07397/JohnstoneExample.lean`: Clause `(c4)`, open well-filteredness and non-$\omega$-well-filteredness of `Topology.WithScott Papers.arxiv_2001_07397.Order.ModifiedJohnstonePoset`, positive `IsDSpace` witness on `Topology.WithScott Papers.arxiv_2001_07397.Order.JohnstoneDcpo`, Conclusions 1–2, and the full 10-arrow implication and strictness summary of Figure 2.

## Generality Note on $T_0$ Separation

Although the source paper adopts a blanket $T_0$ assumption across Sections 2–4, theorems whose hypotheses and conclusions hold for arbitrary topological spaces omit `[T0Space X]`, whereas results that genuinely require $T_0$ separation (`remark1_part1_sierpinski`, unique generic points in Theorem 4.7 and Corollary 4.8, unique suprema in Proposition 4.12, `t0Space_withScott_modifiedJohnstonePoset`, and the existential separation witnesses) include `T0Space` explicitly.

## Source Correspondence Summary

| Source item (`On_Open_well-filtered_spaces_v3_.tex`) | Primary Lean declaration(s) |
|:--- |:--- |
| Sec. 2 saturated $\leftrightarrow$ open intersection | `Papers.arxiv_2001_07397.TopologicalSpace.saturated_iff_eq_sInter_isOpen` |
| Remark 2.1(1)–(3) | `remark1_part1_sierpinski`, `relCompact_iUnion_iff_of_isOpen`, `relCompact_iff_subset_of_compactSaturated`, `relCompactFiltered_iff_filtered_of_compactSaturated` |
| Sober $\implies$ well-filtered | `Papers.arxiv_2001_07397.TopologicalSpace.sober_imp_isWellFiltered` |
| Def. 2.2 ($\omega$-well-filtered), Prop. 2.3 | `isOmegaWellFiltered_iff_indexed`, `prop_chain_antitone_wf` |
| Lemma 2.4 | `Papers.arxiv_2001_07397.TopologicalSpace.lem_llrudin_minimal_irreducible` |
| Sec. 3 Defs. 3.1–3.2 (saturated ($\omega$-)WF), Prop. 3.3 | `isSaturatedWellFiltered_iff_indexed`, `isSaturatedOmegaWellFiltered_iff_indexed`, `prop_sec3_relCompactChain_iff` |
| Propositions 3.4, 3.5 | `prop_comp_nonempty_compactSaturated`, `prop_chaincomp_nonempty_compactSaturated` |
| Theorems 3.6, 3.7 | `thm_th1_saturatedOmegaWF_iff_omegaWF`, `thm_th2_saturatedWF_iff_wellFiltered` |
| Sec. 4 Defs. 4.1, 4.3 (open ($\omega$-)WF), Rem. 4.2, Prop. 4.4 | `isOpenWellFiltered_iff_indexed`, `rem_wfiswfo_wellFiltered_imp_openWF`, `isOpenOmegaWellFiltered_iff_indexed`, `prop_sec4_relCompactChain_iff` |
| Propositions 4.5, 4.6 (Note 1) | `prop45_p1_disproof`, `prop46_p2_disproof`, `repaired_p1_compactSaturated`, `repaired_p1_nonempty_compactSaturated`, `repaired_p2_compactSaturated`, `repaired_p2_nonempty_compactSaturated` |
| Theorem 4.7 & Corollary 4.8 | `thm_th_quasiSober_of_coreCompact_openWF`, `thm_th_unique_genericPoint_of_coreCompact_openWF`, `cor_th_quasiSober_of_coreCompact_wellFiltered`, `cor_th_unique_genericPoint_of_coreCompact_wellFiltered` |
| Theorem 4.9 & Corollary 4.11 | `thm_th3_locallyCompact_of_coreCompact_openOmegaWF`, `cor_c1_coreCompact_iff_locallyCompact_of_wellFiltered` |
| Proposition 4.12 | `prop_pro_kou_lub_specialization`, `prop_pro_kou_unique_lub_specialization` |
| Example 4.13 (Note 2, `(c1)`–`(c4)`, conclusions) | `Papers.arxiv_2001_07397.Order.ModifiedJohnstonePoset`, `not_isTrans_literalJohnstoneRel`, `(c1)`–`(c3)` in `JohnstonePoset.lean`; `relCompact_withScott_modifiedJohnstonePoset_iff_eq_empty`, `isOpenWellFilteredSpace_withScott_modifiedJohnstonePoset`, `not_isOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset` in `JohnstoneExample.lean` |
| Conclusions 1 & 2 | `Papers.arxiv_2001_07397.TopologicalSpace.conclusion1_openWellFiltered_not_dSpace`, `conclusion2_openWellFiltered_not_omegaWellFiltered` |
| Figure 2 | `Papers.arxiv_2001_07397.TopologicalSpace.figure2_implications`, `figure2_sober_unique_genericPoint`, `figure2_strictness_separations` |
