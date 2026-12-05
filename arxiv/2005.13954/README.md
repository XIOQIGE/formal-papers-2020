# Adding an Abstraction Barrier to ZF Set Theory (`arXiv:2005.13954`)

This package formalizes Ciarán Dunne, J. B. Wells, and Fairouz Kamareddine, *Adding an Abstraction
Barrier to ZF Set Theory* (`arXiv:2005.13954`) in Lean 4 (`v4.36.0`) under `namespace
Papers.arxiv_2005_13954`. All definitions, lemmas, and theorems in the compiled source are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

Rather than working only in a single fixed universe, the cumulative hierarchy $W_\alpha$, its
transfinite recursion, the interpretation of `ZFP` in `ZF`, and Theorem 4.10 are formalized inside
an **arbitrary** first-order model $M \models \mathrm{ZF}$ using Mathlib's `FirstOrder.Language`
and `Cslib.Logic.FO.Interpretation` (`CslibFrontier.Logics.FirstOrder.Interpretation`), yielding
the full relative consistency theorem `ZF.IsSatisfiable → ZFP.IsSatisfiable` alongside a concrete
instantiation on Mathlib's `ZFSet.{u}`.

## Source & Attribution

- **Title**: *Adding an Abstraction Barrier to ZF Set Theory*
- **Author(s)**: Ciarán Dunne, J. B. Wells, Fairouz Kamareddine
- **Copyright**: Copyright © 2020 Ciarán Dunne, J. B. Wells, Fairouz Kamareddine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.13954 (`arXiv:2005.13954`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2005_13954/Syntax.lean` | Languages `L_ZF`, `L_ZFP`; Section 2.1 definite-description syntax (`DescTerm`, `DescFormula`), `⊥`-semantics, syntactic elimination (`elimFormula`, `elimSentence`), soundness (`realize_elimFormula`), and Section 2.2/2.3/3.1 abbreviations. |
| `Papers/arxiv_2005_13954/ZF.lean` | Definition 2.1 (`ZF`), Lemma 2.2 (Empty Set, Pairing, Specification), Section 2.3 Kuratowski pair properties and accidental membership/equality theorems, and $k$-parameter Replacement / Specification in any $M \models \mathrm{ZF}$. |
| `Papers/arxiv_2005_13954/ZFP.lean` | Definition 3.1 (`ZFP`: axioms **S1–S6** and **P1–P5**), derived set/pair API, Lemma 3.2 (`set_pair`, `spec`, `cart_prod`), and empty Cartesian product definite-description witnesses. |
| `Papers/arxiv_2005_13954/Hierarchy.lean` | Ordinals and $\omega$ inside any $M \models \mathrm{ZF}$; transfinite recursion for $W_\alpha$; Definitions 4.1, 4.2, 4.5; Lemmas 4.3, 4.4, 4.6; minimal $W$-rank `zfIsWRank`. |
| `Papers/arxiv_2005_13954/Interpretation.lean` | `zfpInterpretation : Cslib.Logic.FO.Interpretation L_ZF L_ZFP Unit`, Definition 4.7 (`translateTerm`, `translateFormula`), Lemmas 4.8, 4.9, 4.11, Theorem 4.10 (all 11 axioms), and `zfp_isSatisfiable_of_zf_isSatisfiable`. |
| `Papers/arxiv_2005_13954/ModelZFSet.lean` | `ZFSet.{u} ⊨ ZF`, `zfpInterpretation.Model ZFSet.{u} ⊨ ZFP`, unconditional satisfiability (`zf_isSatisfiable`, `zfp_isSatisfiable`), and concrete abstraction-barrier witnesses in `zfpInterpretation.Model ZFSet.{0}`. |
| `Papers/arxiv_2005_13954.lean` | Root export module re-exporting all six submodules. |

## Paper-to-Lean Correspondence

Every numbered definition, lemma, theorem, and displayed claim from the compiled source
`main.tex` (`arXiv:2005.13954`) is formalized inside
`namespace Papers.arxiv_2005_13954`:

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2.1 (L618–672): FOL with equality & definite descriptions (`ι x : φ`), elimination | `DescTerm`, `DescFormula`, `evalTerm`, `DescFormula.Realize`, `elimFormula`, `elimSentence`, `realize_elimFormula`, `models_elimSentence` (`Syntax.lean`) |
| Definition 2.1 (L722–748): Axioms of `ZF` (Extensionality, Union, Power Set, Infinity, 2-parameter Replacement, Foundation) | `zfExtensionalityDesc`, `zfUnionDesc`, `zfPowerSetDesc`, `zfInfinityDesc`, `zfReplacementDesc`, `zfFoundationDesc`, `ZF` (`ZF.lean`) |
| Lemma 2.2 (L786–798): Derived ZF theorems (Empty Set, Pairing, Specification) | `zf_empty_exists`, `zf_pairing`, `zf_specification`, `zf_models_emptySet`, `zf_models_pairing`, `zf_models_specification` (`ZF.lean`) |
| Section 2.3 (L450–455, L806–862): Kuratowski pairs, projections, accidental theorems, Cartesian product | `zfKPair`, `zfKPair_inj`, `zfKPair_proj_iff`, `zfKPair_accidental_mem`, `zfKPair_accidental_eq`, `zfProd_eq_nested_sUnion` (`ZF.lean`) |
| Definition 3.1 (L951–1012): Axioms of `ZFP` (**S1–S6**, **P1–P5**) | `zfpS1ExtensionalityDesc`–`zfpS6FoundationDesc`, `zfpP1PairEmptyDesc`–`zfpP5PairExtDesc`, `ZFP` (`ZFP.lean`) |
| Lemma 3.2 (`lem:zfp-derived-properties`, L1014–1035): Derived ZFP properties (`set_pair`, `spec`, `cart_prod`) | `zfp_set_pair`, `zfp_specification`, `zfp_cart_prod`, `zfp_models_set_pair`, `zfp_models_specification`, `zfp_models_cart_prod` (`ZFP.lean`) |
| Definition 4.1 (L1298–1309): Cumulative hierarchy $W_\alpha$ by transfinite recursion | `zfW`, `zfW_zero`, `zfW_succ`, `zfW_limit` (`Hierarchy.lean`) |
| Definition 4.2 (L1333–1335): Domain predicate $\mathcal{H}(x) := \exists \alpha, \mathrm{Ord}(\alpha) \wedge x \in W_\alpha$ | `isInWF`, `zfInW`, `realize_isInWF` (`Hierarchy.lean`) |
| Lemma 4.3 (`thm:zset-or-zpair`, L1343–1352): Elements of $W_\alpha$ are tagged sets or tagged pairs from an earlier tier | `zset_or_zpair` (`Hierarchy.lean`) |
| Lemma 4.4 (`lem:W-subset`, L1361–1370): Monotonicity $\alpha \le \beta \Rightarrow W_\alpha \subseteq W_\beta$ | `W_subset_of_le` (`Hierarchy.lean`) |
| Definition 4.5 (`zf_rel`, L1381–1392): Interpreted relations $\widehat{\in}$, $\widehat{\pi}_1$, $\widehat{\pi}_2$ | `zinF`, `zplF`, `zprF`, `zin`, `zpl`, `zpr`, `realize_zinF`, `realize_zplF`, `realize_zprF` (`Hierarchy.lean`) |
| Lemma 4.6 (`prev_tier_rel`, L1399–1408): Related elements lie in a strictly earlier tier $W_\beta$ | `prev_tier_rel`, `zfInW_of_rel` (`Hierarchy.lean`) |
| Definition 4.7 (`def:translation`, L1415–1437): Recursive translation $\varphi \mapsto \varphi^*$ | `zfpInterpretation`, `translateTerm`, `translateFormula`, `evalTerm_translateTerm`, `realize_translateFormula`, `models_onSentence_iff_translateFormula` (`Interpretation.lean`) |
| Lemma 4.8 (`lem:translation-existential`, L1439–1447): $(\exists x : \varphi)^* \leftrightarrow (\exists x : \mathcal{H}(x) \wedge \varphi^*)$ | `translation_existential` (`Interpretation.lean`) |
| Lemma 4.9 (`lem:u_set`, L1465–1472): Characterization of $\mathrm{Pair}(x)^*$ and $\mathrm{Set}(x)^*$ on $\mathcal{H}$ | `u_set_pair`, `u_set_set`, `zfpIsPair_model_iff`, `zfpIsSet_model_iff` (`Interpretation.lean`) |
| Theorem 4.10 (L1476–1478): Every ZFP axiom translates to a theorem of ZF; relative consistency | `translation_zfpS1_extensionality`–`translation_zfpS6_foundation`, `translation_zfpP1_pairEmpty`–`translation_zfpP5_pairExt`, `model_zfp_of_model_zf`, `zfp_axioms_translation_holds`, `zfp_isSatisfiable_of_zf_isSatisfiable` (`Interpretation.lean`) |
| Lemma 4.11 (L1486–1555): Translation of ZFP Power Set (**S3**) via $y = \langle 0, \{0\} \times \mathcal{P}(x') \rangle \in W_{\alpha^{++}}$ | `translation_zfpS3_powerSet` (`Interpretation.lean`) |
| Concrete model & abstraction-barrier witnesses | `zfset_models_zf`, `model_zfp_zfSet`, `zf_isSatisfiable`, `zfp_isSatisfiable`, `zfp_concrete_abstraction_barrier_witness`, `zfSet_kuratowski_leakage_witness` (`ModelZFSet.lean`) |

## Formalization Notes

1. **Empty Cartesian product definite description (`main.tex:938–940`, `arXiv:2005.13954`)**:
   In Section 3.1 (`main.tex:938–940`), the abbreviation for the ZFP Cartesian product $A \times B$
   is displayed using an unrestricted definite description $\iota x : \forall p : p \in x \leftrightarrow \dots$,
   whereas the preceding set-valued descriptions ($\emptyset$, $\bigcup X$, $\mathcal{P}(X)$,
   $\{b \in X \mid \varphi\}$) use the set-restricted binder $\iota_{\mathsf{Set}} x$. When $A$ or
   $B$ is empty, both the empty set $\emptyset$ and every ordered pair (such as $(\emptyset, \emptyset)$,
   which is also memberless by **P1**) satisfy the body $\forall p : p \in x \leftrightarrow \bot$,
   so the unrestricted description fails uniqueness and evaluates to undefined ($\bot$) in every
   model $N \models \mathrm{ZFP}$ (including the concrete model
   `zfpInterpretation.Model ZFSet.{0}` witnessed by `zfp_concrete_abstraction_barrier_witness`).
   This is proved under standard Lean axioms in
   `Papers.arxiv_2005_13954.zfpCartProdRawTerm_empty_undefined` (`ZFP.lean`), while replacing
   $\iota x$ by $\iota_{\mathsf{Set}} x$ (`zfpCartProdSetTerm`) restores uniqueness and yields
   $\emptyset \times \emptyset = \emptyset$ (`Papers.arxiv_2005_13954.zfpCartProdSetTerm_empty_eq`).
   Lemma 3.2(3) (`cart_prod`, `main.tex:1029–1034`) already uses the set-restricted existential
   $\exists_{\mathsf{Set}} z$ and holds verbatim as stated (`zfp_models_cart_prod`).
