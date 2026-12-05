# Dirichlet Polynomials form a Topos (`arXiv:2003.04827`)

Lean 4 formalization of David I. Spivak and David Jaz Myers, *Dirichlet Polynomials form a Topos* (`arXiv:2003.04827`). Every compiled definition, lemma, proposition, theorem, corollary, remark, and example in `DirBndPolyShv.tex` is formalized in `namespace Papers.arxiv_2003_04827` over `FintypeCat.{u}` (with supporting topos equivalence invariance and arrow-category topos theory in `PaperLib.CategoryTheory.Logic.ToposEquivalence`), proved solely under standard Lean axioms.

## Source & Attribution

- **Title**: *Dirichlet Polynomials form a Topos*
- **Author(s)**: David I. Spivak, David Jaz Myers
- **Copyright**: Copyright © 2020 David I. Spivak, David Jaz Myers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.04827 (`arXiv:2003.04827`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `PaperLib.CategoryTheory.Logic.ToposEquivalence`: Equivalence invariance of subobject classifiers and elementary topoi (`Subobject.Classifier.pullbackOfEquivalence`, `HasSubobjectClassifier.ofEquivalence`, `IsElementaryTopos.ofEquivalence`), the canonical equivalence `Arrow C ≌ (Fin 2 ⥤ C)`, and elementary topos instances for `Arrow C`, `Arrow FintypeCat.{u}`, and `Arrow (Type u)`.
- `Papers/arxiv_2003_04827.lean`: Top-level re-export umbrella for the paper package.
- `Papers/arxiv_2003_04827/Defs.lean`: Canonical finite sets (`finZero`, `finOne`, `finCard`), representables (`polyRepr`, `dirRepr`), sums (`polySum`, `dirSum`), `IsPolynomialFunctor`, `IsDirichletFunctor`, `PolyCat`, `DirCat`, `FinBundle`, `BunCat`, `ContCat`, and cartesian subcategories `PolyCartCat`, `DirCartCat`, `BunCartCat`, `ContCartCat`.
- `Papers/arxiv_2003_04827/MapsAndExamples.lean`: Chapter 2 evaluations (`y^3(2) ≅ 8`, `3^y(2) ≅ 9`, `0^y ≇ 0`, Example 2.1), morphism counting formulas (Lemma 3.2), Example 3.3 (`9, 0, 1, 8`), and categorical coproducts, products, initial, and terminal objects in `PolyCat` and `DirCat` (Remark 3.4).
- `Papers/arxiv_2003_04827/AdjointsAndTransform.lean`: Adjoint quadruple for `PolyCat`, adjoint 5-tuple for `DirCat`, full faithfulness of all five functors out of `FintypeCat`, general evaluation left adjoints, copower/power two-variable adjunctions, mate-equivalent natural transformations (`π_D = D(0!)`, `n·0^y → n`, `n → n^y`), global sections `Γ ⊣ y^-`, monad units and fiber-product decompositions, Dirichlet transform on isomorphism classes, Proposition 4.2, and Example 4.3.
- `Papers/arxiv_2003_04827/MonoidalClosed.lean`: Composition of polynomial functors, Dirichlet tensor product `⊗` (symmetric monoidal structure and distributivity over `+`), Dirichlet internal hom `[A, Q]` and `(- ⊗ A) ⊣ [A, -]` (with `[n·y, y] ≅ y^n`, `[y^n, y] ≅ n·y`, and recovery of Lemma 3.2), cartesian closed structure `Q^A` and `(- × A) ⊣ (-)^A`, and strong monoidality of the Dirichlet transform (Remark 4.1).
- `Papers/arxiv_2003_04827/BundleEquivalences.lean`: `Bun ≌ Arrow FintypeCat`, pullback characterization of cartesian bundle morphisms, and `Bun_cart ≌ Cont_cart` (Remark 4.5); `Poly ≌ Cont`, `Dir ≌ Bun`, `Dir ≌ Arrow FintypeCat`, cartesian natural transformation characterizations, and `Poly_cart ≌ Dir_cart` (Theorem 4.6); elementary topos structure of `Dir` (Corollary 4.7); pullbacks in `Dir`, `Cont`, and `Poly`, and `IsElementaryTopos (Arrow (Type u))`.
- `Papers/arxiv_2003_04827/LimitCharacterizations.lean`: Equivalence of Dirichlet polynomials with functors preserving connected limits / wide pullbacks / finite wide pullbacks (Theorem 1.2 and Theorem 4.8), equivalence of polynomial functors with functors preserving connected limits / wide pullbacks / pullbacks (Theorem 1.1, Kock 2012), plus concrete non-vacuity and negative sharpness witnesses.

## Mapping to the Paper

| Paper item (`DirBndPolyShv.tex`) | Lean declaration(s) in `Papers.arxiv_2003_04827` |
| --- | --- |
| Theorem 1.1 (`thm.poly_equiv`, Kock 2012) | `polynomial_tfae`, `isPolynomialFunctor_iff_preserves_connected_limits`, `isPolynomialFunctor_iff_preserves_wide_pullbacks`, `isPolynomialFunctor_iff_preserves_pullbacks` |
| Theorem 1.2 & Theorem 4.8 (`thm.dir_equiv`) | `dirichlet_tfae`, `isDirichletFunctor_iff_preserves_connected_limits`, `isDirichletFunctor_iff_preserves_wide_pullbacks`, `isDirichletFunctor_iff_preserves_finite_wide_pullbacks`, `isDirichletFunctor_iff_sends_connected_colimits_to_limits` |
| Ch. 2 evaluations & Example 2.1 | `polyRepr_three_two_card`, `dirRepr_three_two_card`, `zeroPowYon_eval_zero_card`, `zeroPowYon_eval_nonempty_isEmpty`, `zeroPowYon_not_iso_zero`, `example21Dir_zeroContent_card`, `example21Dir_eval_card` |
| Definition 2.2 (`def.poly_dir_obs`) | `IsPolynomialFunctor`, `IsDirichletFunctor`, `polySum`, `dirSum` |
| Definition 3.1 (`def.poly_dir`) | `PolyCat`, `DirCat` |
| Lemma 3.2 (`lemma.count_maps`) | `poly_hom_equiv_pi`, `dir_hom_equiv_pi`, `poly_hom_equiv_pi_of_iso`, `dir_hom_equiv_pi_of_iso` |
| Example 3.3 | `example33_poly_PQ_card`, `example33_poly_QP_card`, `example33_dir_DE_card`, `example33_dir_ED_card` |
| Remark 3.4 (`rem.products_coproducts`) | `PolyCat.isInitialZero`, `PolyCat.isTerminalOne`, `PolyCat.polyAddIsColimit`, `PolyCat.polyMulIsLimit`, `DirCat.isInitialZero`, `DirCat.isTerminalOne`, `DirCat.dirAddIsColimit`, `DirCat.dirMulIsLimit` |
| Ch. 3 Adjoint quadruple & 5-tuple (`eqn.adjoints_galore`) | `polyLinearAdjEvalOne`, `polyEvalOneAdjConst`, `polyConstAdjEvalZero`, `dirZeroPowAdjEvalZero`, `dirEvalZeroAdjConst`, `dirConstAdjEvalOne`, `dirEvalOneAdjRepr`, `*_fullyFaithful` |
| Ch. 3 General evaluation & two-variable adjunctions | `polyLeftEvalAdjEval`, `dirLeftEvalAdjEval`, `polyCopowerAdjPower`, `polyCopowerAdjHom`, `dirCopowerAdjPower`, `dirCopowerAdjHom` |
| Ch. 3 Mate-equivalent transformations (`eqn.obtain_pi`) | `dirPiNatTrans`, `dirZeroPowToConstNatTrans`, `dirConstToReprNatTrans`, `conjugateEquiv_dirZeroPowToConst`, `conjugateEquiv_dirPi_eq_dirConstToRepr` |
| Ch. 3 Composition, Dirichlet `⊗` & `[A, Q]`, Cartesian `Q^A` | `polyComp`, `polyTensor`, `polyTensorAdjDirHom`, `polyDirHom_linear_yon`, `polyDirHom_repr_yon`, `polyDirHom_eval_one_equiv`, `polyMulAdjExp` |
| Ch. 3 Global sections & fiber-product decomposition | `polyGlobalSectionsAdjYoneda`, `polyOfSum_fiber_isPullback`, `polyOfSum_isColimit`, `dirOfSum_fiber_isPullback`, `dirOfSum_isColimit`, `poly_hasPullbacks`, `dir_hasPullbacks` |
| Remark 4.1 (`rem.dir_prod_reason`) | `dirichletTransform_polyTensor_iso`, `dirichletTransform_polyTensor_ofSum_iso`, `dirichletTransform_yon_iso` |
| Proposition 4.2 (`prop.poly_function`) | `dirichletTransformEquiv`, `dirIsoClassEquivFinBundle`, `polyIsoClassEquivFinBundle` |
| Example 4.3 (`eqn.bundle`) | `example43P`, `example43D`, `example43Bundle`, `example43_dirToFinBundle_iso`, `example43D_eval_zero_card`, `example43D_eval_one_card`, `example43D_zeroContent_card` |
| Definition 4.4 (`def.sheaves_bundles`) | `FinBundle`, `BunCat`, `ContCat`, `BunCat.IsCartesian`, `ContCat.IsCartesian`, `BunCartCat`, `ContCartCat` |
| Remark 4.5 (`rem.dir_fin2`) | `bunEquivArrow`, `bun_isCartesian_iff_isPullback`, `bunCartEquivContCart` |
| Theorem 4.6 (`thm.equivs`) | `polyEquivCont`, `contEquivPoly`, `dirEquivBun`, `dirEquivArrow`, `dir_isCartesian_iff_at_zeroToOne`, `dir_isCartesian_iff_bun_isCartesian`, `poly_isCartesian_iff_cont_isCartesian`, `polyCartEquivContCart`, `dirCartEquivBunCart`, `polyCartEquivDirCart` |
| Corollary 4.7 (`cor.dir_topos`) & Set remark | `dir_isElementaryTopos`, `setArrow_isElementaryTopos` |

## Formalization Notes

None.
