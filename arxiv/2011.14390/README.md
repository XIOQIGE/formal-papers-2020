# Rota–Baxter Operators on Cocommutative Hopf Algebras (`arXiv:2011.14390`)

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Maxim Goncharov's *Rota-Baxter operators on cocommutative Hopf algebras* (`arXiv:2011.14390`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or open conjectures.

## Formalization Notes

None. See `## Formalization Notes`. Note that the source paper skips the number "Theorem 3" (numbering goes directly from Theorem 2 to Theorem 4); all theorems present in the paper are formalized.

## Source & Attribution

- **Title**: *Rota-Baxter operators on cocommutative Hopf algebras*
- **Author(s)**: Maxim Goncharov
- **Copyright**: Copyright © 2021 Maxim Goncharov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.14390 (`arXiv:2011.14390`); DOI: https://doi.org/10.1016/j.jalgebra.2021.04.024; *Journal of Algebra* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Dependencies

- **Axioms**: every declaration in `Papers.arxiv_2011_14390` depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **External axioms / megatheorems**: None.
- **Open conjectures assumed**: None.
- **Namespace isolation**: all paper-specific definitions, theorems, and instances live inside `namespace Papers.arxiv_2011_14390`, built directly over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`HopfAlgebra`, `Coalgebra.IsCocomm`, `CoalgHom`, `BialgHom`, `BialgEquiv`, `WithConv`, `MonoidAlgebra`, `UniversalEnvelopingAlgebra`, `LieAlgebra.SpecialLinear.sl`, `Subalgebra.IsHopfSubalgebra`, `RotaBaxter.IsLieRotaBaxterOp`, `RotaBaxter.LieRotaBaxterPostLie`, `PostLieRing`, `PostLieAlgebra`, `SubAdjacentLie`, `HopfAlgebra.antipodeCoalgEquivOfIsCocomm`, `Bialgebra.primitiveLieSubalgebra`, `Bialgebra.symmPrimMap`).

## Modules

| Module | Coverage (`main.tex`) |
|:--- |:--- |
| `Papers/arxiv_2011_14390/Defs.lean` | Core paper definitions and carriers: `GroupRB.{IsGroupRotaBaxterOp, groupDual, GroupDescendent}`, `HopfRB.{adjointAction, rotaBaxterAction, rotaBaxterMul, IsRotaBaxterOp, Descendent}`, and `PostLieEnveloping.EnvelopingGrossmanLarson` (lines 79–84, 116–119, 150, 435–439, 450–453, 490–492, 623) |
| `Papers/arxiv_2011_14390/GroupRB.lean` | §1 & §2 RB weight scaling (l. 55), Lie dual & direct-sum splitting (l. 150, 184); Rota–Baxter groups, group dual, subgroup factorization, Statement 1 `GroupDescendent.instGroup` (l. 79–84, 150, 184, 435–439); scoped convolution group on `WithConv (C →ₗc[R] H)` |
| `Papers/arxiv_2011_14390/HopfRB.lean` | §2 Hopf adjoint & Rota–Baxter actions, commutative Remark (l. 121–122), Lemma 1 (l. 126–147), comultiplication over `rotaBaxterAction`/`rotaBaxterMul`, Proposition 1 `dualRotaBaxter` (l. 152–182), Proposition 2 Hopf subalgebra factorization (l. 186–206), Corollary 1 `B = S` (l. 210) |
| `Papers/arxiv_2011_14390/Friedrichs.lean` | §3 Friedrichs' theorem on `UniversalEnvelopingAlgebra F L` over `[Field F] [CharZero F]` (`isPrimitiveElem_iff_mem_range_ι`, `primitiveLieEquiv`) and characteristic-2 sharpness counterexample |
| `Papers/arxiv_2011_14390/PostLieEnveloping.lean` | §4 Ebrahimi-Fard–Lundervold–Munthe-Kaas post-Lie enveloping algebra `\eqref{e1}`–`\eqref{e3}` (l. 442–453), uniqueness, Grossman–Larson Hopf algebra, and bialgebra equivalence `U(SubAdjacentLie L) ≃ₐc[R] EnvelopingGrossmanLarson R L` |
| `Papers/arxiv_2011_14390/Descendent.lean` | §4 Proposition 4 arbitrary-representation form (l. 494–498), descendent antipode `S_B`, Proposition 5 (l. 521–538), Theorem 4 `HopfRB.Descendent` $H_B$ (l. 540–595, 623), Proposition 6 (l. 598–620) |
| `Papers/arxiv_2011_14390/GroupAlgebra.lean` | §3 Theorem 1 bijective correspondence on `MonoidAlgebra` (l. 217–233); §4 Remark `(R[G])_B ≃ₐc[R] R[G_B]` (l. 626); §2 Remarks negative left-factor witnesses and intended-domain non-vacuity on `Equiv.Perm (Fin 3)` and `ℚ[S₃]` (l. 184, 208) |
| `Papers/arxiv_2011_14390/EnvelopingAlgebra.lean` | §3 Lemmas 2–4 and Theorem 2 bijective correspondence on `UniversalEnvelopingAlgebra` (l. 240–383); §4 Proposition 3, Corollary 2, and Remarks `(U(L))_B ≃ₐc[R] U(L_desc)` (l. 454–486, 626) |
| `Papers/arxiv_2011_14390/Sl2Example.lean` | §3 Example 1 on $\mathfrak{sl}_2(F)$ (`sl (Fin 2) F`): explicit basis `sl2Basis`, PBW monomial basis `sl2PBWBasis`, explicit action on `x^i h^j y^k`, and non-vacuity witnesses over `ℚ` (l. 386–407) |
| `Papers/arxiv_2011_14390.lean` | Umbrella export module |
