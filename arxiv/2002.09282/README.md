# Homotopy Type Theory in Isabelle (`arXiv:2002.09282`)

Lean 4 (`v4.36.0`) formalization of Joshua Chen, *Homotopy Type Theory in Isabelle*
(`arXiv:2002.09282`), verified unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Homotopy Type Theory in Isabelle*
- **Author(s)**: Joshua Chen
- **Copyright**: \Copyright{Joshua Chen}
- **Source**: https://arxiv.org/abs/2002.09282 (`arXiv:2002.09282`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modeling Notes

`arXiv:2002.09282` is a four-page system-description short paper presenting the Isabelle/HoTT
object logic (Sections 2–5 of `main.tex`) in prose without numbered
`\begin{theorem}` environments, and the staged archive omits the figure asset `fig1.pdf`
referenced at `main.tex:322`.

Because Lean 4's native equality `Eq` satisfies uniqueness of identity proofs (UIP), a shallow
embedding into Lean's `Eq` would collapse the proof-relevant identity types central to Sections 2
and 5. We therefore formalize the paper's architecture faithfully via:

1. A deep locally nameless embedding of intensional Martin-Löf Type Theory (`U`, `Π`, `Σ`, `Id`)
   with capture-free judgmental β-conversion (`Conv`) and `Type`-valued derivations (`Deriv`)
   registered as a `Cslib.Logic.InferenceSystem` (`IsabelleHoTTSystem`), deriving horizontal
   2-path composition equality and the Eckmann–Hilton theorem strictly from path induction
   (`IdInd`) without UIP or Axiom K.
2. Semantic non-UIP Hofmann–Streicher groupoid models (`Mathlib.CategoryTheory.Groupoid`,
   `DeloopZ2 = B(ℤ/2ℤ)`), bicategorical Eckmann–Hilton (`Mathlib.CategoryTheory.Bicategory.Basic`,
   `Mathlib.GroupTheory.EckmannHilton`), topological path/homotopy calculational types
   (`Mathlib.Topology.Homotopy.Path`), and an uncountable Engeler graph model `engelerModel`
   certifying non-degeneracy of `Conv` and soundness/consistency of `IsabelleHoTTSystem`.

## Module Architecture

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2002_09282.Syntax` | §2 (`main.tex:187-239`) | Universe level algebra `Lvl`, locally nameless `Term`, subterm order, Jacobs–Melham Pure encoding |
| `Papers.arxiv_2002_09282.ObjectLogic` | §2, §4 (`main.tex:187-239, 307-309`) | Capture-free `Conv`, `Deriv` (`Cslib.Logic.InferenceSystem`), weakening, substitution, meta-model soundness |
| `Papers.arxiv_2002_09282.ProofInfra` | §3 (`main.tex:241-293`) | Implicit `Id_i` elaboration, telescopes & `Π`-abstraction equivalence, `≲` topological sort via `CslibFrontier`, calculational types |
| `Papers.arxiv_2002_09282.TypeChecker` | §4 (`main.tex:295-313`) | Rigid heads, `whnf`, `convCheck`, sound bidirectional `typeInfer`/`typeCheck` + executable tests |
| `Papers.arxiv_2002_09282.HorizontalComp` | §3, §5 (`main.tex:286-293, 315-327`) | UIP-free `pathComp`, `pathInv`, `pathCompReflRight`, `objCalcId`, `derives_homotopyComp`, `whiskerR`/`whiskerL`, `horizPathComp_eq_horizPathComp'` |
| `Papers.arxiv_2002_09282.EckmannHilton` | §5 (`main.tex:315-327`) | 2-fold loop space `omega2` and UIP-free object-logic derivation `eckmannHilton_derives` |
| `Papers.arxiv_2002_09282.GroupoidSemantics` | §2–§5 (`main.tex:152-327`) | Non-UIP groupoid model (`DeloopZ2`), bicategorical Eckmann–Hilton, topological calculational types, Engeler graph model & non-vacuity witnesses |
| `Papers.arxiv_2002_09282` | All | Public umbrella module re-exporting all seven submodules |

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (in `Papers.arxiv_2002_09282`) | Summary |
| :--- | :--- | :--- |
| §2 (`main.tex:187-199`): Russell-style cumulative universes `U_i` & level algebra | `Lvl`, `Lvl.lt`, `Lvl.max`, `Lvl.equivNat`, `Deriv.univ`, `Deriv.cumul`, `Deriv.cumulOfEqOrLt` | Universe hierarchy `U_i : U_{i+1}` with strict order and cumulativity |
| §2 (`main.tex:194-239`): Jacobs–Melham Pure encoding & type erasure of `≡` | `Judgment`, `HypJudgment`, `InferenceRule`, `PureProp`, `encodeAtomic`, `encodeHyp`, `encodeRule`, `encodeAtomic_defEq_type_erasure`, `PureModel.encodeHyp_holds_iff`, `PureModel.encodeRule_holds_iff` | Faithful Isabelle/Pure encoding of judgments, hypothetical rules, and type-erased judgmental equality |
| §2 & §4 (`main.tex:187-239, 307-309`): Intensional MLTT object logic (`Π`, `Σ`, `Id`) | `Conv`, `Deriv`, `instInferenceSystemIsabelleHoTT`, `Derives`, `Derives.mono`, `Derives.perm`, `Derives.subst`, `ValidMLTTModel`, `Derives.sound_in_pureModel` | `Cslib.Logic.InferenceSystem` instance, structural rules, capture-avoiding substitution, and semantic soundness |
| §3 (`main.tex:255-261`): Implicit-type identity `Id_i` elaboration | `idImplicit`, `idImplicit_elaborate` | Elaborating `Id_i` metavariable hole to concrete `Id A x y` |
| §3 (`main.tex:266-284`): Open/closed proof-term equivalence & pushing Isar assumptions | `TelescopeOver`, `iterPi`, `iterLam`, `iterApp`, `abstract_open_to_closed`, `instantiate_closed_to_open`, `abstract_instantiate_conv`, `elim_push_assumptions_iff` | Bidirectional isomorphism between open assumptions in `Δ ++ Γ₀` and closed iterated `Π`-terms in `Γ₀` |
| §3 (`main.tex:282-284`): Subterm dependency order `≲` & context topological sort | `depRel`, `depAdj`, `sortIndices`, `sortContext`, `edge_depAdj_iff`, `sortIndices_isTopologicalOrder_iff`, `sortIndices_respects_dep` | Exact characterization of dependency-preserving context sorting via `Cslib.Algorithms.Lean.DFS.topologicalSort` |
| §3 (`main.tex:286-293`): Calculational types (`Id`, pointwise homotopy `f ~ g`, groupoids, paths) | `CalculationalType`, `CalcChain`, `CalcChain.eval`, `CalculationalType.homotopy`, `ObjCalculationalType`, `ObjCalculationalType.chain_derives`, `objCalcId`, `derives_homotopyComp`, `CalculationalType.ofGroupoid`, `CalculationalType.topologicalPath`, `CalculationalType.pathHomotopy` | Proof-relevant transitive calculational chains in both semantic and object-logic settings |
| §4 (`main.tex:295-313`): Rigid heads, reduction, and sound typechecker | `HeadSym`, `Term.headSym`, `isRigid_imp_headSym_isSome`, `whnf`, `whnf_conv`, `convCheck`, `convCheck_sound`, `typeInfer`, `typeCheck`, `typeInfer_sound`, `typeCheck_sound` | Executable bidirectional typechecker with kernel-verified soundness and ground test cases (`typeCheck_polyId_eq_true`, `typeCheck_polyRefl_eq_true`, `typeCheck_depPair_eq_true`) |
| §5 (`main.tex:315-327`, Fig. 1): Horizontal 2-path compositions & equality | `pathComp`, `pathInv`, `pathCompReflRight`, `whiskerR`, `whiskerL`, `horizPathComp`, `horizPathComp'`, `horizPathComp_eq_horizPathComp'` | UIP-free object-logic derivation of `horiz_pathcomp = horiz_pathcomp'` strictly via `IdInd` |
| §5 (`main.tex:318`, HoTT Book Thm. 2.1.6): Eckmann–Hilton theorem on `Ω²(A, a)` | `omega2`, `whiskerL_refl_eq_derives`, `whiskerR_refl_naturality`, `whiskerR_refl_eq_derives`, `eckmannHilton_derives` | UIP-free object-logic derivation of `α • β = β • α` on `Ω²(A, a)` |
| §2 & §5 (`main.tex:152-154, 315-327`): Non-UIP groupoid & bicategorical semantics and consistency | `PathGrpd`, `idIndGrpd`, `idIndGrpd_refl`, `DeloopZ2`, `deloopZ2_not_uip`, `deloopZ2_idInd_distinguishes_loops`, `bicatHorizComp_eq_bicatHorizComp'`, `bicat_omega2_comm`, `engelerModel`, `validMLTTModel_engelerModel`, `not_conv_univ_zero_succ`, `not_derives_empty_metaVar` | Groupoid refutation of UIP, bicategorical Eckmann–Hilton via `Mathlib`, Engeler graph model consistency, and joint non-vacuity witnesses |

## Upstream Reuse

- **`Mathlib`**: `Mathlib.CategoryTheory.Groupoid`, `Mathlib.CategoryTheory.Bicategory.Basic`,
  `Mathlib.GroupTheory.EckmannHilton` (`EckmannHilton.mul_comm`),
  `Mathlib.Topology.Homotopy.Path`, `Mathlib.Data.Finset.Insert`, `Mathlib.Data.List.Perm.Basic`,
  `Mathlib.Logic.Equiv.Defs`, `Mathlib.Logic.Function.Basic`, `Mathlib.Logic.Relation`.
- **`Cslib`**: `Cslib.Foundations.Logic.InferenceSystem.Defs` (`Cslib.Logic.InferenceSystem`,
  `Cslib.Logic.InferenceSystem.DerivableIn`).
- **`CslibFrontier`**: `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort`
  (`Cslib.Algorithms.Lean.DFS.topologicalSort`,
  `Cslib.Algorithms.Lean.DFS.isTopologicalOrder_topologicalSort_iff`,
  `Cslib.Algorithms.Lean.DFS.length_topologicalSort_finRange`).
