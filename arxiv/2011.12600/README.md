# Cartesian Difference Categories (`arXiv:2011.12600`)

Lean 4 formalization of Mario Alvarez-Picallo and Jean-Simon Pacaud Lemay, *Cartesian Difference Categories* (`arXiv:2011.12600`, Logical Methods in Computer Science Vol. 17(3:23), 2021).

All definitions, propositions, lemmas, theorems, corollaries, and examples are formalized inside `namespace Papers.arxiv_2011_12600` on canonical `Mathlib` and `PaperLib` carriers (`CategoryTheory.CartesianMonoidalCategory`, `CategoryTheory.CartesianLeftAdditiveCategory`, `CategoryTheory.CartesianDifferentialCategory`, `CategoryTheory.EuclideanCat`, `SemimoduleCat`, `CategoryTheory.Monad`, `CategoryTheory.Monad.Algebra`, `CategoryTheory.Kleisli`, `CategoryTheory.MonoidalClosed`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Cartesian Difference Categories*
- **Author(s)**: Mario Alvarez-Picallo, Jean-Simon Pacaud Lemay
- **Copyright**: Copyright © 2021 Mario Alvarez-Picallo, Jean-Simon Pacaud Lemay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.12600 (`arXiv:2011.12600`); DOI: https://doi.org/10.46298/lmcs-17(3:23)2021; Logical Methods in Computer Science, Vol. 17(3:23), 2021 (published 2021-09-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint/article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Composition order**: Morphisms are composed in Lean's diagrammatic order `f ≫ g` (matching Mathlib's `CategoryTheory` and `CartesianDifferentialCategory`), corresponding to `g ∘ f` in the paper.
- **Formalization overview**: Five claims in the compiled source `CDC_-_LMCS_Version.tex` (`arXiv:2011.12600`) require repair as stated (Theorem 5.6, the Section 5.4 prose characterization of `ε`-linear stream maps, Example 6.5, Example 6.6, and Example 6.10). For each, we commit both a compiling counterexample on the intended domain and a proved sharp repair; see `## Formalization Notes` below. In addition, Lemma 4.24(v) writes "linear" in its statement while its proof explicitly states and proves "`ε`-linear"; `LinearMaps.lean` proves unconditional `ε`-linearity (`isEpsLinear_inrCart_comp_diff_of_nilpotent`) as well as conditional linearity under the strong second-difference stabilization identity (`isCdCLinear_inrCart_comp_diff_of_nilpotent`).

## Formalization Notes

1. **Theorem 5.6 (`CDC_-_LMCS_Version.tex:1192–1232`, `arXiv:2011.12600`) — Stream Calculus Category `Ab^ω`**:
   - *Printed claim*: The category `Ab^ω` of abelian groups and all causal stream functions `G^ω → H^ω`, equipped with `ε(f) = z ∘ f` (zeroing index `0`) and `∂[f](a, b)_0 = f(a + b)_0 - f(a)_0`, `∂[f](a, b)_{n+1} = f(a + z(b))_{n+1} - f(a)_{n+1}`, is a Cartesian difference category.
   - *Issue*: Because `(a + z(b))_0 = a_0`, axiom `[C∂.2]` at index `0` reduces to `f(a + b + c)_0 - f(a)_0 = (f(a + b)_0 - f(a)_0) + (f(a + c)_0 - f(a)_0)`, which fails whenever `f(·)_0` is nonlinear (and similarly `[C∂.6]` fails at index `0`). Furthermore, no difference combinator can make all causal maps a Cartesian difference category over `ε(f) = z ∘ f`.
   - *Formalized counterexamples and sharp repair* (`Papers/arxiv_2011_12600/ExamplesDiscreteStream.lean`): `Papers.arxiv_2011_12600.AbStream.streamDiff_fails_lift_add_diff`, `Papers.arxiv_2011_12600.AbStream.streamDiff_fails_diff_diff_zero`, and `Papers.arxiv_2011_12600.AbStream.no_cartesianDifferenceCategory` refute the unrestricted claim; `Papers.arxiv_2011_12600.AbStream.streamDiff_lift_add_iff_isHeadAffine` characterizes `[C∂.2]` by head-affineness (`IsHeadAffine f`), and `Papers.arxiv_2011_12600.AbStreamHeadAffine.instCartesianDifferenceCategory` proves that the maximal wide subcategory `AbStreamHeadAffine` of head-affine causal stream maps is a Cartesian difference category carrying Proposition 5.8 (`Papers.arxiv_2011_12600.AbStreamHeadAffine.isCdCLinear_iff`).

2. **Section 5.4 Prose Characterization of `ε`-Linear Stream Maps (`CDC_-_LMCS_Version.tex:1273–1274`, `arXiv:2011.12600`)**:
   - *Printed claim*: Since every map of the form `f ∘ z` is insensitive to the initial element of the stream, a stream map `f` is `ε`-linear if and only if `f ∘ z` (written `f ∘ ε`) is a group homomorphism.
   - *Issue*: The infinitesimal extension is postcomposition `ε(f) = z ∘ f`, which zeroes the index-`0` output without removing dependence of positive-index outputs `f(a)_{n+1}` on `a_0`.
   - *Formalized counterexample and sharp repair* (`Papers/arxiv_2011_12600/ExamplesDiscreteStream.lean`): `Papers.arxiv_2011_12600.AbStreamHeadAffine.erratum1Counterexample` (`f(a)_0 = 0`, `f(a)_{n+1} = a_0`) satisfies `f ∘ z = 0` (`erratum1Counterexample_trunc_comp`) and pointwise additivity of `z ∘ f` (`erratum1Counterexample_comp_trunc_add`) while failing `ε`-linearity (`erratum1Counterexample_not_isEpsLinear`); `Papers.arxiv_2011_12600.AbStreamHeadAffine.isEpsLinear_iff` proves that `f` is `ε`-linear iff `z ∘ f` is a pointwise group homomorphism and `f` is insensitive to `a_0` at positive indices.

3. **Example 6.5 (`CDC_-_LMCS_Version.tex:1521`, `arXiv:2011.12600`) — Linear `T`-Algebras on `SMOOTH`**:
   - *Printed claim*: For the tangent bundle monad `T` on `SMOOTH`, a linear `T`-algebra is a pair `(ℝ^n, ν)` with `ν(x, y) = x + t y` for some fixed `t ∈ ℝ`.
   - *Issue*: For a linear map `ν(x, y) = x + B y`, monad associativity `ν ∘ T(ν) = ν ∘ μ` holds iff `B² = 0`. For `B = t · I` with `n ≥ 1`, this forces `t = 0`, whereas for `n ≥ 2` non-scalar nilpotent operators with `B² = 0` exist.
   - *Formalized counterexamples and sharp repair* (`Papers/arxiv_2011_12600/TangentExamples.lean`): `Papers.arxiv_2011_12600.erratum2_scalar_algebra_fails` (on `ℝ^1` with `t = 1`) and `Papers.arxiv_2011_12600.euclideanScalarAct_assoc_iff` refute the scalar formula; `Papers.arxiv_2011_12600.euclidean_linearTangentAlg_iff_exists_sq_zero` proves the exact characterization `ν(x, y) = x + B y` with `B² = 0`, witnessed by `Papers.arxiv_2011_12600.euclideanShearAlg` on `ℝ^2`.

4. **Example 6.6 (`CDC_-_LMCS_Version.tex:1525`, `arXiv:2011.12600`) — Linear `T`-Algebras on `AbBar`**:
   - *Printed claim*: For the tangent bundle monad `T` on `AbBar`, a linear `T`-algebra is a pair `(G, ν)` with `ν(x, y) = x + e(y)` for some group endomorphism `e : G → G`.
   - *Issue*: Because `μ((x, y), (z, w)) = (x, y + z + w)` in `AbBar`, monad associativity `ν ∘ T(ν) = ν ∘ μ` holds iff `e ∘ e = e` (`e` is idempotent).
   - *Formalized counterexample and sharp repair* (`Papers/arxiv_2011_12600/TangentExamples.lean`): `Papers.arxiv_2011_12600.erratum3_nonidempotent_endomorphism_fails` refutes `e(y) = 2y` on `ℤ`, and `Papers.arxiv_2011_12600.abBar_linearTangentAlg_iff_exists_idempotent` proves the exact idempotent-endomorphism characterization (`e ∘ e = e`), witnessed by `Papers.arxiv_2011_12600.abBarProjFstAlg`.

5. **Example 6.10 (`CDC_-_LMCS_Version.tex:1586`, `arXiv:2011.12600`) — Kleisli Composition on `AbBar`**:
   - *Printed claim*: In the Kleisli category of `T` on `AbBar`, composition of `f = ⟨f₀, f₁⟩` and `g = ⟨g₀, g₁⟩` is written `(g ∘^T g)(x) = (g₀(g₀(x)), g₀(f₀(x) + f₁(x)) - g₀(f₀(x)) + g₁(f₀(x)))`.
   - *Issue*: Beyond the typographical `g ∘^T g` / `g₀(g₀(x))` for `g ∘^T f` / `g₀(f₀(x))`, in `AbBar` (`ε = id`) the final summand of Equation (6.4) is `g₁(f₀(x) + f₁(x))`, not `g₁(f₀(x))`.
   - *Formalized counterexample and sharp repair* (`Papers/arxiv_2011_12600/TangentExamples.lean`): `Papers.arxiv_2011_12600.erratum4_kleisli_comp_counterexample` exhibits the discrepancy on `ℤ`, and `Papers.arxiv_2011_12600.abBar_tangentKleisli_comp_apply` proves the exact Kleisli composition formula.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2011_12600.lean` | Umbrella export | Re-exports all 10 modules |
| `Papers/arxiv_2011_12600/Defs.lean` | Sections 2, 4.1, 4.2 (Defs 2.1, 2.2, 2.4, 4.1, 4.6; Lemmas 2.3, 2.5, 4.2, 4.3, 4.5, 4.7, 4.8, 4.9) | `IsAdditive`, `cd6_cd7_iff_cd6a_cd7a`, `InfinitesimalExtension`, `infinitesimalExtensionEquiv`, `CartesianDifferenceCategory`, `cdc6_cdc7_iff_cdc6a_cdc7a`, `lift_eps_diff`, `eps_diff_add_eps`, `epsIter_two_diff_diff`, `lift_add_diff_of_nilpotent` |
| `Papers/arxiv_2011_12600/ChangeAction.lean` | Section 3 (Defs 3.1, 3.3, 3.4, 3.6; Lemmas 3.2, 3.5) | `ChangeAction`, `ChangeAction.IsDerivative`, `ChangeAction.instCartesianMonoidalCategory`, `ChangeAction.forget`, `ChangeActionModel`, `ChangeActionModel.alpha` |
| `Papers/arxiv_2011_12600/LinearMaps.lean` | Section 4.5 (Defs 4.21, 4.23; Lemmas 4.22, 4.24) | `addObj`, `actObj`, `IsCdCLinear`, `IsEpsLinear`, `isEpsLinear_inrCart_comp_diff_of_nilpotent`, `isCdCLinear_inrCart_comp_diff_of_nilpotent` |
| `Papers/arxiv_2011_12600/DifferentialAndChangeAction.lean` | Lemma 4.4; Sections 4.3–4.4 (Props 4.10, 4.13, 4.14, 4.20; Defs 4.11, 4.15; Lemmas 4.12, 4.16–4.19) | `infinitesimalChangeAction`, `CartesianDifferentialCategory.toCartesianDifferenceCategory`, `EpsVanishing`, `CartesianDifferenceCategory.toChangeActionModel`, `FlatCat`, `FlatCat.instCartesianDifferenceCategory` |
| `Papers/arxiv_2011_12600/ExamplesSmoothModule.lean` | Sections 5.1, 5.3 (Defs 5.1, 5.4) | `instCartesianDifferenceCategoryEuclideanCat`, `euclidean_diff_jacobian`, `euclidean_isCdCLinear_iff_exists_clm`, `ModCat`, `ModCat.scalarInfinitesimalExtension`, `ModCat.scalarCartesianDifferenceCategory` |
| `Papers/arxiv_2011_12600/ExamplesDiscreteStream.lean` | Sections 5.2, 5.4 (Defs 5.2, 5.5; Props 5.3, 5.8; Thm 5.6; Rem 5.7) | `AbBar`, `AbBar.isCdCLinear_iff_isAddMonoidHom`, `AbStream`, `AbStream.no_cartesianDifferenceCategory`, `AbStreamHeadAffine`, `AbStreamHeadAffine.isCdCLinear_iff`, `AbStreamHeadAffine.isEpsLinear_iff`, `AbStreamHeadAffine.erratum1Counterexample` |
| `Papers/arxiv_2011_12600/TangentMonad.lean` | Sections 6.1–6.2 (Prop 6.3; Lemma 6.4; Lemma 6.7; Prop 6.8) | `tangentFunctor`, `tangentMonad`, `tangentPhi`, `LinearTangentAlg`, `LinearTangentAlg.instCartesianDifferenceCategory` |
| `Papers/arxiv_2011_12600/Kleisli.lean` | Section 6.3 (Lemmas 6.11, 6.12; Prop 6.13; Cor 6.14) | `TangentKleisli`, `TangentKleisli.equivKleisli`, `TangentKleisli.toLinearTangentAlg`, `TangentKleisli.instCartesianDifferenceCategory`, `TangentKleisli.toCartesianDifferentialCategory` |
| `Papers/arxiv_2011_12600/DifferenceLambda.lean` | Section 7 (Defs 7.1, 7.2; Exs 7.3, 7.4; Lemma 7.5) | `swapRight`, `CartesianClosedLeftAdditiveCategory`, `DifferenceLambdaCategory`, `DifferentialLambdaCategory`, `AbBar.instDifferenceLambdaCategory`, `diff_lift_curryRight_evalMap_left`, `diff_lift_curryRight_evalMap_right` |
| `Papers/arxiv_2011_12600/TangentExamples.lean` | Section 6 examples (Exs 6.1, 6.2, 6.5, 6.6, 6.9, 6.10) | `euclidean_tangentMonad_*`, `abBar_tangentMonad_*`, `erratum2_scalar_algebra_fails`, `euclidean_linearTangentAlg_iff_exists_sq_zero`, `erratum3_nonidempotent_endomorphism_fails`, `abBar_linearTangentAlg_iff_exists_idempotent`, `euclidean_tangentKleisli_comp_apply`, `abBar_tangentKleisli_comp_apply`, `erratum4_kleisli_comp_counterexample` |
