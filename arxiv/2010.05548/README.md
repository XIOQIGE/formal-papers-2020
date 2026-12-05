# Formalization of `arXiv:2010.05548v1`

Formalization in Lean 4 (`v4.36.0`) of Punam Gupta and Sanjay Kumar Singh, *"Second Order parallel tensor on generalized f.pk-space form and hypersurfaces of generalized f.pk-space form"* (`arXiv:2010.05548v1`), built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

All verified theorems, repaired statements, counterexamples, and disproofs depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

> **Scope & Refutations Notice**: All sound definitions, structural identities, and true theorems (Theorem 3.4, Remarks 3.5–3.7, Corollary 3.11, Theorem 3.13 in rank `s = 1`, and Remark 4.2) are formalized, together with sharp repairs and explicit counterexamples for Corollary 3.12 (`HasHarmonicCurvature` / `div R = 0` omitted) and Theorem 4.1 (`1 < n` omitted). Two key claims in the paper are irreparably false as stated and are formally **refuted** rather than proved: **Theorem 3.13** (`s ≥ 2`) and **Theorem 4.3** (with **Remark 4.4**). See [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Second Order parallel tensor on generalized f.pk-space form and hypersurfaces of generalized f.pk-space form*
- **Author(s)**: Punam Gupta, Sanjay Kumar Singh
- **Copyright**: Copyright © 2020 Punam Gupta, Sanjay Kumar Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.05548 (`arXiv:2010.05548v1`); arXiv math.DG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Two key claims in `arXiv:2010.05548v1` are false as stated under all standing assumptions and are refuted in Lean 4 using only standard Lean axioms (see [Formalization Notes](#formalization-notes)):

- **Theorem 3.13 (`s ≥ 2`)** (`main.tex:320-324`, `arXiv:2010.05548v1`): formally refuted by `Papers.arxiv_2010_05548.thm_3_13_disproof` (with full joint non-vacuity witness `Papers.arxiv_2010_05548.witness_thm_3_13_disproof_stdSphere3ProdR2`). On the smooth connected `5`-dimensional `K`-manifold `S³ × ℝ²` (`s = 3, n = 1`, `F₁ = 1`, `F₂ = 0`, `F 0 0 = 1 ≠ 0`), the skew-symmetric `2`-form `skewWitnessH = η₁ ∧ η₂` is parallel (`∇ skewWitnessH = 0`) and nowhere zero. (The `s = 1` case with `F 0 0 ≠ 0` is true and proved in `Papers.arxiv_2010_05548.thm_3_13_rank_one_pointwise` and `Papers.arxiv_2010_05548.thm_3_13_rank_one_true`, witnessed on `S⁵` by `Papers.arxiv_2010_05548.witness_thm_3_13_rank_one_stdSphere5`.)
- **Theorem 4.3 & Remark 4.4** (`main.tex:426-451`, `arXiv:2010.05548v1`): formally refuted on `S⁵` by `Papers.arxiv_2010_05548.sphere5_not_exists_semiParallel_tangential_hypersurface` (`s = 1, F 0 0 = 1 ≠ 0`) and on `S⁵ × ℝ` by `Papers.arxiv_2010_05548.sphere5ProdR_not_exists_semiParallel_tangential_hypersurface` (`s = 2, F 0 0 = 1 ≠ 0`), derived from the general obstruction `Papers.arxiv_2010_05548.not_isSemiParallelHypersurface_of_covDeriv_xi`. Non-vacuity of smooth tangential hypersurfaces is established via the Clifford torus `S¹(1/√2) × S³(1/√2) ↪ S⁵` (`Papers.arxiv_2010_05548.exists_tangentialHypersurface_sphere5`) and `(S¹(1/√2) × S³(1/√2)) × ℝ ↪ S⁵ × ℝ` (`Papers.arxiv_2010_05548.exists_tangentialHypersurface_sphere5ProdR`). Under Eq. `(4.1)` (`R̃.h = 0`), no nonempty tangential hypersurface in `(S⁵, stdSphereFPK 2)` or `(S⁵ × ℝ, stdSphere5ProdRFPK)` is semi-parallel, refuting both Theorem 4.3 and Remark 4.4.

Downstream results not formalized (depend on refuted Theorem 3.13 (`s ≥ 2`) and Theorem 4.3 / Remark 4.4): None — no subsequent theorem in `arXiv:2010.05548v1` depends on them.

## Module Map

- [Papers/arxiv_2010_05548.lean](Papers/arxiv_2010_05548/) — root export module for the paper formalization.
- [Defs.lean](Papers/arxiv_2010_05548/Defs.lean) — Section 2 and Section 3.1 foundations: `nijenhuisTorsion`, `twoDEta`, `normalityTensor`, `IsNormal`, `threeDPhi`, `IsKStructure`, `IsSStructure`, `IsCStructure`, `s = 1` equivalences with `Sasakian` and `Cosymplectic` structures, Blair–Koszul identity (`two_mul_inner_covDerivPhi_eq`), `IsSStructure.covDeriv_ξ`, `phiSectionalCurvature_eq`, `IsSSpaceForm`, `Remarks 3.2–3.3`, `IsParallelBilinear` with Eq. `(3.2)` (`IsParallelBilinear.curvature_eq_zero`), `ricciBilin`, and smooth witnesses (`stdSphereFPK`, `stdSphere3ProdR2FPK`, `stdSphere5ProdRFPK`, `nilFPK`).
- [ParallelTensors.lean](Papers/arxiv_2010_05548/ParallelTensors.lean) — Section 3 parallel tensor theory: `IsLinearCombMetricAndEtas`, `Theorem 3.4` (`thm_3_4_pointwise_of_ne_zero`, `thm_3_4_pointwise_proj_of_ne_zero`, `thm_3_4`, `thm_3_4_of_exists_ne_zero`), `Remarks 3.5–3.7` (`remark_3_5_pointwise`, `remark_3_5`, `remark_3_6_const_ξ`, `remark_3_6`, `remark_3_7`, `remark_3_7_sSpaceForm`, `remark_3_7_generalizedSasakian`), `Corollary 3.11` (`cor_3_11_pointwise`, `cor_3_11`), repaired `Corollary 3.12` (`cor_3_12_pointwise`, `cor_3_12_repaired`, `cor_3_12_repaired_fpk`, `cor_3_12_not_isPseudoRicciSymmetric`), `Theorem 3.13` (`s = 1` true case `thm_3_13_rank_one_true`, `s ≥ 2` disproof `thm_3_13_disproof` via `skewWitnessH` on `S³ × ℝ²`), and joint non-vacuity witnesses (`witness_thm_3_4_cor_3_11_stdSphere3ProdR2`, `witness_cor_3_12_repaired_r2`, `witness_thm_3_13_rank_one_stdSphere5`, `witness_thm_3_13_disproof_stdSphere3ProdR2`).
- [PseudoRicciCounterexample.lean](Papers/arxiv_2010_05548/PseudoRicciCounterexample.lean) — smooth `4`-dimensional warped cone `(0, ∞) ×_{2t} S³` (`ConeManifold`), verifying all hypotheses of `Corollary 3.12` except `HasHarmonicCurvature` (`cone_isGeneralizedFPKSpaceForm`, `cone_isPseudoRicciSymmetric`) while proving `cone_not_hasHarmonicCurvature` and `Ric ≠ 0` (`cor_3_12_counterexample_without_harmonic_curvature`).
- [Hypersurfaces.lean](Papers/arxiv_2010_05548/Hypersurfaces.lean) — Section 4 hypersurface theory: `IsTangentialHypersurface`, `hypersurfaceSecondForm`, `IsParallelHypersurface`, `semiParallelSecondFormTensor` (Eq. `(4.1)`), `IsSemiParallelHypersurface`, `Theorem 4.1` `n = 1` counterexample on `{x = 0} ⊂ TauCeti.Nil` (`nilHyperplane_isParallelHypersurface_counterexample`), `Theorem 4.1` repaired for `1 < n` (`thm_4_1_repaired`, `thm_4_1_repaired_n_gt_one`), `Remark 4.2` (`remark_4_2_sSpaceForm`, `remark_4_2_genSasakian`), and `Theorem 4.3` / `Remark 4.4` disproofs (`sphere5_not_exists_semiParallel_tangential_hypersurface`, `sphere5ProdR_not_exists_semiParallel_tangential_hypersurface`) with Clifford-torus witnesses (`exists_tangentialHypersurface_sphere5`, `exists_tangentialHypersurface_sphere5ProdR`).

## Shared Upstream Modules Used

- `PaperLib.Geometry.Contact.FramedMetricStructure` (`MetricFPKStructure`, `IsGeneralizedFPKSpaceForm`, `prodEuclidean`, `padMatrixProd`)
- `PaperLib.Geometry.Riemannian.ParallelBilinearTensor` (`SmoothBilinearPair`, `IsRicciSymmetric`, `IsRicciFlat`, `SatisfiesPseudoRicciSymmEq`, `IsPseudoRicciSymmetric`, and the harmonic-curvature vanishing theorem of Arslan–Ezentaş–Murathan–Özgür)
- `PaperLib.Geometry.Contact.{AlmostContactMetric,Sasakian,SasakianCurvature,SasakianSphere,TransSasakianCurvature}`
- `PaperLib.Geometry.Riemannian.{BiharmonicMap,CodimOneGauss,HarmonicCurvature,IsometricEmbedding,PullbackConnection,SubmanifoldGeometry}`
- `TauCeti.Geometry.Manifold.Riemannian.{WarpedProd,WithMetric,Restriction.Basic,Nil.*,Sphere.*,Isometry.*}`

## Formalization Notes

This document records compiled mathematical discrepancies found in Punam Gupta and Sanjay Kumar Singh, *"Second Order parallel tensor on generalized f.pk-space form and hypersurfaces of generalized f.pk-space form"* (`arXiv:2010.05548v1`, `main.tex`). All counterexamples, sharp repairs, and refutations in `Papers/arxiv_2010_05548/` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 3.4 Proof Index Typos (`main.tex:236-248`)

- **Location**: `main.tex:236-248` (Eqs. `(3.4)` and `(3.5)` in the proof of Theorem 3.4).
- **Discrepancy**:
  1. In Eq. `(3.4)` (`main.tex:238-239`), the indices `α` and `β` are summed independently (`∑_{α,β=1}^s η^α(X) H(ξ_β, ξ_r)`) rather than matching `α = β` (`∑_{α=1}^s η^α(X) H(ξ_α, ξ_r)`).
  2. In Eq. `(3.5)` (`main.tex:243-246`), the index `j` appears unbound on the right-hand side and the triple sum over `α, β, γ` mixes indices. The horizontal–vertical decomposition of `H(X, Z)` for `F_{kr}(x) ≠ 0` instead yields
     `H(X, Z) = λ (g(X, Z) - ∑_{a=1}^s η^a(X) η^a(Z)) + ∑_{a=1}^s η^a(X) H(ξ_a, Z) + ∑_{b=1}^s η^b(Z) H(X, ξ_b) - ∑_{a,b=1}^s η^a(X) η^b(Z) H(ξ_a, ξ_b)`
     with `λ = (F_{kr})⁻¹ ∑_{j=1}^s F_{kj} H(ξ_r, ξ_j)`.
- **Resolution**: Theorem 3.4 itself (`main.tex:221-227`) is true (at points `x` where `∃ k r, F k r x ≠ 0`, and globally when `∀ x, ∃ k r, F k r x ≠ 0`). Both the statement and the corrected Eq. `(3.5)` formula are proved in `Papers.arxiv_2010_05548.thm_3_4_pointwise_of_ne_zero`, `thm_3_4_pointwise_proj_of_ne_zero`, `thm_3_4`, and `thm_3_4_of_exists_ne_zero` (`ParallelTensors.lean`).

---

### 2. Corollary 3.12: Omitted `div R = 0` (`HasHarmonicCurvature`) Hypothesis (`main.tex:305-315`)

- **Location**: `main.tex:305-315`.
- **Discrepancy**: The prose immediately preceding Corollary 3.12 (`main.tex:305-308`) cites Arslan, Ezentaş, Murathan, and Özgür (*Balkan J. Geom. Appl.* 6 (2001), no. 2, 1–5, Theorem 2.2), stating that a pseudo-Ricci-symmetric manifold satisfying `div R = 0` (`HasHarmonicCurvature`) is Ricci-flat. However, `\begin{cor}` (`main.tex:310-315`) omits the hypothesis `div R = 0`.
- **Counterexample without `HasHarmonicCurvature`**: On the smooth connected `4`-dimensional warped cone `(0, ∞) ×_{2t} S³` (`ConeManifold`, `PseudoRicciCounterexample.lean`), all stated hypotheses of Corollary 3.12 hold (`IsGeneralizedFPKSpaceForm` of rank `s = 2`, `n = 1` with `F₁ = -3/(4 t²)`, `F₂ = 0`, `F 1 1 = -3/(4 t²) ≠ 0`, and `IsPseudoRicciSymmetric` with nowhere-zero `1`-form `coneAlpha = -(1/t) η₀`), yet `Ric ≠ 0` (`¬ HasHarmonicCurvature`). Formulated and proved in `Papers.arxiv_2010_05548.cor_3_12_counterexample_without_harmonic_curvature`.
- **Repair**: Adding `TauCeti.Manifold.HasHarmonicCurvature I M` (`div R = 0`) makes the result valid; formalized in `cor_3_12_pointwise`, `cor_3_12_repaired`, and `cor_3_12_repaired_fpk` (`ParallelTensors.lean`), with non-vacuity witness `witness_cor_3_12_repaired_r2`. Note that `cor_3_12_repaired` (and `cor_3_12_repaired_fpk` / `cor_3_12_pointwise`) relaxes Chaki's literal `IsPseudoRicciSymmetric` predicate (which requires `R ≠ 0` and `Ric ≠ 0`) to `SatisfiesPseudoRicciSymmEq` with `∀ x, α x ≠ 0` so that the conclusion `Ric = 0` is non-vacuous; under the literal `IsPseudoRicciSymmetric` definition together with `HasHarmonicCurvature`, no such manifold exists (`Papers.arxiv_2010_05548.cor_3_12_not_isPseudoRicciSymmetric`).

---

### 3. Theorem 3.13: Refuted for `s ≥ 2` and Sign Typo in Eq. `(3.6)` (`main.tex:320-344`)

- **Location**: `main.tex:320-344`.
- **Discrepancy**:
  1. **Statement false for `s ≥ 2`**: Theorem 3.13 asserts that no nonzero second-order parallel skew-symmetric tensor exists on a generalized `f.pk`-space form whose matrix `F` has at least one nonzero function. In fact, on the smooth connected `5`-dimensional `K`-manifold `S³ × ℝ²` (`s = 3, n = 1`, `stdSphere3ProdR2FPK`, with `F₁ = 1`, `F₂ = 0`, `F 0 0 = 1 ≠ 0`, and remaining entries `0`), the skew-symmetric `(0, 2)`-tensor `skewWitnessH = η₁ ∧ η₂` is parallel (`∇ skewWitnessH = 0`) and nonzero at every point. Formally refuted in `Papers.arxiv_2010_05548.thm_3_13_disproof`, with joint witness `witness_thm_3_13_disproof_stdSphere3ProdR2` (`ParallelTensors.lean`).
  2. **Proof Eq. `(3.6)` sign typo** (`main.tex:330-332`): Eq. `(3.6)` writes `H(Z, X) = η^k(Z) H(X, ξ_k) + η^k(X) H(Z, ξ_k)`, whereas skew-symmetry `H(Z, ξ_k) = -H(ξ_k, Z)` gives `H(Z, X) = η^k(Z) H(X, ξ_k) - η^k(X) H(Z, ξ_k)`. (And on the right-hand side of Eqs. `(3.6)` and `(3.7)`, the index `k` is not summed over `1, ..., s`, which breaks down when `s ≥ 2` and `F_{rk} = 0` for `k ≥ 1`.)
- **Valid `s = 1` case**: When `s = 1` and `F 0 0 ≠ 0`, every parallel skew-symmetric `(0, 2)`-tensor vanishes (`Papers.arxiv_2010_05548.thm_3_13_rank_one_pointwise`, `thm_3_13_rank_one_true`), witnessed non-vacuously on `S⁵` (`witness_thm_3_13_rank_one_stdSphere5`).

---

### 4. Theorem 4.1: Omitted `1 < n` (`s + 3 ≤ dim M`) Hypothesis (`main.tex:367-420`)

- **Location**: `main.tex:367-420`.
- **Discrepancy**: The theorem statement (`main.tex:367-371`) asserts that no tangential hypersurface of a generalized `f.pk`-space form with `F₂ ≠ 0` is parallel (`∇̃ h = 0`), omitting the dimension assumption `1 < n`, even though line `419` of the proof explicitly appeals to `n > 1` (`2n - 1 ≤ dim φ(T_p G)⊥ ≤ 2n, which is impossible since n > 1`).
- **Counterexample for `n = 1`**: On Thurston's `3`-dimensional Heisenberg geometry `TauCeti.Nil` equipped with `nilFPK` (`n = 1, s = 1`, `F₁ = 0`, `F₂ = -1/4 ≠ 0`, `F 0 0 = 1/4`), the coordinate hyperplane `{x = 0}` (`nilHyperplaneMap : ℝ² → TauCeti.Nil`, `Hypersurfaces.lean`) is a smooth tangential hypersurface that is parallel (`IsParallelHypersurface`) and non-totally-geodesic (`manifoldSecondFundamentalForm ≠ 0` at `0`). Formulated and proved in `Papers.arxiv_2010_05548.nilHyperplane_isParallelHypersurface_counterexample`.
- **Repair**: Under `1 < n` (equivalently `s + 3 ≤ Module.finrank ℝ E_N`), no tangential hypersurface with `∃ x, F₂ (φ x) ≠ 0` is parallel (`Papers.arxiv_2010_05548.thm_4_1_repaired`, `thm_4_1_repaired_n_gt_one`, with Remark 4.2 specializations `remark_4_2_sSpaceForm`, `remark_4_2_genSasakian`).

---

### 5. Theorem 4.3 & Remark 4.4: Refuted Under Eq. `(4.1)` (`main.tex:426-451`)

- **Location**: `main.tex:426-451` and Eq. `(4.1)` (`main.tex:361`).
- **Discrepancy**: Theorem 4.3 claims that tangential semi-parallel hypersurfaces (`R̃.h = 0` in the sense of Eq. `(4.1)`) exist in every generalized `f.pk`-space form `M^{2n+s}(F₁, F₂, F)` when `F` has at least one nonzero function, and Remark 4.4 claims that the non-existence statement fails even for `S`-space forms. In the proof (`main.tex:432-447`), the authors substitute the ambient curvature operator `R̃` directly into the Theorem 3.4 formula for `H` on `M` without projecting `R̃(X, Y) Z` onto the hypersurface `G` (as written in Eq. `(4.1)` and `semiParallelSecondFormTensor`) and conflate `R̃.h = 0` with `∇̃ h = 0`.
- **Refutation**: Whenever `F_{kk}(φ x) ≠ 0` and `∇_v ξ_k = -φ v` at `φ x`, any tangential hypersurface `φ : M → N` satisfying Eq. `(4.1)` (`IsSemiParallelHypersurface`) leads to a contradiction (`Papers.arxiv_2010_05548.not_isSemiParallelHypersurface_of_covDeriv_xi`). In particular:
  - On the `S`-space form `(S⁵, stdSphereFPK 2)` (`s = 1, F₁ = 1, F₂ = 0, F 0 0 = 1`), no nonempty smooth tangential hypersurface is semi-parallel (`Papers.arxiv_2010_05548.sphere5_not_exists_semiParallel_tangential_hypersurface`).
  - On `(S⁵ × ℝ, stdSphere5ProdRFPK)` (`s = 2, F₁ = 1, F₂ = 0, F 0 0 = 1`), no nonempty smooth tangential hypersurface is semi-parallel (`Papers.arxiv_2010_05548.sphere5ProdR_not_exists_semiParallel_tangential_hypersurface`).
  - Both ambient spaces do admit smooth nonempty tangential hypersurfaces (`exists_tangentialHypersurface_sphere5` and `exists_tangentialHypersurface_sphere5ProdR` via the Clifford torus `S¹(1/√2) × S³(1/√2)`), so the hypotheses are non-vacuous. (Note that under the standard intrinsic definition `R^G . h = 0` using the hypersurface curvature `R^G` rather than the ambient `R̃` in Eq. `(4.1)`, the Clifford torus is in fact intrinsically parallel and hence semi-parallel.)
