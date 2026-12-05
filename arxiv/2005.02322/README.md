# Almost Kenmotsu metric as Ricci–Yamabe soliton (`arXiv:2005.02322v1`)

## Source & Attribution

- **Title**: *Almost Kenmotsu metric as Ricci-Yamabe soliton*
- **Author(s)**: Dibakar Dey
- **Copyright**: Copyright © 2020 Dibakar Dey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.02322 (`arXiv:2005.02322v1`); arXiv math.DG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Completeness

This formalization covers all definitions, preliminary identities, lemmas, propositions,
theorems, corollaries, and remarks from `main.tex` (`arXiv:2005.02322v1`) under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.
All paper-specific declarations live inside `namespace Papers.arxiv_2005_02322`.

## Formalization Notes

1. **Theorem 3.3 (`main.tex:226-228`, `arXiv:2005.02322v1`) — Trace obstruction,
   sharpness on `2λ - β r = 4nkα`, and standing `h' ≠ 0` hypothesis**:
   - Under the Section 3 standing hypothesis `h' ≠ 0` (`main.tex:190`, `main.tex:216`), tracing
     equation `(3.20)` using `tr(h') = 0` and `tr(𝓛_V h') = 0` gives
     `2nk(2λ - β r - 4nkα) = 0`, forcing `2λ - β r = 4nkα`
     (`Papers.arxiv_2005_02322.two_mul_lam_sub_beta_scalarCurvature_eq_of_kappaMuPrime_rys` in
     [`KappaMuPrimeRYS.lean`](Papers/arxiv_2005_02322/KappaMuPrimeRYS.lean)). Hence Theorem 3.3
     holds vacuously under `h' ≠ 0`
     (`Papers.arxiv_2005_02322.isLocallyIsometricToHypNegFourProdEuclidean_of_kappaMuPrime_rys`).
   - Dropping `2λ - β r ≠ 4nkα` while keeping `h' ≠ 0` fails: `DileoPastoreSpace`
     ([`DileoPastoreCounterexample.lean`](Papers/arxiv_2005_02322/DileoPastoreCounterexample.lean),
     `Papers.arxiv_2005_02322.dileoPastore_theorem3_3_sharpness` and
     `Papers.arxiv_2005_02322.exists_kappaMuPrime_proper_rys_not_locallyIsometric`) is a
     `3`-dimensional (`n = 1`) `(-5, -2)'`-almost Kenmotsu manifold with `h' ≠ 0` admitting a
     proper expanding `(2, 1)`-RYS (`λ = -27`) on `2λ - β r = 4nkα`, yet `r = -14 ≠ -8` so it is
     not locally isometric to `ℍ²(-4) × ℝ¹`.
   - Omitting `h' ≠ 0` literally from Theorem 3.3 also fails: `WarpedSphereSpace` (`ℝ ×_{e^t} S²`,
     [`WarpedSphereCounterexample.lean`](Papers/arxiv_2005_02322/WarpedSphereCounterexample.lean),
     `Papers.arxiv_2005_02322.warpedSphere_theorem3_3_and_cor3_7_without_hPrime`) is a
     `3`-dimensional `(-1, -2)'`-almost Kenmotsu manifold (`h = h' = 0`) admitting a steady proper
     `(3, -2)`-RYS (`V = -e^{-2t} ξ`) satisfying `2λ - β r = 4 e^{-2t} - 12 ≠ -12 = 4nkα`
     everywhere, yet `r(0, x) = -4 ≠ -8` so it is not locally isometric to `ℍ²(-4) × ℝ¹`.
2. **Remark 3.4 (`main.tex:321-323`, `arXiv:2005.02322v1`) — Steady-condition sign/term typo**:
   - From `λ = nβ(k - 2n) + 2nkα`, the steady condition `λ = 0` is `nβ(k - 2n) + 2nkα = 0`,
     rather than `nβ(k - 2n) + 2nkα = -2nkα` printed at `main.tex:322`.
   - The sharp characterization `IsSteadyRYS lam ↔ nβ(k - 2n) + 2nkα = 0` is proved in
     `Papers.arxiv_2005_02322.isSteadyRYS_iff_of_kappaMuPrime_rys`
     ([`KappaMuPrimeRYS.lean`](Papers/arxiv_2005_02322/KappaMuPrimeRYS.lean)), and
     `Papers.arxiv_2005_02322.not_steadyRYS_of_remark3_4_typo_witness`
     ([`ProdKenmotsuWitness.lean`](Papers/arxiv_2005_02322/ProdKenmotsuWitness.lean)) exhibits a
     shrinking (`λ = 4 ≠ 0`) `(1, -2)`-RYS on `ℍ²(-4) × ℝ¹` (`n = 1, k = -2`) satisfying
     `nβ(k - 2n) + 2nkα = 4 = -2nkα`.
3. **Theorem 3.5 (`main.tex:333-335`) & Corollary 3.7 (`main.tex:408-415`,
   `arXiv:2005.02322v1`) — Standing `h' ≠ 0` hypothesis**:
   - Both statements omit `h' ≠ 0` while their proofs invoke `(3.1)` (`r = 2n(k - 2n)`) and
     division by `k` in `(3.32)`. Without `h' ≠ 0`, `WarpedSphereSpace` (`k = -1 ≠ -2`, `h' = 0`)
     admits the GRYS `f(t, x) = (1/2) e^{-2t}` (`λ = 0, α = 3, β = -2`) whose gradient `-e^{-2t} ξ`
     is not a constant multiple of `ξ`, refuting literal Corollary 3.7(1)
     (`Papers.arxiv_2005_02322.not_const_smul_ξ_warpedSphereSoliton`).
   - With Section 3's standing `h' ≠ 0` hypothesis made explicit, both Theorem 3.5
     (`Papers.arxiv_2005_02322.kappaMuPrime_grys_isLocallyIsometric_or_collinear`) and
     Corollary 3.7 (`Papers.arxiv_2005_02322.corollary_3_7_of_kappaMuPrime_grys`) are proved in
     [`KappaMuPrimeGRYS.lean`](Papers/arxiv_2005_02322/KappaMuPrimeGRYS.lean), with non-vacuity
     witnesses in [`ProdKenmotsuWitness.lean`](Papers/arxiv_2005_02322/ProdKenmotsuWitness.lean)
     (`k = -2`) and
     [`DileoPastoreCounterexample.lean`](Papers/arxiv_2005_02322/DileoPastoreCounterexample.lean)
     (`k = -5 ≠ -2`).
4. **Section 4 (`main.tex:467`, `arXiv:2005.02322v1`) — Scalar curvature `r = -2n(2n + 1)` and
   `V = ξ` nonexistence**:
   - `K(X, ξ) = -1` fixes `S(X, ξ) = -2n η(X)` but not the scalar curvature `r`;
     `WarpedSphereSpace` is a `3`-dimensional (`n = 1`) `(-1, 0)`-almost Kenmotsu manifold with
     `r(0, x) = -4 ≠ -6 = -2n(2n + 1)`
     (`Papers.arxiv_2005_02322.exists_scalarCurvature_ne_neg_six`).
   - [`KappaMuSoliton.lean`](Papers/arxiv_2005_02322/KappaMuSoliton.lean) proves Lemma 4.1
     (`isEtaEinstein_of_isKappaMuAlmostKenmotsu_rys`), `(4.10)–(4.11)`, Theorem 4.2
     (`isLocallyIsometricToHypNegOne_of_kappaMu_rys_Q_P_eq_zero`), and Theorem 4.3
     (`not_forall_endoDeriv13_ricciOperator_curvatureTensor_eq_zero_of_kappaMu_rys`) unconditionally
     without assuming `r = -2n(2n + 1)`, using `div Q = (1/2) grad r` to rule out `2nα + 1 = 0`.
     It also proves `Papers.arxiv_2005_02322.not_exists_rys_xi_of_isKappaMuAlmostKenmotsu` (no
     nonempty `(2n + 1)`-dimensional `(k, μ)`-almost Kenmotsu manifold with `n ≥ 1` admits a `V = ξ`
     RYS) and exhibits a proper `V = 0` RYS on `ℍ^{2m+3}(-1)` with `Q · P = 0` and `Q · R ≠ 0`
     (`Papers.arxiv_2005_02322.hyperbolicKenmotsuStructure_zero_rys_witness`).

## Module Map

### Paper Modules (`Papers/arxiv_2005_02322/`)
- [`Defs.lean`](Papers/arxiv_2005_02322/Defs.lean): Section 1 soliton regimes (`IsExpandingRYS`,
  `IsSteadyRYS`, `IsShrinkingRYS`) and special soliton bridges (Ricci, Yamabe, Einstein,
  `ρ`-Einstein), Section 2 preliminaries `(2.1)–(2.10)`, horizontal distribution `contactDist`,
  `h'`-eigenspaces `hPrimeEigenspace`, intrinsic Lie derivatives `lieDerivEndo` and
  `lieDerivOneForm`, `(strict) infinitesimal contact transformation` (Definition 3.6),
  `IsPointwiseCollinear`, `IsFlowSymmetricEndo`, local isometry predicates to `ℍ^{2n+1}(-1)` and
  `ℍ^{n+1}(-4) × ℝ^n`, and Section 4 projective curvature / semi-symmetry bridges.
- [`LocalModelIsometry.lean`](Papers/arxiv_2005_02322/LocalModelIsometry.lean): local Riemannian
  isometry from constant sectional curvature `-1` to `ℍ^{2n+1}(-1)`
  (`isLocallyIsometricToHypNegOne_of_hasConstantSectionalCurvature`).
- [`ParallelSplittingJacobi.lean`](Papers/arxiv_2005_02322/ParallelSplittingJacobi.lean):
  Jacobi-field metric splitting on normal neighborhoods of orthogonal complementary parallel
  subbundles (`E₁ ⊕ E₂ = TM`) with constant sectional curvature `-4` on `E₁` and flatness on `E₂`.
- [`ProductModelIsometry.lean`](Papers/arxiv_2005_02322/ProductModelIsometry.lean): local
  Riemannian isometry from a `(-4, 0)` parallel orthogonal splitting to `ℍ^{n+1}(-4) × ℝ^n`
  (`isLocallyIsometricToHypNegFourProdEuclidean_of_parallelSplitting`).
- [`KappaMuPrimeCurvature.lean`](Papers/arxiv_2005_02322/KappaMuPrimeCurvature.lean): eigenspace
  decomposition `[δ]'`, `[-δ]'` of `h'`, eigenvalues `Spec(h') = {0, ±√(-(k+1))}`, `k < -1`,
  `μ = -2`, and adapted orthonormal bases (`h' ≠ 0`).
- [`KappaMuPrimeCovDeriv.lean`](Papers/arxiv_2005_02322/KappaMuPrimeCovDeriv.lean): Dileo–Pastore
  covariant derivative identities `covDerivEndo_hPrime_eq` (Prop. 4.1) and `covDerivEndo_φ_eq`.
- [`KappaMuPrimeHorizCurvature.lean`](Papers/arxiv_2005_02322/KappaMuPrimeHorizCurvature.lean):
  horizontal Riemann curvature formulas on `[δ]'` and `[-δ]'` (Dileo–Pastore Props. 4.2–4.3).
- [`KappaMuPrimeRicci.lean`](Papers/arxiv_2005_02322/KappaMuPrimeRicci.lean): Wang–Liu Ricci
  operator `ricciOperator_eq` (3.1), scalar curvature `r = 2n(k - 2n)`, equations `(3.2)–(3.5)`,
  Lemma 3.1 (`derivRicciTensor_alternating_eq`), and Lemma 3.2
  (`lieDerivEndo_hPrime_of_mem_eigenspace`).
- [`KappaMuPrimeProduct.lean`](Papers/arxiv_2005_02322/KappaMuPrimeProduct.lean): `k = -2` parallel
  subbundles `[ξ] ⊕ [1]'` and `[-1]'` and local isometry to `ℍ^{n+1}(-4) × ℝ^n`
  (`isLocallyIsometricToHypNegFourProdEuclidean_of_kappa_eq_neg_two`).
- [`ProdKenmotsuStructure.lean`](Papers/arxiv_2005_02322/ProdKenmotsuStructure.lean): canonical
  smooth `(-2, -2)'`-almost Kenmotsu structure `prodKenmotsuStructure` on `ℍ^{n+1}(-4) × ℝ^n`
  (`h' ≠ 0` for `n ≥ 1`).
- [`ProdKenmotsuWitness.lean`](Papers/arxiv_2005_02322/ProdKenmotsuWitness.lean): explicit
  non-collinear GRYS/RYS witness on `ℍ^{n+1}(-4) × ℝ^n` (`k = -2` branch non-vacuity) and
  Remark 3.4 steady-condition typo witness.
- [`KappaMuPrimeRYS.lean`](Papers/arxiv_2005_02322/KappaMuPrimeRYS.lean): Section 3.1 equations
  `(3.7)–(3.21)`, trace obstruction `two_mul_lam_sub_beta_scalarCurvature_eq_of_kappaMuPrime_rys`
  forcing `2λ - βr = 4nkα` when `h' ≠ 0`, Theorem 3.3, and Remark 3.4 sign classification.
- [`KappaMuPrimeGRYS.lean`](Papers/arxiv_2005_02322/KappaMuPrimeGRYS.lean): Section 3.2 equations
  `(3.23)–(3.37)`, Theorem 3.5 (`kappaMuPrime_grys_isLocallyIsometric_or_collinear`), and
  Corollary 3.7 parts `(1)–(3)`.
- [`FlowSymmetry.lean`](Papers/arxiv_2005_02322/FlowSymmetry.lean): Remark 3.8 local maximal-flow
  symmetry characterization `𝓛_V T = 0 ↔ IsFlowSymmetricEndo V T`
  (`isFlowSymmetricEndo_iff_lieDerivEndo_eq_zero`) and its application to `h'`.
- [`DileoPastoreCounterexample.lean`](Papers/arxiv_2005_02322/DileoPastoreCounterexample.lean):
  `3`-dimensional `(-5, -2)'` almost Kenmotsu manifold (`h' ≠ 0`, `r = -14`) admitting proper
  expanding Ricci–Yamabe solitons on `2λ - βr = 4nkα` not locally isometric to `ℍ²(-4) × ℝ¹`
  (Theorem 3.3 sharpness), plus a `k = -5 ≠ -2` GRYS non-vacuity witness for Corollary 3.7.
- [`WarpedSphereCounterexample.lean`](Papers/arxiv_2005_02322/WarpedSphereCounterexample.lean):
  warped-product Kenmotsu manifold `ℝ ×_{e^t} S²` (`h = h' = 0`) refuting `r = -2n(2n + 1)` in
  Section 4 (`r(0, x) = -4`), Theorem 3.3 when `h' ≠ 0` is omitted, and Corollary 3.7(1) when
  `h' ≠ 0` is omitted.
- [`KappaMuSoliton.lean`](Papers/arxiv_2005_02322/KappaMuSoliton.lean): Section 4 preliminaries
  `(4.1)–(4.5)`, unconditional proofs of Lemma 4.1, `(4.9)–(4.11)`, Theorem 4.2 (`Q · P = 0`),
  and Theorem 4.3 (`Q · R ≠ 0`), contracted-Bianchi nonexistence of `V = ξ` RYS
  (`not_exists_rys_xi_of_isKappaMuAlmostKenmotsu`), and proper `V = 0` RYS witness on
  `ℍ^{2m+3}(-1)`.

### Supporting Reusable Upstream Modules (`PaperLib/`)
- `PaperLib.Geometry.Contact.AlmostKenmotsu`: almost Kenmotsu / Kenmotsu structures, operators
  `hOp`, `hPrime`, `jacobiOp`, structural identities, and negative examples.
- `PaperLib.Geometry.Contact.AlmostKenmotsuNullity`: `(k, μ)`- and `(k, μ)'`-nullity distributions
  and canonical `hyperbolicKenmotsuStructure` on `ℍ^{2n+1}(-1)`.
- `PaperLib.Geometry.DifferentialGeometry.RicciYamabeSoliton`: Ricci–Yamabe map/flow/soliton and
  gradient Ricci–Yamabe soliton definitions and Yano Lie derivative identities.
