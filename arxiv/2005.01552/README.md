# Almost Kenmotsu Metric as Quasi-Yamabe Soliton (`arXiv:2005.01552v1`)

Lean 4 formalization of Dibakar Dey and Pradip Majhi, *"Almost Kenmotsu metric as quasi Yamabe
soliton"* (`arXiv:2005.01552v1`).

All formalized proofs and disproofs in `Papers/arxiv_2005_01552/` compile with zero `sorry`s
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Notice
however that several claims in the source preprint are mathematically false and are refuted
explicitly by standard-Lean-axioms theorems rather than proved verbatim; see
`## Refuted Key Results` below and [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Almost Kenmotsu metric as quasi Yamabe soliton*
- **Author(s)**: Dibakar Dey, Pradip Majhi
- **Copyright**: Copyright © 2020 Dibakar Dey, Pradip Majhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.01552v1 (`arXiv:2005.01552v1`); arXiv math.DG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built over `TauCeti.Manifold.AlmostContactMetricStructure` and
  `TauCeti.Manifold.AlmostContactMetricStructure.fundamentalForm`
  (`PaperLib.Geometry.Contact.AlmostContactMetric`, `PaperLib.Geometry.Contact.Sasakian`),
  `TauCeti.Manifold.ricciOperator` (`PaperLib.Geometry.Contact.TransSasakianCurvature`),
  `RiemannianGeometry.IsYamabeSoliton` and `RiemannianGeometry.IsQuasiYamabeSoliton`
  (`PaperLib.Geometry.DifferentialGeometry.YamabeSoliton`), Yano's connection Lie-derivative
  calculus (`PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus`), `TauCeti.WithMetric`,
  and global diffeomorphism flows (`TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow`).
- **Original language**: English (`main.tex`).
- **Non-vacuity**: `Papers.arxiv_2005_01552.theorem_3_2_nonvacuity_witness` jointly inhabits all
  hypotheses and conclusions of Theorem 3.2 and Remarks 3.3–3.4 on the explicit `5`-dimensional
  `(-2, -2)'`-almost Kenmotsu manifold `(M₅, g₅, S₅)` with `h' ≠ 0`, `V = 0`, `λ = -24 < 0`,
  and `α = 0`.

## Refuted Key Results

Detailed mathematical derivations and counterexamples are documented in [Formalization Notes](#formalization-notes). Every
refutation below is proved under **standard Lean axioms** with all standing hypotheses intact:

- **Nonvanishing collinear factor `b ≠ 0` (`main.tex:170`, `arXiv:2005.01552v1`)**: In the proof of
  Theorem 3.2, the paper assumes `V = b ξ` for a nonzero smooth function `b`. In fact, equations
  `(3.1)`–`(3.7)` force `V = 0` (`b = 0`) identically and `λ = 2n(k - 2n) < 0`
  (`Papers.arxiv_2005_01552.eq_zero_of_isQuasiYamabeSoliton_collinear`), refuting any
  nonvanishing `ξ`-collinear quasi-Yamabe soliton
  (`Papers.arxiv_2005_01552.not_isQuasiYamabeSoliton_of_collinear_ne_zero`). Because
  Theorem 3.2 (`main.tex:161–168`) does not itself assert `b ≠ 0`, Theorem 3.2
  (`Papers.arxiv_2005_01552.theorem_3_2`) is proved faithfully without `b ≠ 0`.
- **Constancy of weight `α` (`main.tex:199`, `arXiv:2005.01552v1`)**: Because `b = 0`, equation
  `(3.6)` reduces to `0 = 0` and does not force `α` to be constant; nonconstant smooth weights
  `α : M₅ → ℝ` satisfy the quasi-Yamabe soliton equation with `V = 0` and `λ = -24`
  (`Papers.arxiv_2005_01552.exists_nonconst_alpha_isQuasiYamabeSoliton_5d`,
  `Papers.arxiv_2005_01552.not_const_alpha_of_isQuasiYamabeSoliton_5d`).
- **Remark 3.3 converse (`main.tex:264–265`, `arXiv:2005.01552v1`)**: While `0 < b → λ < 0`,
  `b = r ↔ λ = 0`, and `b < r ↔ 0 < λ` hold (`Papers.arxiv_2005_01552.remark_3_3_trichotomy`),
  shrinking (`λ < 0`) occurs at `b = 0` (`Papers.arxiv_2005_01552.remark_3_3_shrinking_counterexample`,
  `Papers.arxiv_2005_01552.not_pos_of_isShrinkingQuasiYamabeSoliton_collinear_5d`),
  and steady/expanding collinear solitons cannot occur
  (`Papers.arxiv_2005_01552.not_isSteadyQuasiYamabeSoliton_of_collinear`,
  `Papers.arxiv_2005_01552.not_isExpandingQuasiYamabeSoliton_of_collinear`).
- **Section 4 scalar curvature (`main.tex:282`, `arXiv:2005.01552v1`)**: On `(M₅, g₅)` (`n = 2`,
  `k = -2`), the scalar curvature is identically `r = -24`
  (`Papers.arxiv_2005_01552.scalarCurvature_eq_neg_24`), refuting the printed `r = -80`
  (`Papers.arxiv_2005_01552.scalarCurvature_ne_neg_80`).
- **Section 4 quasi-Yamabe soliton claim `(g₅, ξ, -41, 121)` / `λ = -49` (`main.tex:285`,
  `arXiv:2005.01552v1`)**: Because `(𝓛_ξ g₅)(e₂, e₂) = 4 ≠ 0 = (𝓛_ξ g₅)(e₄, e₄)` while `e₂, e₄ ∈ ker η`,
  no `b ≠ 0`, `λ`, and `α` make `(g₅, b ξ, λ, α)` a quasi-Yamabe soliton
  (`Papers.arxiv_2005_01552.not_isQuasiYamabeSoliton_const_smul_xi`,
  `Papers.arxiv_2005_01552.not_isQuasiYamabeSoliton_xi`,
  `Papers.arxiv_2005_01552.not_isQuasiYamabeSoliton_xi_paper_constants`).

**Downstream results not formalized (depend on refuted `main.tex:170`, `main.tex:199`,
`main.tex:264–265`, `main.tex:282`, and `main.tex:285`)**: none — all sound Section 1–4
definitions, intermediate equations, Theorem 3.2, Remarks 3.3–3.4, the true Section 4 identities
(`h'`, `(k, μ)'`-nullity, `r = -24`, `𝓛_ξ η = 0`, `𝓛_ξ h' = 0`), and the corrected shrinking
soliton `(g₅, 0, -24, α)` (`Papers.arxiv_2005_01552.isQuasiYamabeSoliton_zero_neg_24`) are
formalized directly.

## Module Map

- [`Papers/arxiv_2005_01552.lean`](Papers/arxiv_2005_01552/) — root export importing all paper modules.
- [`Defs.lean`](Papers/arxiv_2005_01552/Defs.lean) — almost Kenmotsu structures (`IsAlmostKenmotsu`), `hOp`, `hPrimeOp`,
  `jacobiOp`, `(k, μ)'`-nullity distributions, and Definition 3.1.
- [`AlmostKenmotsu.lean`](Papers/arxiv_2005_01552/AlmostKenmotsu.lean) — Section 2 identities `(2.3)`–`(2.6)`, `(2.13)`,
  and `∇_ξ φ = 0`.
- [`KappaMuPrime.lean`](Papers/arxiv_2005_01552/KappaMuPrime.lean) — `(2.7)`–`(2.12)`, Dileo–Pastore spectral/covariant
  rigidity (`k < -1`, `μ = -2`, `Spec(h')`), and Wang–Liu Ricci/scalar curvature formulas.
- [`QuasiYamabeTheorem.lean`](Papers/arxiv_2005_01552/QuasiYamabeTheorem.lean) — `(3.1)`–`(3.17)`, Theorem 3.2,
  strong rigidity `V = 0`, and `b ≠ 0` refutation.
- [`FlowSymmetry.lean`](Papers/arxiv_2005_01552/FlowSymmetry.lean) — Remark 3.4 general `(1, 1)`-tensor flow-symmetry
  equivalence (`lieDerivTensor_eq_zero_iff_isFlowSymmetric`, `isFlowSymmetric_hPrimeOp_iff`).
- [`Example5D.lean`](Papers/arxiv_2005_01552/Example5D.lean) — `5`-dimensional manifold `(M₅, g₅, S₅)` (`k = -2`, `μ = -2`).
- [`Example5DCurvature.lean`](Papers/arxiv_2005_01552/Example5DCurvature.lean) — curvature, `r = -24 ≠ -80`, Section 4
  soliton refutations, `𝓛_ξ η = 0`, `𝓛_ξ h' = 0`, and zero-field shrinking soliton `(g₅, 0, -24, α)`.
- [`Remarks.lean`](Papers/arxiv_2005_01552/Remarks.lean) — shrinking/steady/expanding soliton predicates, Jacobi symmetry,
  Remarks 3.3–3.4 integration, joint non-vacuity witness, and `α`-nonconstancy witness.
- [Formalization Notes](#formalization-notes) — statement discrepancies and counterexamples verified in Lean 4.

## Formalization Notes

This section records statement discrepancies observed during the Lean 4 formalization of Dibakar Dey
and Pradip Majhi, *"Almost Kenmotsu metric as quasi Yamabe soliton"* (`arXiv:2005.01552v1`),
referencing `main.tex`. All counterexamples and disproofs below are
verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on genuine
canonical carriers satisfying all standing hypotheses.

1. **Pointwise collinear factor `b ≠ 0` in the proof of Theorem 3.2 (`main.tex:170`, `arXiv:2005.01552v1`)**
   - *Source text*: At the start of the proof of Theorem 3.2 (`main.tex:161–170`), the paper writes:
     *"If $V$ is pointwise collinear with $\xi$, then there exist a non-zero smooth function $b$ on $M$ such that $V = b\xi$."*
   - *Discrepancy*: Comparing the covariant Lie-derivative formula `(3.2)` with `(3.7)` and using `(3.5)` (`b = r - λ`) and `(3.6)` (`α b² = -(r - λ)`), every tangent pairing `(u, v)` yields `b * ⟪h' u, v⟫ = 0`. Since `h' ≠ 0`, choosing `(x₀, u₀)` with `h' u₀ ≠ 0` and `v = h' u₀` forces `b = 0` everywhere (`V = 0` identically) and `λ = 2n(k - 2n) < 0`.
   - *Formalization*: `Papers.arxiv_2005_01552.eq_zero_of_isQuasiYamabeSoliton_collinear` proves `V = 0`, `λ = 2n(k - 2n)`, and `λ < 0`; `Papers.arxiv_2005_01552.not_isQuasiYamabeSoliton_of_collinear_ne_zero` disproves existence of any quasi-Yamabe soliton with `V` pointwise collinear with `ξ` and nonvanishing at any point. Theorem 3.2 itself (`Papers.arxiv_2005_01552.theorem_3_2`) does not assert `b ≠ 0` and holds non-vacuously at `V = 0` (`Papers.arxiv_2005_01552.theorem_3_2_nonvacuity_witness`).

2. **Constancy of the weight function `α` (`main.tex:199`, `arXiv:2005.01552v1`)**
   - *Source text*: From `(3.6)`, `α b² = -(r - λ)`, the proof infers: *"which implies $\alpha$ is also a constant."*
   - *Discrepancy*: Because `b = 0` identically (Item 1) and `λ = r`, equation `(3.6)` becomes `0 = 0`, which leaves `α` unconstrained.
   - *Formalization*: `Papers.arxiv_2005_01552.exists_nonconst_alpha_isQuasiYamabeSoliton_5d` constructs an explicit smooth nonconstant function `α : M₅ → ℝ` such that `(g₅, 0, -24, α)` is a shrinking quasi-Yamabe soliton on the `5`-dimensional `(-2, -2)'`-almost Kenmotsu manifold `(M₅, g₅, S₅)` with `h' ≠ 0`, and `Papers.arxiv_2005_01552.not_const_alpha_of_isQuasiYamabeSoliton_5d` states the direct negation disproof.

3. **Remark 3.3 converse for shrinking solitons (`main.tex:263–265`, `arXiv:2005.01552v1`)**
   - *Source text*: Remark 3.3 concludes from `λ = r - b` and `r = 2n(k - 2n) < 0` that *"the quasi Yamabe soliton is shrinking, steady or expanding according as $b > 0$, $b = 2n(k - 2n)$ or $b < 2n(k - 2n)$ respectively."*
   - *Discrepancy*: Algebraically, `b > 0` implies `λ < 0`, `b = r ↔ λ = 0`, and `b < r ↔ λ > 0`, whereas `λ < 0` holds for all `b > r`, including `b = 0` (`λ = r < 0`). Under strong rigidity (`b = 0`), any collinear quasi-Yamabe soliton on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` is shrinking and neither steady nor expanding.
   - *Formalization*: `Papers.arxiv_2005_01552.remark_3_3_algebraic` and `Papers.arxiv_2005_01552.remark_3_3_trichotomy` establish the valid forward shrinking implication and steady/expanding equivalences; `Papers.arxiv_2005_01552.remark_3_3_shrinking_counterexample` and `Papers.arxiv_2005_01552.not_pos_of_isShrinkingQuasiYamabeSoliton_collinear_5d` refute `λ < 0 → 0 < b` on `(M₅, g₅, S₅)` at `b = 0`, `λ = -24`; and `Papers.arxiv_2005_01552.not_isSteadyQuasiYamabeSoliton_of_collinear` / `Papers.arxiv_2005_01552.not_isExpandingQuasiYamabeSoliton_of_collinear` exclude steady and expanding regimes.

4. **Scalar curvature in Section 4 (`main.tex:282`, `arXiv:2005.01552v1`)**
   - *Source text*: Section 4 states for the `5`-dimensional (`n = 2`) `(-2, -2)'`-almost Kenmotsu manifold `(M₅, g₅, S₅)`: *"The scalar curvarure is $r = -80$."*
   - *Discrepancy*: The sectional/Ricci curvatures of the orthonormal frame `(ξ, e₂, e₃, e₄, e₅)` give `Ric(ξ, ξ) = Ric(e₂, e₂) = Ric(e₃, e₃) = -8` and `Ric(e₄, e₄) = Ric(e₅, e₅) = 0`, so the scalar curvature is identically `r = -24` (matching Wang–Liu's formula `2n(k - 2n) = 4(-2 - 4) = -24`).
   - *Formalization*: `Papers.arxiv_2005_01552.ricciTensor_frame5D`, `Papers.arxiv_2005_01552.scalarCurvature_eq_neg_24`, and `Papers.arxiv_2005_01552.scalarCurvature_ne_neg_80`.

5. **Nonexistence of `V = b ξ` (`b ≠ 0`) quasi-Yamabe solitons on `(M₅, g₅)` (`main.tex:285`, `arXiv:2005.01552v1`)**
   - *Source text*: Section 4 claims: *"Now, it can be easily verified from (1.3) that $(g, V, \lambda, \alpha) = (g, \xi, -41, 121)$ is a shrinking quasi Yamabe soliton, where $\lambda = -49 < 0$ and $b = 1 > 0$."*
   - *Discrepancy*: Using `(𝓛_ξ g₅)(e₂, e₂) = 4` and `(𝓛_ξ g₅)(e₄, e₄) = 0` together with `η(e₂) = η(e₄) = 0` and `g₅(e₂, e₂) = g₅(e₄, e₄) = 1`, the quasi-Yamabe soliton equation for `V = b ξ` on `(e₂, e₂)` and `(e₄, e₄)` gives `2b = r - λ` and `0 = r - λ`, forcing `b = 0`. In particular, neither `(g₅, ξ, -41, 121)` nor `(g₅, ξ, -49, 121)` nor any `(g₅, b ξ, λ, α)` with `b ≠ 0` is a quasi-Yamabe soliton.
   - *Formalization*: `Papers.arxiv_2005_01552.not_isQuasiYamabeSoliton_const_smul_xi`, `Papers.arxiv_2005_01552.not_isQuasiYamabeSoliton_xi`, and `Papers.arxiv_2005_01552.not_isQuasiYamabeSoliton_xi_paper_constants` refute these claims; `Papers.arxiv_2005_01552.isQuasiYamabeSoliton_zero_neg_24` establishes the valid zero-field shrinking quasi-Yamabe soliton `(g₅, 0, -24, α)`.
