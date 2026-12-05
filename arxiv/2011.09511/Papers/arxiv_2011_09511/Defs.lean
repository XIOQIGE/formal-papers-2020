module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tito Alexandro Medina Tejeda,
   "Extendibility and boundedness of invariants on singularities of wavefronts",
   arXiv:2011.09511v2, https://arxiv.org/abs/2011.09511. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.WaveFront.MovingBase

/-!
# Definitions and Foundational Identities for Singularities of Wavefronts

Formalizes Sections 2 and 3 of T. A. Medina-Tejeda, *Extendibility and boundedness of invariants
on singularities of wavefronts* (`arXiv:2011.09511v2`):

- Proper frontals, fronts with tangent moving bases, rank-1 and rank-0 singular points,
  non-degenerate singularities, principal ideals $\mathfrak{T}_\Omega(V)$ and
  $\mathfrak{T}_\Omega^2(V)$, smooth/continuous extensions off singular loci, sign-constancy, and
  parallel smoothability.
- **Proposition 2.1 (`\label{lim}`)**: regular-point identities $K_\Omega = \lambda_\Omega K$,
  $H_\Omega = \lambda_\Omega H$ and singular-point limits
  $\lim_{(u,v)\to p} \lambda_\Omega K = K_\Omega(p)$,
  $\lim_{(u,v)\to p} \lambda_\Omega H = H_\Omega(p)$.
- **Proposition 2.2 (`\label{D}`)**: fundamental form decompositions
  $I = \Lambda_\Omega I_\Omega \Lambda_\Omega^\top$, $I\!I = \Lambda_\Omega I\!I_\Omega$, and the
  two Codazzi-type differential relations belonging to $\mathfrak{T}_\Omega(U)$.
- **Proposition 2.3 (`\label{wft}`) & Corollary 2.1 (`\label{wf}`)**: local and global wave
  front characterizations in terms of $H_\Omega$ and $K_\Omega$ at rank-1 and rank-0 singularities.
- **Proposition 3.1 (`\label{Weinr}`)**: regular-point relation
  $\alpha_\Omega = \lambda_\Omega \alpha$, $I$-self-adjointness of $\alpha$, and nonnegativity
  $H_\Omega^2 - \lambda_\Omega K_\Omega \ge 0$.
- **Proposition 3.2 (`\label{lim2}`)**: regular-point identities
  $k_{1\Omega} = \lambda_\Omega k_1$, $k_{2\Omega} = \lambda_\Omega k_2$ and singular-point
  limits $\lim_{(u,v)\to p} \lambda_\Omega k_i = k_{i\Omega}(p)$.

## Main declarations

- `Papers.arxiv_2011_09511.IsProperFrontalOn`, `Papers.arxiv_2011_09511.IsProperFrontOn`,
  `Papers.arxiv_2011_09511.IsRankZeroSingularPoint`,
  `Papers.arxiv_2011_09511.IsRankOneSingularPoint`,
  `Papers.arxiv_2011_09511.IsNonDegenerateSingularity`,
  `Papers.arxiv_2011_09511.InPrincipalIdealOn`,
  `Papers.arxiv_2011_09511.InPrincipalIdealSqOn`,
  `Papers.arxiv_2011_09511.HasSmoothExtensionOn`,
  `Papers.arxiv_2011_09511.HasContinuousExtensionOn`,
  `Papers.arxiv_2011_09511.DoesNotChangeSignOn`,
  `Papers.arxiv_2011_09511.IsParallellySmoothableAt`.
- `Papers.arxiv_2011_09511.tendsto_tmbDensity_mul_gaussCurv`,
  `Papers.arxiv_2011_09511.tendsto_tmbDensity_mul_meanCurv`.
- `Papers.arxiv_2011_09511.codazzi_tmb_first_mem_ideal`,
  `Papers.arxiv_2011_09511.codazzi_tmb_second_mem_ideal`.
- `Papers.arxiv_2011_09511.isFrontNear_rankOne_iff`,
  `Papers.arxiv_2011_09511.isFrontNear_rankZero_iff`,
  `Papers.arxiv_2011_09511.isFrontOn_iff_relCurvs_ne_zero`.
- `Papers.arxiv_2011_09511.tendsto_tmbDensity_mul_principalCurv1`,
  `Papers.arxiv_2011_09511.tendsto_tmbDensity_mul_principalCurv2`.

## Source correspondence

Compiled source: `Extendibility.tex` (`arXiv:2011.09511v2`),
Sections 2 (`\label{section-definition}`) and 3.
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix Set Topology WaveFront WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2011_09511

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Core definitions (Sections 2–4) -/

/-- The singular locus $\Sigma(\mathbf{x}) = \{p \in \mathbb{R}^2 \mid D\mathbf{x}(p)
\text{ is not injective}\}$. -/
def singularSet (x : ℝ² → ℝ³) : Set ℝ² :=
  {p : ℝ² | IsSingularPoint x p}

/-- Regular points in `U` equal the non-vanishing locus of `tmbDensity x w` on `U`. -/
theorem mem_diff_singularSet_iff_tmbDensity_ne_zero {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    q ∈ U \ singularSet x ↔ tmbDensity x w q ≠ 0 := by
  simp only [Set.mem_sdiff, singularSet, Set.mem_ofPred_eq, hq, true_and]
  rw [hw.isFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero hq,
    hw.signedAreaDensity_eq_zero_iff hq]

/-- A smooth map `x : ℝ² → ℝ³` with tangent moving base `w` on an open set `U` is a
**proper frontal** if the regular set `U \ Σ(x)` is dense in `U` (equivalently `Σ(x) ∩ U` has
empty interior). -/
def IsProperFrontalOn (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (U : Set ℝ²) : Prop :=
  IsTangentMovingBaseOn x w U ∧ U ⊆ closure (U \ singularSet x)

/-- A proper frontal `(x, w)` on `U` is a **proper wavefront** if `(x, tmbNormal w)` is a wave
front on `U`. -/
def IsProperFrontOn (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (U : Set ℝ²) : Prop :=
  IsProperFrontalOn x w U ∧ IsFrontOn x (tmbNormal w) U

/-- A point `p` is a **singularity of rank 0** of `x : ℝ² → ℝ³` if `Dx(p) = 0`. -/
def IsRankZeroSingularPoint (x : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  fderiv ℝ x p = 0

/-- A point `p` is a **singularity of rank 1** of `x : ℝ² → ℝ³` if `p ∈ Σ(x)` and `Dx(p) ≠ 0`. -/
def IsRankOneSingularPoint (x : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  IsSingularPoint x p ∧ fderiv ℝ x p ≠ 0

/-- Every singular point of `x : ℝ² → ℝ³` has either rank `0` or rank `1`. -/
theorem isSingularPoint_iff_rankZero_or_rankOne (x : ℝ² → ℝ³) (p : ℝ²) :
    IsSingularPoint x p ↔ IsRankZeroSingularPoint x p ∨ IsRankOneSingularPoint x p := by
  by_cases h0 : fderiv ℝ x p = 0
  · refine ⟨fun _ ↦ Or.inl h0, fun _ hinj ↦ ?_⟩
    have h1 := hinj (a₁ := 0) (a₂ := EuclideanSpace.single 0 1) (by simp [h0])
    exact absurd (congrArg (fun z : ℝ² ↦ z 0) h1) (by simp)
  · simp [IsRankZeroSingularPoint, IsRankOneSingularPoint, h0]

/-- At `q ∈ U`, `IsRankZeroSingularPoint x q` is equivalent to `tmbLambda x w q = 0`. -/
theorem isRankZeroSingularPoint_iff_tmbLambda_eq_zero {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    IsRankZeroSingularPoint x q ↔ tmbLambda x w q = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hL0 ↦ ?_⟩
  · ext i j
    have hti : ParametricSurface.paramTangent x q i = 0 := by
      rw [ParametricSurface.paramTangent_def, h0]; simp
    simp [tmbLambda_def, hti, Matrix.mul_apply]
  · ext v i
    have hv0 := (hw.fderiv_eq_zero_iff_transpose_mulVec hq v).mpr (by simp [hL0])
    simp [hv0]

/-- A singular point `p ∈ Σ(x)` is **non-degenerated** if `Dλ_Ω(p) ≠ 0`. -/
def IsNonDegenerateSingularity (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (p : ℝ²) : Prop :=
  IsSingularPoint x p ∧ fderiv ℝ (tmbDensity x w) p ≠ 0

/-- Membership `g ∈ 𝔗_Ω(V)` in the principal ideal generated by `lam` in `C^∞(V, ℝ)`. -/
def InPrincipalIdealOn (g lam : ℝ² → ℝ) (V : Set ℝ²) : Prop :=
  ∃ φ : ℝ² → ℝ, ContDiffOn ℝ ∞ φ V ∧ ∀ q ∈ V, g q = φ q * lam q

/-- Membership `g ∈ 𝔗_Ω^2(V)` in the principal ideal generated by `lam^2` in `C^∞(V, ℝ)`. -/
def InPrincipalIdealSqOn (g lam : ℝ² → ℝ) (V : Set ℝ²) : Prop :=
  ∃ φ : ℝ² → ℝ, ContDiffOn ℝ ∞ φ V ∧ ∀ q ∈ V, g q = φ q * lam q ^ 2

/-- A function `f : ℝ² → ℝ` admits a $C^\infty$ extension to `V` across `S`. -/
def HasSmoothExtensionOn (f : ℝ² → ℝ) (S V : Set ℝ²) : Prop :=
  ∃ g : ℝ² → ℝ, ContDiffOn ℝ ∞ g V ∧ ∀ q ∈ V \ S, g q = f q

/-- A function `f : ℝ² → ℝ` admits a continuous extension to `V` across `S`. -/
def HasContinuousExtensionOn (f : ℝ² → ℝ) (S V : Set ℝ²) : Prop :=
  ∃ g : ℝ² → ℝ, ContinuousOn g V ∧ ∀ q ∈ V \ S, g q = f q

/-- A function `f : ℝ² → ℝ` does not change sign on `V`. -/
def DoesNotChangeSignOn (f : ℝ² → ℝ) (V : Set ℝ²) : Prop :=
  (∀ q ∈ V, 0 ≤ f q) ∨ (∀ q ∈ V, f q ≤ 0)

/-- Unfolding lemma for `DoesNotChangeSignOn`. -/
theorem DoesNotChangeSignOn_def (f : ℝ² → ℝ) (V : Set ℝ²) :
    DoesNotChangeSignOn f V ↔ (∀ q ∈ V, 0 ≤ f q) ∨ (∀ q ∈ V, f q ≤ 0) := Iff.rfl

/-- A wavefront `(x, w)` on `U` is **parallelly smoothable** at `p ∈ Σ(x)` if there exist
`ε > 0` and an open neighborhood `V ⊆ U` of `p` such that `x + l • n` is an immersion on `V`
either for all `l ∈ (0, ε)` or for all `l ∈ (-ε, 0)`. -/
def IsParallellySmoothableAt (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (U : Set ℝ²) (p : ℝ²) : Prop :=
  ∃ ε > 0, ∃ V : Set ℝ², IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
    ((∀ q ∈ V, ∀ l ∈ Ioo (0 : ℝ) ε,
        Injective (fderiv ℝ (fun r ↦ x r + l • tmbNormal w r) q)) ∨
     (∀ q ∈ V, ∀ l ∈ Ioo (-ε) (0 : ℝ),
        Injective (fderiv ℝ (fun r ↦ x r + l • tmbNormal w r) q)))

/-- On a proper frontal `(x, w)` on `U`, every open subset `V ⊆ U` has `V \ Σ(x)` dense in `V`,
and `p ∈ nhdsWithin p (U \ Σ(x))` is `NeBot` for every `p ∈ U`. -/
theorem IsProperFrontalOn.nhdsWithin_reg_neBot {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hp : IsProperFrontalOn x w U) {p : ℝ²} (hpu : p ∈ U) :
    (𝓝[U \ singularSet x] p).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (hp.2 hpu)

/-- For any open `V ⊆ U` on a proper frontal `(x, w)`, `V \ singularSet x` is dense in `V`. -/
theorem IsProperFrontalOn.subset_closure_diff {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} (hp : IsProperFrontalOn x w U) (hV : IsOpen V) (hVU : V ⊆ U) :
    V ⊆ closure (V \ singularSet x) := by
  intro q hqV
  rw [mem_closure_iff_nhds]
  intro W hW
  have hVW : V ∩ W ∈ 𝓝 q := Filter.inter_mem (hV.mem_nhds hqV) hW
  obtain ⟨r, hrVW, hrreg⟩ := mem_closure_iff_nhds.mp (hp.2 (hVU hqV)) (V ∩ W) hVW
  exact ⟨r, hrVW.2, hrVW.1, hrreg.2⟩

/-! ### 2. Proposition 2.1 (`\label{lim}`): relative curvatures and singular limits -/

/-- **Proposition 2.1(1) (`\label{lim}`)**: on `U \ Σ(x)`, `K_Ω = λ_Ω K` and `H_Ω = λ_Ω H`. -/
theorem relCurv_and_relMeanCurv_eq_mul_on_regular {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U \ singularSet x) :
    tmbRelCurv w q = tmbDensity x w q * tmbGaussCurv x w q ∧
      tmbRelMeanCurv x w q = tmbDensity x w q * tmbMeanCurv x w q := by
  have hlam : tmbDensity x w q ≠ 0 :=
    (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  exact ⟨hw.tmbRelCurv_eq_mul_of_tmbDensity_ne_zero hq.1 hlam,
    hw.tmbRelMeanCurv_eq_mul_of_tmbDensity_ne_zero hq.1 hlam⟩

/-- **Proposition 2.1(2a) (`\label{lim}`)**: on a proper frontal,
`lim_{(u,v) → p, (u,v) ∈ U \ Σ(x)} λ_Ω K = K_Ω(p)`. -/
theorem tendsto_tmbDensity_mul_gaussCurv {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hp : IsProperFrontalOn x w U) {p : ℝ²} (hpu : p ∈ U) :
    Tendsto (fun q ↦ tmbDensity x w q * tmbGaussCurv x w q)
      (𝓝[U \ singularSet x] p) (𝓝 (tmbRelCurv w p)) := by
  have hcont : ContinuousAt (tmbRelCurv w) p :=
    (hp.1.contDiffOn_tmbRelCurv.contDiffAt (hp.1.isOpen.mem_nhds hpu)).continuousAt
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (relCurv_and_relMeanCurv_eq_mul_on_regular hp.1 hq).1

/-- **Proposition 2.1(2b) (`\label{lim}`)**: on a proper frontal,
`lim_{(u,v) → p, (u,v) ∈ U \ Σ(x)} λ_Ω H = H_Ω(p)`. -/
theorem tendsto_tmbDensity_mul_meanCurv {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hp : IsProperFrontalOn x w U) {p : ℝ²} (hpu : p ∈ U) :
    Tendsto (fun q ↦ tmbDensity x w q * tmbMeanCurv x w q)
      (𝓝[U \ singularSet x] p) (𝓝 (tmbRelMeanCurv x w p)) := by
  have hcont : ContinuousAt (tmbRelMeanCurv x w) p :=
    (hp.1.contDiffOn_tmbRelMeanCurv.contDiffAt (hp.1.isOpen.mem_nhds hpu)).continuousAt
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (relCurv_and_relMeanCurv_eq_mul_on_regular hp.1 hq).2

/-! ### 3. Proposition 2.2 (`\label{D}`): fundamental form decomposition & Codazzi relations -/

/-- **Proposition 2.2 (`\label{D}`, part 1)**: `I = Λ_Ω I_Ω Λ_Ωᵀ` and `II = Λ_Ω II_Ω` on `U`. -/
theorem fundamentalForms_decomp {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    ParametricSurface.firstFundForm x q =
        tmbLambda x w q * tmbFirstForm w q * (tmbLambda x w q)ᵀ ∧
      tmbSurfaceSecondForm x w q = tmbLambda x w q * tmbSecondForm w q :=
  ⟨hw.firstFundForm_eq hq, hw.secondFundForm_eq hq⟩

private lemma det_fin2_row_swap_formula (a b c d : ℝ) :
    b * c - a * d = -(a * d - b * c) := by ring

private lemma skew_bilinear_fin2_eq_mul_det (L M : Matrix (Fin 2) (Fin 2) ℝ) :
    (L 1 0 * (M 0 0 * L 0 0 + M 0 1 * L 0 1) + L 1 1 * (M 1 0 * L 0 0 + M 1 1 * L 0 1)) -
      (L 0 0 * (M 0 0 * L 1 0 + M 0 1 * L 1 1) + L 0 1 * (M 1 0 * L 1 0 + M 1 1 * L 1 1)) =
      (M 1 0 - M 0 1) * L.det := by
  rw [Matrix.det_fin_two]; ring

private lemma tmb_mixed_partials_coord_diff {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    let L := tmbLambda x w q
    let dLu := Matrix.of fun i j ↦ partialU (fun r ↦ tmbLambda x w r i j) q
    let dLv := Matrix.of fun i j ↦ partialV (fun r ↦ tmbLambda x w r i j) q
    let dwu := fun j : Fin 2 ↦ partialU (fun r ↦ w r j) q
    let dwv := fun j : Fin 2 ↦ partialV (fun r ↦ w r j) q
    (dLv 0 0 - dLu 1 0) • w q 0 + (dLv 0 1 - dLu 1 1) • w q 1 =
      L 1 0 • dwu 0 + L 1 1 • dwu 1 - (L 0 0 • dwv 0 + L 0 1 • dwv 1) := by
  intro L dLu dLv dwu dwv
  have hx2 : ContDiffAt ℝ 2 x q :=
    (hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq)).of_le (by simp)
  have hschwarz : partialV (partialU x) q = partialU (partialV x) q :=
    (partialU_partialV_eq_partialV_partialU hx2).symm
  have hopen := hw.isOpen.mem_nhds hq
  have hdiff_L (i j : Fin 2) : DifferentiableAt ℝ (fun r ↦ tmbLambda x w r i j) q :=
    ((hw.contDiffOn_tmbLambda_entry i j).contDiffAt hopen).differentiableAt (by simp)
  have hdiff_w (j : Fin 2) : DifferentiableAt ℝ (fun r ↦ w r j) q :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) j).contDiff.contDiffAt.comp q
      (hw.contDiffOn_base.contDiffAt hopen)).differentiableAt (by simp)
  have hu_eq : partialU x =ᶠ[𝓝 q] fun r ↦
      tmbLambda x w r 0 0 • w r 0 + tmbLambda x w r 0 1 • w r 1 :=
    Filter.eventually_of_mem hopen fun r hr ↦ by
      rw [partialU_eq_paramTangent, hw.paramTangent_eq_sum_base hr 0]
  have hv_eq : partialV x =ᶠ[𝓝 q] fun r ↦
      tmbLambda x w r 1 0 • w r 0 + tmbLambda x w r 1 1 • w r 1 :=
    Filter.eventually_of_mem hopen fun r hr ↦ by
      rw [partialV_eq_paramTangent, hw.paramTangent_eq_sum_base hr 1]
  have hpvu : partialV (partialU x) q =
      dLv 0 0 • w q 0 + L 0 0 • dwv 0 + (dLv 0 1 • w q 1 + L 0 1 • dwv 1) := by
    rw [partialV_def, hu_eq.fderiv_eq]
    have hd0 := ((hdiff_L 0 0).hasFDerivAt.smul (hdiff_w 0).hasFDerivAt)
    have hd1 := ((hdiff_L 0 1).hasFDerivAt.smul (hdiff_w 1).hasFDerivAt)
    have hd := hd0.add hd1
    change HasFDerivAt (fun r ↦ tmbLambda x w r 0 0 • w r 0 + tmbLambda x w r 0 1 • w r 1) _ q at hd
    rw [hd.fderiv]
    simp [dLv, L, dwv, partialV_def]; module
  have hpuv : partialU (partialV x) q =
      dLu 1 0 • w q 0 + L 1 0 • dwu 0 + (dLu 1 1 • w q 1 + L 1 1 • dwu 1) := by
    rw [partialU_def, hv_eq.fderiv_eq]
    have hd0 := ((hdiff_L 1 0).hasFDerivAt.smul (hdiff_w 0).hasFDerivAt)
    have hd1 := ((hdiff_L 1 1).hasFDerivAt.smul (hdiff_w 1).hasFDerivAt)
    have hd := hd0.add hd1
    change HasFDerivAt (fun r ↦ tmbLambda x w r 1 0 • w r 0 + tmbLambda x w r 1 1 • w r 1) _ q at hd
    rw [hd.fderiv]
    simp [dLu, L, dwu, partialU_def]; module
  rw [hpvu, hpuv] at hschwarz
  have hlin : (dLv 0 0 • w q 0 + L 0 0 • dwv 0 + (dLv 0 1 • w q 1 + L 0 1 • dwv 1)) -
      (dLu 1 0 • w q 0 + L 1 0 • dwu 0 + (dLu 1 1 • w q 1 + L 1 1 • dwu 1)) = 0 :=
    sub_eq_zero.mpr hschwarz
  calc
    (dLv 0 0 - dLu 1 0) • w q 0 + (dLv 0 1 - dLu 1 1) • w q 1
      = ((dLv 0 0 • w q 0 + L 0 0 • dwv 0 + (dLv 0 1 • w q 1 + L 0 1 • dwv 1)) -
          (dLu 1 0 • w q 0 + L 1 0 • dwu 0 + (dLu 1 1 • w q 1 + L 1 1 • dwu 1))) +
        (L 1 0 • dwu 0 + L 1 1 • dwu 1 - (L 0 0 • dwv 0 + L 0 1 • dwv 1)) := by module
    _ = L 1 0 • dwu 0 + L 1 1 • dwu 1 - (L 0 0 • dwv 0 + L 0 1 • dwv 1) := by
      rw [hlin, zero_add]

private lemma partialV_firstFundForm00_sub_partialU_firstFundForm01 {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) :
    let L := tmbLambda x w q
    let dLu := Matrix.of fun i j ↦ partialU (fun r ↦ tmbLambda x w r i j) q
    let _dLv := Matrix.of fun i j ↦ partialV (fun r ↦ tmbLambda x w r i j) q
    let IΩ := tmbFirstForm w q
    let row0 : Fin 2 → ℝ := fun j ↦ L 0 j
    let row1 : Fin 2 → ℝ := fun j ↦ L 1 j
    let drow0u : Fin 2 → ℝ := fun j ↦ dLu 0 j
    let drow1u : Fin 2 → ℝ := fun j ↦ dLu 1 j
    (drow0u ⬝ᵥ (IΩ *ᵥ row1) - row0 ⬝ᵥ (IΩ *ᵥ drow1u)) +
      (partialV (fun r ↦ ParametricSurface.firstFundForm x r 0 0) q -
        partialU (fun r ↦ ParametricSurface.firstFundForm x r 0 1) q) =
      (inner ℝ (partialU (fun r ↦ w r 1) q) (w q 0) -
        inner ℝ (partialU (fun r ↦ w r 0) q) (w q 1)) * tmbDensity x w q := by
  intro L dLu dLv IΩ row0 row1 drow0u drow1u
  have hopen := hw.isOpen.mem_nhds hq
  have hdiff_L (i j : Fin 2) : DifferentiableAt ℝ (fun r ↦ tmbLambda x w r i j) q :=
    ((hw.contDiffOn_tmbLambda_entry i j).contDiffAt hopen).differentiableAt (by simp)
  have hdiff_I (i j : Fin 2) : DifferentiableAt ℝ (fun r ↦ tmbFirstForm w r i j) q :=
    ((hw.contDiffOn_tmbFirstForm_entry i j).contDiffAt hopen).differentiableAt (by simp)
  have hdiff_w (j : Fin 2) : DifferentiableAt ℝ (fun r ↦ w r j) q :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) j).contDiff.contDiffAt.comp q
      (hw.contDiffOn_base.contDiffAt hopen)).differentiableAt (by simp)
  have hEv : partialV (fun r ↦ ParametricSurface.firstFundForm x r 0 0) q =
      2 * (L 0 0 * (IΩ 0 0 * dLv 0 0 + IΩ 0 1 * dLv 0 1) +
        L 0 1 * (IΩ 1 0 * dLv 0 0 + IΩ 1 1 * dLv 0 1)) +
      (L 0 0 ^ 2 * partialV (fun r ↦ tmbFirstForm w r 0 0) q +
        2 * L 0 0 * L 0 1 * partialV (fun r ↦ tmbFirstForm w r 0 1) q +
        L 0 1 ^ 2 * partialV (fun r ↦ tmbFirstForm w r 1 1) q) := by
    have heq : (fun r ↦ ParametricSurface.firstFundForm x r 0 0) =ᶠ[𝓝 q] fun r ↦
        tmbLambda x w r 0 0 ^ 2 * tmbFirstForm w r 0 0 +
          2 * tmbLambda x w r 0 0 * tmbLambda x w r 0 1 * tmbFirstForm w r 0 1 +
          tmbLambda x w r 0 1 ^ 2 * tmbFirstForm w r 1 1 :=
      Filter.eventually_of_mem hopen fun r hr ↦ by
        dsimp only
        rw [hw.firstFundForm_eq hr]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        rw [(tmbFirstForm_isSymm w r).apply 0 1]; ring
    rw [partialV_def, heq.fderiv_eq]
    have hd := ((((hdiff_L 0 0).hasFDerivAt.pow 2).fun_mul (hdiff_I 0 0).hasFDerivAt).add
      ((((hdiff_L 0 0).hasFDerivAt.const_mul (2 : ℝ)).fun_mul
        (hdiff_L 0 1).hasFDerivAt).fun_mul (hdiff_I 0 1).hasFDerivAt)).add
      (((hdiff_L 0 1).hasFDerivAt.pow 2).fun_mul (hdiff_I 1 1).hasFDerivAt)
    change HasFDerivAt (fun r ↦
      tmbLambda x w r 0 0 ^ 2 * tmbFirstForm w r 0 0 +
        2 * tmbLambda x w r 0 0 * tmbLambda x w r 0 1 * tmbFirstForm w r 0 1 +
        tmbLambda x w r 0 1 ^ 2 * tmbFirstForm w r 1 1) _ q at hd
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Matrix.of_apply, ← partialV_def, L, dLv, IΩ]
    rw [(tmbFirstForm_isSymm w q).apply 0 1]; ring
  have hFu : partialU (fun r ↦ ParametricSurface.firstFundForm x r 0 1) q =
      (dLu 0 0 * (IΩ 0 0 * L 1 0 + IΩ 0 1 * L 1 1) +
        dLu 0 1 * (IΩ 1 0 * L 1 0 + IΩ 1 1 * L 1 1)) +
      (L 0 0 * (IΩ 0 0 * dLu 1 0 + IΩ 0 1 * dLu 1 1) +
        L 0 1 * (IΩ 1 0 * dLu 1 0 + IΩ 1 1 * dLu 1 1)) +
      (L 0 0 * L 1 0 * partialU (fun r ↦ tmbFirstForm w r 0 0) q +
        (L 0 0 * L 1 1 + L 0 1 * L 1 0) * partialU (fun r ↦ tmbFirstForm w r 0 1) q +
        L 0 1 * L 1 1 * partialU (fun r ↦ tmbFirstForm w r 1 1) q) := by
    have heq : (fun r ↦ ParametricSurface.firstFundForm x r 0 1) =ᶠ[𝓝 q] fun r ↦
        tmbLambda x w r 0 0 * tmbLambda x w r 1 0 * tmbFirstForm w r 0 0 +
          (tmbLambda x w r 0 0 * tmbLambda x w r 1 1 + tmbLambda x w r 0 1 * tmbLambda x w r 1 0) *
            tmbFirstForm w r 0 1 +
          tmbLambda x w r 0 1 * tmbLambda x w r 1 1 * tmbFirstForm w r 1 1 :=
      Filter.eventually_of_mem hopen fun r hr ↦ by
        dsimp only
        rw [hw.firstFundForm_eq hr]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        rw [(tmbFirstForm_isSymm w r).apply 0 1]; ring
    rw [partialU_def, heq.fderiv_eq]
    have hd := (((((hdiff_L 0 0).hasFDerivAt.fun_mul (hdiff_L 1 0).hasFDerivAt).fun_mul
        (hdiff_I 0 0).hasFDerivAt)).fun_add
      ((((((hdiff_L 0 0).hasFDerivAt.fun_mul (hdiff_L 1 1).hasFDerivAt).fun_add
        ((hdiff_L 0 1).hasFDerivAt.fun_mul (hdiff_L 1 0).hasFDerivAt))).fun_mul
        (hdiff_I 0 1).hasFDerivAt))).fun_add
      ((((hdiff_L 0 1).hasFDerivAt.fun_mul (hdiff_L 1 1).hasFDerivAt).fun_mul
        (hdiff_I 1 1).hasFDerivAt))
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Matrix.of_apply,
      ← partialU_def, L, dLu, IΩ]
    rw [(tmbFirstForm_isSymm w q).apply 0 1]; ring
  have hI_deriv_u (a b : Fin 2) : partialU (fun r ↦ tmbFirstForm w r a b) q =
      inner ℝ (partialU (fun r ↦ w r a) q) (w q b) +
        inner ℝ (w q a) (partialU (fun r ↦ w r b) q) := by
    have hd := (hdiff_w a).hasFDerivAt.inner ℝ (hdiff_w b).hasFDerivAt
    change HasFDerivAt (fun r ↦ tmbFirstForm w r a b) _ q at hd
    rw [partialU_def, hd.fderiv]
    simp [partialU_def, real_inner_comm]; abel
  have hI_deriv_v (a b : Fin 2) : partialV (fun r ↦ tmbFirstForm w r a b) q =
      inner ℝ (partialV (fun r ↦ w r a) q) (w q b) +
        inner ℝ (w q a) (partialV (fun r ↦ w r b) q) := by
    have hd := (hdiff_w a).hasFDerivAt.inner ℝ (hdiff_w b).hasFDerivAt
    change HasFDerivAt (fun r ↦ tmbFirstForm w r a b) _ q at hd
    rw [partialV_def, hd.fderiv]
    simp [partialV_def, real_inner_comm]; abel
  have hmix := tmb_mixed_partials_coord_diff hw hq
  dsimp only at hmix
  have hinner_mix (b : Fin 2) :
      inner ℝ ((tmbLambda x w q 1 0 • partialU (fun r ↦ w r 0) q +
          tmbLambda x w q 1 1 • partialU (fun r ↦ w r 1) q) -
        (tmbLambda x w q 0 0 • partialV (fun r ↦ w r 0) q +
          tmbLambda x w q 0 1 • partialV (fun r ↦ w r 1) q)) (w q b) =
      (Matrix.of (fun i j ↦ partialV (fun r ↦ tmbLambda x w r i j) q) 0 0 -
        Matrix.of (fun i j ↦ partialU (fun r ↦ tmbLambda x w r i j) q) 1 0) * IΩ 0 b +
      (Matrix.of (fun i j ↦ partialV (fun r ↦ tmbLambda x w r i j) q) 0 1 -
        Matrix.of (fun i j ↦ partialU (fun r ↦ tmbLambda x w r i j) q) 1 1) * IΩ 1 b := by
    rw [← hmix, inner_add_left, real_inner_smul_left, real_inner_smul_left]; rfl
  have hm0 := hinner_mix 0
  have hm1 := hinner_mix 1
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, Matrix.of_apply] at hm0 hm1
  have hskew := skew_bilinear_fin2_eq_mul_det (tmbLambda x w q)
    (Matrix.of fun i j ↦ inner ℝ (partialU (fun r ↦ w r i) q) (w q j))
  simp only [Matrix.of_apply] at hskew
  rw [hEv, hFu, hI_deriv_u 0 0, hI_deriv_u 0 1, hI_deriv_u 1 1,
    hI_deriv_v 0 0, hI_deriv_v 0 1, hI_deriv_v 1 1]
  simp only [row0, row1, drow0u, drow1u, dotProduct, Matrix.mulVec, Fin.sum_univ_two, L, dLu, dLv,
    Matrix.of_apply]
  rw [real_inner_comm (partialU (fun r ↦ w r 0) q) (w q 0),
    real_inner_comm (partialU (fun r ↦ w r 1) q) (w q 0),
    real_inner_comm (partialU (fun r ↦ w r 1) q) (w q 1),
    real_inner_comm (partialV (fun r ↦ w r 0) q) (w q 0),
    real_inner_comm (partialV (fun r ↦ w r 1) q) (w q 0),
    real_inner_comm (partialV (fun r ↦ w r 1) q) (w q 1)]
  have hI01 : IΩ 0 1 = IΩ 1 0 := ((tmbFirstForm_isSymm w q).apply 0 1).symm
  have hI00 : IΩ 0 0 = inner ℝ (w q 0) (w q 0) := rfl
  have hI10 : IΩ 1 0 = inner ℝ (w q 1) (w q 0) := rfl
  have hI11 : IΩ 1 1 = inner ℝ (w q 1) (w q 1) := rfl
  rw [hI00, hI10] at hm0
  rw [hI01, hI10, hI11] at hm1
  rw [hI01, hI00, hI10, hI11]
  rw [tmbDensity_def]
  linear_combination -2 * tmbLambda x w q 0 0 * hm0 - 2 * tmbLambda x w q 0 1 * hm1 + hskew

/-- **Proposition 2.2 (`\label{D}`, first Codazzi equation)**:
`Λ_{(1)u} I_Ω Λ_{(2)}ᵀ - Λ_{(1)} I_Ω Λ_{(2)u}ᵀ + E_v - F_u ∈ 𝔗_Ω(U)`. -/
theorem codazzi_tmb_first_mem_ideal {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) :
    InPrincipalIdealOn (fun q ↦
      let L := tmbLambda x w q
      let dLu := Matrix.of fun i j ↦ partialU (fun r ↦ tmbLambda x w r i j) q
      let IΩ := tmbFirstForm w q
      ((fun j ↦ dLu 0 j) ⬝ᵥ (IΩ *ᵥ fun j ↦ L 1 j) -
        (fun j ↦ L 0 j) ⬝ᵥ (IΩ *ᵥ fun j ↦ dLu 1 j)) +
      (partialV (fun r ↦ ParametricSurface.firstFundForm x r 0 0) q -
        partialU (fun r ↦ ParametricSurface.firstFundForm x r 0 1) q))
      (tmbDensity x w) U := by
  refine ⟨fun q ↦ inner ℝ (partialU (fun r ↦ w r 1) q) (w q 0) -
    inner ℝ (partialU (fun r ↦ w r 0) q) (w q 1), ?_, fun q hq ↦
    partialV_firstFundForm00_sub_partialU_firstFundForm01 hw hq⟩
  have hw0 : ContDiffOn ℝ ∞ (fun r ↦ w r 0) U := fun q hq ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) 0).contDiff.contDiffAt.comp q
      (hw.contDiffOn_base.contDiffAt (hw.isOpen.mem_nhds hq))).contDiffWithinAt
  have hw1 : ContDiffOn ℝ ∞ (fun r ↦ w r 1) U := fun q hq ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) 1).contDiff.contDiffAt.comp q
      (hw.contDiffOn_base.contDiffAt (hw.isOpen.mem_nhds hq))).contDiffWithinAt
  have hdu0 : ContDiffOn ℝ ∞ (partialU fun r ↦ w r 0) U := fun q hq ↦
    (((hw0.contDiffAt (hw.isOpen.mem_nhds hq)).fderiv_right (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hdu1 : ContDiffOn ℝ ∞ (partialU fun r ↦ w r 1) U := fun q hq ↦
    (((hw1.contDiffAt (hw.isOpen.mem_nhds hq)).fderiv_right (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  exact (hdu1.inner ℝ hw0).sub (hdu0.inner ℝ hw1)

private lemma partialV_firstFundForm01_sub_partialU_firstFundForm11 {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²}
    (hq : q ∈ U) :
    let L := tmbLambda x w q
    let dLv := Matrix.of fun i j ↦ partialV (fun r ↦ tmbLambda x w r i j) q
    let IΩ := tmbFirstForm w q
    let row0 : Fin 2 → ℝ := fun j ↦ L 0 j
    let row1 : Fin 2 → ℝ := fun j ↦ L 1 j
    let drow0v : Fin 2 → ℝ := fun j ↦ dLv 0 j
    let drow1v : Fin 2 → ℝ := fun j ↦ dLv 1 j
    (drow0v ⬝ᵥ (IΩ *ᵥ row1) - row0 ⬝ᵥ (IΩ *ᵥ drow1v)) +
      (partialV (fun r ↦ ParametricSurface.firstFundForm x r 0 1) q -
        partialU (fun r ↦ ParametricSurface.firstFundForm x r 1 1) q) =
      (inner ℝ (partialV (fun r ↦ w r 1) q) (w q 0) -
        inner ℝ (partialV (fun r ↦ w r 0) q) (w q 1)) * tmbDensity x w q := by
  intro L dLv IΩ row0 row1 drow0v drow1v
  have hopen := hw.isOpen.mem_nhds hq
  have hdiff_L (i j : Fin 2) : DifferentiableAt ℝ (fun r ↦ tmbLambda x w r i j) q :=
    ((hw.contDiffOn_tmbLambda_entry i j).contDiffAt hopen).differentiableAt (by simp)
  have hdiff_I (i j : Fin 2) : DifferentiableAt ℝ (fun r ↦ tmbFirstForm w r i j) q :=
    ((hw.contDiffOn_tmbFirstForm_entry i j).contDiffAt hopen).differentiableAt (by simp)
  have hdiff_w (j : Fin 2) : DifferentiableAt ℝ (fun r ↦ w r j) q :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) j).contDiff.contDiffAt.comp q
      (hw.contDiffOn_base.contDiffAt hopen)).differentiableAt (by simp)
  have hFv : partialV (fun r ↦ ParametricSurface.firstFundForm x r 0 1) q =
      (dLv 0 0 * (IΩ 0 0 * L 1 0 + IΩ 0 1 * L 1 1) +
        dLv 0 1 * (IΩ 1 0 * L 1 0 + IΩ 1 1 * L 1 1)) +
      (L 0 0 * (IΩ 0 0 * dLv 1 0 + IΩ 0 1 * dLv 1 1) +
        L 0 1 * (IΩ 1 0 * dLv 1 0 + IΩ 1 1 * dLv 1 1)) +
      (L 0 0 * L 1 0 * partialV (fun r ↦ tmbFirstForm w r 0 0) q +
        (L 0 0 * L 1 1 + L 0 1 * L 1 0) * partialV (fun r ↦ tmbFirstForm w r 0 1) q +
        L 0 1 * L 1 1 * partialV (fun r ↦ tmbFirstForm w r 1 1) q) := by
    have heq : (fun r ↦ ParametricSurface.firstFundForm x r 0 1) =ᶠ[𝓝 q] fun r ↦
        tmbLambda x w r 0 0 * tmbLambda x w r 1 0 * tmbFirstForm w r 0 0 +
          (tmbLambda x w r 0 0 * tmbLambda x w r 1 1 + tmbLambda x w r 0 1 * tmbLambda x w r 1 0) *
            tmbFirstForm w r 0 1 +
          tmbLambda x w r 0 1 * tmbLambda x w r 1 1 * tmbFirstForm w r 1 1 :=
      Filter.eventually_of_mem hopen fun r hr ↦ by
        dsimp only
        rw [hw.firstFundForm_eq hr]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        rw [(tmbFirstForm_isSymm w r).apply 0 1]; ring
    rw [partialV_def, heq.fderiv_eq]
    have hd := (((((hdiff_L 0 0).hasFDerivAt.fun_mul (hdiff_L 1 0).hasFDerivAt).fun_mul
        (hdiff_I 0 0).hasFDerivAt)).fun_add
      ((((((hdiff_L 0 0).hasFDerivAt.fun_mul (hdiff_L 1 1).hasFDerivAt).fun_add
        ((hdiff_L 0 1).hasFDerivAt.fun_mul (hdiff_L 1 0).hasFDerivAt))).fun_mul
        (hdiff_I 0 1).hasFDerivAt))).fun_add
      ((((hdiff_L 0 1).hasFDerivAt.fun_mul (hdiff_L 1 1).hasFDerivAt).fun_mul
        (hdiff_I 1 1).hasFDerivAt))
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Matrix.of_apply,
      ← partialV_def, L, dLv, IΩ]
    rw [(tmbFirstForm_isSymm w q).apply 0 1]; ring
  have hGu : partialU (fun r ↦ ParametricSurface.firstFundForm x r 1 1) q =
      2 * (L 1 0 * (IΩ 0 0 * partialU (fun r ↦ tmbLambda x w r 1 0) q +
          IΩ 0 1 * partialU (fun r ↦ tmbLambda x w r 1 1) q) +
        L 1 1 * (IΩ 1 0 * partialU (fun r ↦ tmbLambda x w r 1 0) q +
          IΩ 1 1 * partialU (fun r ↦ tmbLambda x w r 1 1) q)) +
      (L 1 0 ^ 2 * partialU (fun r ↦ tmbFirstForm w r 0 0) q +
        2 * L 1 0 * L 1 1 * partialU (fun r ↦ tmbFirstForm w r 0 1) q +
        L 1 1 ^ 2 * partialU (fun r ↦ tmbFirstForm w r 1 1) q) := by
    have heq : (fun r ↦ ParametricSurface.firstFundForm x r 1 1) =ᶠ[𝓝 q] fun r ↦
        tmbLambda x w r 1 0 ^ 2 * tmbFirstForm w r 0 0 +
          2 * tmbLambda x w r 1 0 * tmbLambda x w r 1 1 * tmbFirstForm w r 0 1 +
          tmbLambda x w r 1 1 ^ 2 * tmbFirstForm w r 1 1 :=
      Filter.eventually_of_mem hopen fun r hr ↦ by
        dsimp only
        rw [hw.firstFundForm_eq hr]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        rw [(tmbFirstForm_isSymm w r).apply 0 1]; ring
    rw [partialU_def, heq.fderiv_eq]
    have hd := ((((hdiff_L 1 0).hasFDerivAt.pow 2).fun_mul (hdiff_I 0 0).hasFDerivAt).add
      ((((hdiff_L 1 0).hasFDerivAt.const_mul (2 : ℝ)).fun_mul
        (hdiff_L 1 1).hasFDerivAt).fun_mul (hdiff_I 0 1).hasFDerivAt)).add
      (((hdiff_L 1 1).hasFDerivAt.pow 2).fun_mul (hdiff_I 1 1).hasFDerivAt)
    change HasFDerivAt (fun r ↦
      tmbLambda x w r 1 0 ^ 2 * tmbFirstForm w r 0 0 +
        2 * tmbLambda x w r 1 0 * tmbLambda x w r 1 1 * tmbFirstForm w r 0 1 +
        tmbLambda x w r 1 1 ^ 2 * tmbFirstForm w r 1 1) _ q at hd
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← partialU_def, L, IΩ]
    rw [(tmbFirstForm_isSymm w q).apply 0 1]; ring
  have hI_deriv_u (a b : Fin 2) : partialU (fun r ↦ tmbFirstForm w r a b) q =
      inner ℝ (partialU (fun r ↦ w r a) q) (w q b) +
        inner ℝ (w q a) (partialU (fun r ↦ w r b) q) := by
    have hd := (hdiff_w a).hasFDerivAt.inner ℝ (hdiff_w b).hasFDerivAt
    change HasFDerivAt (fun r ↦ tmbFirstForm w r a b) _ q at hd
    rw [partialU_def, hd.fderiv]
    simp [partialU_def, real_inner_comm]; abel
  have hI_deriv_v (a b : Fin 2) : partialV (fun r ↦ tmbFirstForm w r a b) q =
      inner ℝ (partialV (fun r ↦ w r a) q) (w q b) +
        inner ℝ (w q a) (partialV (fun r ↦ w r b) q) := by
    have hd := (hdiff_w a).hasFDerivAt.inner ℝ (hdiff_w b).hasFDerivAt
    change HasFDerivAt (fun r ↦ tmbFirstForm w r a b) _ q at hd
    rw [partialV_def, hd.fderiv]
    simp [partialV_def, real_inner_comm]; abel
  have hmix := tmb_mixed_partials_coord_diff hw hq
  dsimp only at hmix
  have hinner_mix (b : Fin 2) :
      inner ℝ ((tmbLambda x w q 1 0 • partialU (fun r ↦ w r 0) q +
          tmbLambda x w q 1 1 • partialU (fun r ↦ w r 1) q) -
        (tmbLambda x w q 0 0 • partialV (fun r ↦ w r 0) q +
          tmbLambda x w q 0 1 • partialV (fun r ↦ w r 1) q)) (w q b) =
      (Matrix.of (fun i j ↦ partialV (fun r ↦ tmbLambda x w r i j) q) 0 0 -
        Matrix.of (fun i j ↦ partialU (fun r ↦ tmbLambda x w r i j) q) 1 0) * IΩ 0 b +
      (Matrix.of (fun i j ↦ partialV (fun r ↦ tmbLambda x w r i j) q) 0 1 -
        Matrix.of (fun i j ↦ partialU (fun r ↦ tmbLambda x w r i j) q) 1 1) * IΩ 1 b := by
    rw [← hmix, inner_add_left, real_inner_smul_left, real_inner_smul_left]; rfl
  have hm0 := hinner_mix 0
  have hm1 := hinner_mix 1
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, Matrix.of_apply] at hm0 hm1
  have hskew := skew_bilinear_fin2_eq_mul_det (tmbLambda x w q)
    (Matrix.of fun i j ↦ inner ℝ (partialV (fun r ↦ w r i) q) (w q j))
  simp only [Matrix.of_apply] at hskew
  rw [hFv, hGu, hI_deriv_u 0 0, hI_deriv_u 0 1, hI_deriv_u 1 1,
    hI_deriv_v 0 0, hI_deriv_v 0 1, hI_deriv_v 1 1]
  simp only [row0, row1, drow0v, drow1v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, L, dLv,
    Matrix.of_apply]
  rw [real_inner_comm (partialU (fun r ↦ w r 0) q) (w q 0),
    real_inner_comm (partialU (fun r ↦ w r 1) q) (w q 0),
    real_inner_comm (partialU (fun r ↦ w r 1) q) (w q 1),
    real_inner_comm (partialV (fun r ↦ w r 0) q) (w q 0),
    real_inner_comm (partialV (fun r ↦ w r 1) q) (w q 0),
    real_inner_comm (partialV (fun r ↦ w r 1) q) (w q 1)]
  have hI01 : IΩ 0 1 = IΩ 1 0 := ((tmbFirstForm_isSymm w q).apply 0 1).symm
  have hI00 : IΩ 0 0 = inner ℝ (w q 0) (w q 0) := rfl
  have hI10 : IΩ 1 0 = inner ℝ (w q 1) (w q 0) := rfl
  have hI11 : IΩ 1 1 = inner ℝ (w q 1) (w q 1) := rfl
  rw [hI00, hI10] at hm0
  rw [hI01, hI10, hI11] at hm1
  rw [hI01, hI00, hI10, hI11]
  rw [tmbDensity_def]
  linear_combination -2 * tmbLambda x w q 1 0 * hm0 - 2 * tmbLambda x w q 1 1 * hm1 + hskew

/-- **Proposition 2.2 (`\label{D}`, second Codazzi equation)**:
`Λ_{(1)v} I_Ω Λ_{(2)}ᵀ - Λ_{(1)} I_Ω Λ_{(2)v}ᵀ + F_v - G_u ∈ 𝔗_Ω(U)`. -/
theorem codazzi_tmb_second_mem_ideal {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) :
    InPrincipalIdealOn (fun q ↦
      let L := tmbLambda x w q
      let dLv := Matrix.of fun i j ↦ partialV (fun r ↦ tmbLambda x w r i j) q
      let IΩ := tmbFirstForm w q
      ((fun j ↦ dLv 0 j) ⬝ᵥ (IΩ *ᵥ fun j ↦ L 1 j) -
        (fun j ↦ L 0 j) ⬝ᵥ (IΩ *ᵥ fun j ↦ dLv 1 j)) +
      (partialV (fun r ↦ ParametricSurface.firstFundForm x r 0 1) q -
        partialU (fun r ↦ ParametricSurface.firstFundForm x r 1 1) q))
      (tmbDensity x w) U := by
  refine ⟨fun q ↦ inner ℝ (partialV (fun r ↦ w r 1) q) (w q 0) -
    inner ℝ (partialV (fun r ↦ w r 0) q) (w q 1), ?_, fun q hq ↦
    partialV_firstFundForm01_sub_partialU_firstFundForm11 hw hq⟩
  have hw0 : ContDiffOn ℝ ∞ (fun r ↦ w r 0) U := fun q hq ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) 0).contDiff.contDiffAt.comp q
      (hw.contDiffOn_base.contDiffAt (hw.isOpen.mem_nhds hq))).contDiffWithinAt
  have hw1 : ContDiffOn ℝ ∞ (fun r ↦ w r 1) U := fun q hq ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) 1).contDiff.contDiffAt.comp q
      (hw.contDiffOn_base.contDiffAt (hw.isOpen.mem_nhds hq))).contDiffWithinAt
  have hdv0 : ContDiffOn ℝ ∞ (partialV fun r ↦ w r 0) U := fun q hq ↦
    (((hw0.contDiffAt (hw.isOpen.mem_nhds hq)).fderiv_right (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hdv1 : ContDiffOn ℝ ∞ (partialV fun r ↦ w r 1) U := fun q hq ↦
    (((hw1.contDiffAt (hw.isOpen.mem_nhds hq)).fderiv_right (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  exact (hdv1.inner ℝ hw0).sub (hdv0.inner ℝ hw1)

/-! ### 4. Proposition 2.3 (`\label{wft}`) and Corollary 2.1 (`\label{wf}`) -/

private lemma det_eq_zero_of_trace_adj_eq_zero {A B G : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G.PosDef) (hA0 : A ≠ 0) (hdA : A.det = 0) (hsym : (A * G * Bᵀ).IsSymm)
    (htr : (B * A.adjugate).trace = 0) : B.det = 0 := by
  have hsym_eq : A * G * Bᵀ = B * G * Aᵀ := by
    have ht := hsym.eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hG.isHermitian.isSymm).eq] at ht
    simpa only [Matrix.mul_assoc] using ht.symm
  have hrow_or : (A 0 0 ≠ 0 ∨ A 0 1 ≠ 0) ∨
      ((A 0 0 = 0 ∧ A 0 1 = 0) ∧ (A 1 0 ≠ 0 ∨ A 1 1 ≠ 0)) := by
    by_cases hr0 : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0
    · exact Or.inl hr0
    · push Not at hr0
      refine Or.inr ⟨hr0, ?_⟩
      by_contra hr1; push Not at hr1; apply hA0
      ext i j; fin_cases i <;> fin_cases j <;> [exact hr0.1; exact hr0.2; exact hr1.1; exact hr1.2]
  rcases hrow_or with hr0 | ⟨hr0, hr1⟩
  · have hcross : A 0 0 * A 1 1 = A 0 1 * A 1 0 := by
      rw [Matrix.det_fin_two] at hdA; linarith
    let v0 : Fin 2 → ℝ := ![-A 0 1, A 0 0]
    have hv0_ne : v0 ≠ 0 := by
      intro hz
      rcases hr0 with h0 | h1
      · exact h0 (by simpa [v0] using congrFun hz 1)
      · have : -A 0 1 = 0 := by simpa [v0] using congrFun hz 0
        exact h1 (neg_eq_zero.mp this)
    have hAv0 : A *ᵥ v0 = 0 := by
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v0]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v0]; linarith
    have hkerA : ∀ w : Fin 2 → ℝ, A *ᵥ w = 0 → ∃ t : ℝ, w = t • v0 := by
      intro w hw
      have hw0 : A 0 0 * w 0 + A 0 1 * w 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw 0
      rcases hr0 with h0 | h1
      · refine ⟨w 1 / A 0 0, funext fun i ↦ ?_⟩
        fin_cases i
        · have : A 0 0 * w 0 = -A 0 1 * w 1 := by linarith
          simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, v0,
            Matrix.cons_val_zero]
          field_simp [h0]; linarith
        · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, v0,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [h0]
      · refine ⟨-w 0 / A 0 1, funext fun i ↦ ?_⟩
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, v0,
            Matrix.cons_val_zero]
          field_simp [h1]
        · have : A 0 1 * w 1 = -A 0 0 * w 0 := by linarith
          simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, v0,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [h1]; linarith
    have hBv0_orth : ∀ c : Fin 2 → ℝ, Aᵀ *ᵥ c = 0 → (Bᵀ *ᵥ c) ⬝ᵥ v0 = 0 := by
      intro c hc
      have hc0 : A 0 0 * c 0 + A 1 0 * c 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
      have hc1 : A 0 1 * c 0 + A 1 1 * c 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
      have htr' : B 0 0 * A 1 1 - B 0 1 * A 1 0 - B 1 0 * A 0 1 + B 1 1 * A 0 0 = 0 := by
        have h1 : B 0 0 * A 1 1 + -(B 0 1 * A 1 0) + (-(B 1 0 * A 0 1) + B 1 1 * A 0 0) = 0 := by
          simpa [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Fin.sum_univ_two] using htr
        linarith
      have hdot : (Bᵀ *ᵥ c) ⬝ᵥ v0 =
          (B 0 0 * c 0 + B 1 0 * c 1) * (-A 0 1) + (B 0 1 * c 0 + B 1 1 * c 1) * A 0 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v0]
      rw [hdot]
      rcases hr0 with h0 | h1
      · have hmul0 : A 0 0 * ((B 0 0 * c 0 + B 1 0 * c 1) * (-A 0 1) +
            (B 0 1 * c 0 + B 1 1 * c 1) * A 0 0) = 0 := by
          linear_combination c 1 * A 0 0 * htr' - c 1 * B 0 0 * hcross +
            (B 0 0 * (-A 0 1) + B 0 1 * A 0 0) * hc0
        exact (mul_eq_zero.mp hmul0).resolve_left h0
      · have hmul1 : A 0 1 * ((B 0 0 * c 0 + B 1 0 * c 1) * (-A 0 1) +
            (B 0 1 * c 0 + B 1 1 * c 1) * A 0 0) = 0 := by
          linear_combination c 1 * A 0 1 * htr' - c 1 * B 0 1 * hcross +
            (B 0 0 * (-A 0 1) + B 0 1 * A 0 0) * hc1
        exact (mul_eq_zero.mp hmul1).resolve_left h1
    have hkerA_T : ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ Aᵀ *ᵥ c = 0 := by
      rcases hr0 with h0 | h1
      · refine ⟨![-A 1 0 / A 0 0, 1], fun hz ↦ by
          have := congrFun hz 1; norm_num at this, ?_⟩
        ext j; fin_cases j
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [h0]; ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [h0]; linarith
      · refine ⟨![-A 1 1 / A 0 1, 1], fun hz ↦ by
          have := congrFun hz 1; norm_num at this, ?_⟩
        ext j; fin_cases j
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [h1]; linarith
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [h1]; ring
    obtain ⟨c, hc_ne, hAc⟩ := hkerA_T
    have hAG : A *ᵥ (G *ᵥ (Bᵀ *ᵥ c)) = 0 := by
      have hmul : A *ᵥ (G *ᵥ (Bᵀ *ᵥ c)) = B *ᵥ (G *ᵥ (Aᵀ *ᵥ c)) := by
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hsym_eq]
      rw [hmul, hAc, Matrix.mulVec_zero, Matrix.mulVec_zero]
    obtain ⟨t, ht⟩ := hkerA (G *ᵥ (Bᵀ *ᵥ c)) hAG
    have hquad : (Bᵀ *ᵥ c) ⬝ᵥ (G *ᵥ (Bᵀ *ᵥ c)) = 0 := by
      rw [ht, dotProduct_smul, hBv0_orth c hAc, smul_zero]
    have hBc0 : Bᵀ *ᵥ c = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct (star (Bᵀ *ᵥ c)) (G *ᵥ (Bᵀ *ᵥ c)) :=
        Matrix.PosDef.dotProduct_mulVec_pos hG hne
      simp only [star_trivial] at hpos
      linarith
    rw [← Matrix.det_transpose]
    exact (Matrix.exists_mulVec_eq_zero_iff).mp ⟨c, hc_ne, hBc0⟩
  · let v0 : Fin 2 → ℝ := ![-A 1 1, A 1 0]
    have hAv0 : A *ᵥ v0 = 0 := by
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v0, hr0.1, hr0.2]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v0]; ring
    have hkerA : ∀ w : Fin 2 → ℝ, A *ᵥ w = 0 → ∃ t : ℝ, w = t • v0 := by
      intro w hw
      have hw1 : A 1 0 * w 0 + A 1 1 * w 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw 1
      rcases hr1 with h0 | h1
      · refine ⟨w 1 / A 1 0, funext fun i ↦ ?_⟩
        fin_cases i
        · have : A 1 0 * w 0 = -A 1 1 * w 1 := by linarith
          simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, v0,
            Matrix.cons_val_zero]
          field_simp [h0]; linarith
        · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, v0,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [h0]
      · refine ⟨-w 0 / A 1 1, funext fun i ↦ ?_⟩
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, v0,
            Matrix.cons_val_zero]
          field_simp [h1]
        · have : A 1 1 * w 1 = -A 1 0 * w 0 := by linarith
          simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, v0,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [h1]; linarith
    let c : Fin 2 → ℝ := ![1, 0]
    have hc_ne : c ≠ 0 := fun hz ↦ by have := congrFun hz 0; norm_num [c] at this
    have hAc : Aᵀ *ᵥ c = 0 := by
      ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, hr0.1, hr0.2]
    have hBv0_orth : (Bᵀ *ᵥ c) ⬝ᵥ v0 = 0 := by
      have htr' : -B 0 1 * A 1 0 + B 0 0 * A 1 1 = 0 := by
        have h1 : B 0 0 * A 1 1 + -(B 0 1 * A 1 0) = 0 := by
          simpa [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Fin.sum_univ_two, hr0.1, hr0.2] using htr
        linarith
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, v0]
      linarith
    have hAG : A *ᵥ (G *ᵥ (Bᵀ *ᵥ c)) = 0 := by
      have hmul : A *ᵥ (G *ᵥ (Bᵀ *ᵥ c)) = B *ᵥ (G *ᵥ (Aᵀ *ᵥ c)) := by
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hsym_eq]
      rw [hmul, hAc, Matrix.mulVec_zero, Matrix.mulVec_zero]
    obtain ⟨t, ht⟩ := hkerA (G *ᵥ (Bᵀ *ᵥ c)) hAG
    have hquad : (Bᵀ *ᵥ c) ⬝ᵥ (G *ᵥ (Bᵀ *ᵥ c)) = 0 := by
      rw [ht, dotProduct_smul, hBv0_orth, smul_zero]
    have hBc0 : Bᵀ *ᵥ c = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct (star (Bᵀ *ᵥ c)) (G *ᵥ (Bᵀ *ᵥ c)) :=
        Matrix.PosDef.dotProduct_mulVec_pos hG hne
      simp only [star_trivial] at hpos
      linarith
    rw [← Matrix.det_transpose]
    exact (Matrix.exists_mulVec_eq_zero_iff).mp ⟨c, hc_ne, hBc0⟩

/-- **Proposition 2.3(1) (`\label{wft}`)**: at a singular point `p ∈ Σ(x) ∩ U`, `x` is a wave
front on an open neighborhood `V ⊆ U` of `p` with `rank(Dx(p)) = 1` if and only if
`H_Ω(p) ≠ 0`. -/
theorem isFrontNear_rankOne_iff {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {p : ℝ²} (hpu : p ∈ U)
    (hsing : IsSingularPoint x p) :
    (∃ V : Set ℝ², IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IsFrontOn x (tmbNormal w) V ∧
      IsRankOneSingularPoint x p) ↔ tmbRelMeanCurv x w p ≠ 0 := by
  have hlam0 : tmbDensity x w p = 0 :=
    (hw.signedAreaDensity_eq_zero_iff hpu).mp
      ((hw.isFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero hpu).mp hsing)
  refine ⟨fun ⟨V, _, hpV, _, hfront, hr1⟩ ↦ ?_, fun hHne ↦ ?_⟩
  · have himm : ∀ v : ℝ², fderiv ℝ x p v = 0 → fderiv ℝ (tmbNormal w) p v = 0 → v = 0 :=
      fun v h1 h2 ↦ hfront.legendrian_immersion hpV h1 h2
    have hdisj := (hw.legendrian_at_iff_of_tmbDensity_eq_zero hpu hlam0).mp himm
    rcases hdisj with hKne | hHne
    · intro hH0
      have hLne : tmbLambda x w p ≠ 0 :=
        fun hL0 ↦ hr1.2 ((isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw hpu).mpr hL0)
      have hII_sym : (tmbLambda x w p * tmbFirstForm w p * (tmbMu w p)ᵀ).IsSymm := by
        rw [Matrix.mul_assoc, hw.tmbFirstForm_mul_tmbMu_transpose hpu, Matrix.mul_neg,
          ← hw.secondFundForm_eq hpu]
        exact (hw.tmbSurfaceSecondForm_isSymm hpu).neg
      have htr0 : (tmbMu w p * (tmbLambda x w p).adjugate).trace = 0 := by
        simpa [tmbRelMeanCurv_def, tmbWeingarten_def] using hH0
      exact hKne (det_eq_zero_of_trace_adj_eq_zero (hw.tmbFirstForm_posDef hpu) hLne hlam0
        hII_sym htr0)
    · exact hHne
  · have hr1 : IsRankOneSingularPoint x p := by
      refine ⟨hsing, fun h0 ↦ ?_⟩
      have hL0 := (isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw hpu).mp h0
      simp [tmbRelMeanCurv_def, tmbWeingarten_def, hL0] at hHne
    have hcontH : ContinuousAt (tmbRelMeanCurv x w) p :=
      (hw.contDiffOn_tmbRelMeanCurv.contDiffAt (hw.isOpen.mem_nhds hpu)).continuousAt
    obtain ⟨W, hW_nhds, hW_ne⟩ := Metric.mem_nhds_iff.mp (hcontH.eventually_ne hHne)
    let V := U ∩ Metric.ball p W
    refine ⟨V, hw.isOpen.inter Metric.isOpen_ball, ⟨hpu, Metric.mem_ball_self hW_nhds⟩,
      inter_subset_left, ⟨⟨hw.isOpen.inter Metric.isOpen_ball, hw.contDiffOn_surface.mono
        inter_subset_left, hw.contDiffOn_tmbNormal.mono inter_subset_left,
        fun q hq ↦ hw.isFrontalOn.2.2.2 q hq.1⟩, ?_⟩, hr1⟩
    intro q hq v hfv hnv
    by_cases hlamq : tmbDensity x w q = 0
    · exact ((hw.legendrian_at_iff_of_tmbDensity_eq_zero hq.1 hlamq).mpr
        (Or.inr (hW_ne hq.2))) v hfv hnv
    · have hinj : Injective (fderiv ℝ x q) := Classical.not_not.mp
        ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mpr hlamq).2
      exact hinj (hfv.trans (map_zero _).symm)

/-- **Proposition 2.3(2) (`\label{wft}`)**: at a singular point `p ∈ Σ(x) ∩ U`, `x` is a wave
front on an open neighborhood `V ⊆ U` of `p` with `rank(Dx(p)) = 0` if and only if
`H_Ω(p) = 0` and `K_Ω(p) ≠ 0`. -/
theorem isFrontNear_rankZero_iff {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {p : ℝ²} (hpu : p ∈ U)
    (hsing : IsSingularPoint x p) :
    (∃ V : Set ℝ², IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IsFrontOn x (tmbNormal w) V ∧
      IsRankZeroSingularPoint x p) ↔ tmbRelMeanCurv x w p = 0 ∧ tmbRelCurv w p ≠ 0 := by
  have hlam0 : tmbDensity x w p = 0 :=
    (hw.signedAreaDensity_eq_zero_iff hpu).mp
      ((hw.isFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero hpu).mp hsing)
  refine ⟨fun ⟨V, _, hpV, _, hfront, hr0⟩ ↦ ?_, fun ⟨hH0, hKne⟩ ↦ ?_⟩
  · have hL0 := (isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw hpu).mp hr0
    have hH0 : tmbRelMeanCurv x w p = 0 := by
      simp [tmbRelMeanCurv_def, tmbWeingarten_def, hL0]
    have himm : ∀ v : ℝ², fderiv ℝ x p v = 0 → fderiv ℝ (tmbNormal w) p v = 0 → v = 0 :=
      fun v h1 h2 ↦ hfront.legendrian_immersion hpV h1 h2
    rcases (hw.legendrian_at_iff_of_tmbDensity_eq_zero hpu hlam0).mp himm with hKne | hHne
    · exact ⟨hH0, hKne⟩
    · exact absurd hH0 hHne
  · have hr0 : IsRankZeroSingularPoint x p := by
      by_contra hne0
      have hV1 := (isFrontNear_rankOne_iff hw hpu hsing).mp
      have hcontK : ContinuousAt (tmbRelCurv w) p :=
        (hw.contDiffOn_tmbRelCurv.contDiffAt (hw.isOpen.mem_nhds hpu)).continuousAt
      obtain ⟨δ, hδ_pos, hδ_ne⟩ := Metric.mem_nhds_iff.mp (hcontK.eventually_ne hKne)
      let V := U ∩ Metric.ball p δ
      have hfrontV : IsFrontOn x (tmbNormal w) V := by
        refine ⟨⟨hw.isOpen.inter Metric.isOpen_ball, hw.contDiffOn_surface.mono inter_subset_left,
          hw.contDiffOn_tmbNormal.mono inter_subset_left,
          fun q hq ↦ hw.isFrontalOn.2.2.2 q hq.1⟩, fun q hq v hfv hnv ↦ ?_⟩
        by_cases hlamq : tmbDensity x w q = 0
        · exact ((hw.legendrian_at_iff_of_tmbDensity_eq_zero hq.1 hlamq).mpr
            (Or.inl (hδ_ne hq.2))) v hfv hnv
        · have hinj : Injective (fderiv ℝ x q) := Classical.not_not.mp
            ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mpr hlamq).2
          exact hinj (hfv.trans (map_zero _).symm)
      exact absurd hH0 (hV1 ⟨V, hw.isOpen.inter Metric.isOpen_ball,
        ⟨hpu, Metric.mem_ball_self hδ_pos⟩, inter_subset_left, hfrontV, ⟨hsing, hne0⟩⟩)
    have hcontK : ContinuousAt (tmbRelCurv w) p :=
      (hw.contDiffOn_tmbRelCurv.contDiffAt (hw.isOpen.mem_nhds hpu)).continuousAt
    obtain ⟨δ, hδ_pos, hδ_ne⟩ := Metric.mem_nhds_iff.mp (hcontK.eventually_ne hKne)
    let V := U ∩ Metric.ball p δ
    refine ⟨V, hw.isOpen.inter Metric.isOpen_ball, ⟨hpu, Metric.mem_ball_self hδ_pos⟩,
      inter_subset_left, ⟨⟨hw.isOpen.inter Metric.isOpen_ball,
        hw.contDiffOn_surface.mono inter_subset_left,
        hw.contDiffOn_tmbNormal.mono inter_subset_left,
        fun q hq ↦ hw.isFrontalOn.2.2.2 q hq.1⟩, ?_⟩, hr0⟩
    intro q hq v hfv hnv
    by_cases hlamq : tmbDensity x w q = 0
    · exact ((hw.legendrian_at_iff_of_tmbDensity_eq_zero hq.1 hlamq).mpr
        (Or.inl (hδ_ne hq.2))) v hfv hnv
    · have hinj : Injective (fderiv ℝ x q) := Classical.not_not.mp
        ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mpr hlamq).2
      exact hinj (hfv.trans (map_zero _).symm)

/-- **Corollary 2.1 (`\label{wf}`)**: a frontal `(x, w)` on `U` is a wave front on `U` if and
only if `(K_Ω(q), H_Ω(q)) ≠ (0, 0)` for every singular point `q ∈ Σ(x) ∩ U`. -/
theorem isFrontOn_iff_relCurvs_ne_zero {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) :
    IsFrontOn x (tmbNormal w) U ↔
      ∀ q ∈ U ∩ singularSet x, tmbRelCurv w q ≠ 0 ∨ tmbRelMeanCurv x w q ≠ 0 := by
  refine ⟨fun hfront q hq ↦ ?_, fun hne ↦ ?_⟩
  · have hlam0 : tmbDensity x w q = 0 :=
      (hw.signedAreaDensity_eq_zero_iff hq.1).mp
        ((hw.isFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero hq.1).mp hq.2)
    exact (hw.legendrian_at_iff_of_tmbDensity_eq_zero hq.1 hlam0).mp
      (fun v h1 h2 ↦ hfront.legendrian_immersion hq.1 h1 h2)
  · refine ⟨hw.isFrontalOn, fun q hq v hfv hnv ↦ ?_⟩
    by_cases hlamq : tmbDensity x w q = 0
    · have hsing : IsSingularPoint x q :=
        (hw.isFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero hq).mpr
          ((hw.signedAreaDensity_eq_zero_iff hq).mpr hlamq)
      exact ((hw.legendrian_at_iff_of_tmbDensity_eq_zero hq hlamq).mpr (hne q ⟨hq, hsing⟩))
        v hfv hnv
    · have hinj : Injective (fderiv ℝ x q) := Classical.not_not.mp
        ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq).mpr hlamq).2
      exact hinj (hfv.trans (map_zero _).symm)

/-! ### 5. Propositions 3.1 (`\label{Weinr}`) and 3.2 (`\label{lim2}`) -/

/-- **Proposition 3.1 (`\label{Weinr}`)**: on `U \ Σ(x)`,
`α_Ω = λ_Ω • α`, the Weingarten matrix `α` is self-adjoint with respect to `I` (so
`(α * I).IsSymm`), and `H_Ω^2 - λ_Ω K_Ω ≥ 0` holds everywhere on `U`. -/
theorem tmbWeingarten_and_discriminant_props {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) :
    (∀ q ∈ U \ singularSet x,
      tmbWeingarten x w q = tmbDensity x w q • tmbSurfaceWeingarten x w q ∧
      (tmbSurfaceWeingarten x w q * ParametricSurface.firstFundForm x q).IsSymm) ∧
    (∀ q ∈ U, 0 ≤ tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q) := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ hw.sq_tmbRelMeanCurv_sub_nonneg hq⟩
  have hlam : tmbDensity x w q ≠ 0 :=
    (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  refine ⟨hw.tmbWeingarten_eq_smul_of_tmbDensity_ne_zero hq.1 hlam, ?_⟩
  have hIΩ : IsUnit (tmbFirstForm w q).det := hw.isUnit_tmbFirstForm_det hq.1
  have hLadj : (tmbLambda x w q).adjugate * tmbLambda x w q =
      tmbDensity x w q • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [tmbDensity_def, Matrix.adjugate_mul]
  have hsmul_symm : (tmbDensity x w q •
      (tmbSurfaceWeingarten x w q * ParametricSurface.firstFundForm x q)).IsSymm := by
    rw [← smul_mul_assoc, ← hw.tmbWeingarten_eq_smul_of_tmbDensity_ne_zero hq.1 hlam,
      tmbWeingarten_def, tmbMu_def, hw.firstFundForm_eq hq.1]
    have hprod : -(tmbSecondForm w q)ᵀ * (tmbFirstForm w q)⁻¹ * (tmbLambda x w q).adjugate *
        (tmbLambda x w q * tmbFirstForm w q * (tmbLambda x w q)ᵀ) =
        tmbDensity x w q • -(tmbSurfaceSecondForm x w q)ᵀ := by
      calc
        -(tmbSecondForm w q)ᵀ * (tmbFirstForm w q)⁻¹ * (tmbLambda x w q).adjugate *
            (tmbLambda x w q * tmbFirstForm w q * (tmbLambda x w q)ᵀ)
          = -(tmbSecondForm w q)ᵀ * ((tmbFirstForm w q)⁻¹ *
              (((tmbLambda x w q).adjugate * tmbLambda x w q) * tmbFirstForm w q)) *
              (tmbLambda x w q)ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = tmbDensity x w q • (-(tmbSecondForm w q)ᵀ * (tmbLambda x w q)ᵀ) := by
            rw [hLadj]
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
              Matrix.nonsing_inv_mul _ hIΩ]
        _ = tmbDensity x w q • -(tmbSurfaceSecondForm x w q)ᵀ := by
            rw [hw.secondFundForm_eq hq.1, Matrix.transpose_mul, Matrix.neg_mul]
    rw [hprod]
    exact ((hw.tmbSurfaceSecondForm_isSymm hq.1).transpose.neg).smul _
  rw [Matrix.IsSymm]
  apply smul_right_injective (Matrix (Fin 2) (Fin 2) ℝ) hlam
  dsimp only
  rw [← Matrix.transpose_smul, hsmul_symm.eq]

/-- **Proposition 3.2(1) (`\label{lim2}`)**: on `U \ Σ(x)`,
`k_{1Ω} = λ_Ω k_1` and `k_{2Ω} = λ_Ω k_2`. -/
theorem relPrincipalCurv_eq_mul_on_regular {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U \ singularSet x) :
    tmbRelPrincipalCurv1 x w q = tmbDensity x w q * tmbPrincipalCurv1 x w q ∧
      tmbRelPrincipalCurv2 x w q = tmbDensity x w q * tmbPrincipalCurv2 x w q :=
  hw.tmbRelPrincipalCurv_eq_mul hq.1
    ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq)

/-- **Proposition 3.2(2a) (`\label{lim2}`)**: on a proper frontal,
`lim_{(u,v) → p, (u,v) ∈ U \ Σ(x)} λ_Ω k_1 = k_{1Ω}(p)`. -/
theorem tendsto_tmbDensity_mul_principalCurv1 {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hp : IsProperFrontalOn x w U) {p : ℝ²} (hpu : p ∈ U) :
    Tendsto (fun q ↦ tmbDensity x w q * tmbPrincipalCurv1 x w q)
      (𝓝[U \ singularSet x] p) (𝓝 (tmbRelPrincipalCurv1 x w p)) := by
  have hH : ContinuousAt (tmbRelMeanCurv x w) p :=
    (hp.1.contDiffOn_tmbRelMeanCurv.contDiffAt (hp.1.isOpen.mem_nhds hpu)).continuousAt
  have hlam : ContinuousAt (tmbDensity x w) p :=
    (hp.1.contDiffOn_tmbDensity.contDiffAt (hp.1.isOpen.mem_nhds hpu)).continuousAt
  have hK : ContinuousAt (tmbRelCurv w) p :=
    (hp.1.contDiffOn_tmbRelCurv.contDiffAt (hp.1.isOpen.mem_nhds hpu)).continuousAt
  have hcont : ContinuousAt (tmbRelPrincipalCurv1 x w) p :=
    hH.sub ((hH.pow 2).sub (hlam.mul hK)).sqrt
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (relPrincipalCurv_eq_mul_on_regular hp.1 hq).1

/-- **Proposition 3.2(2b) (`\label{lim2}`)**: on a proper frontal,
`lim_{(u,v) → p, (u,v) ∈ U \ Σ(x)} λ_Ω k_2 = k_{2Ω}(p)`. -/
theorem tendsto_tmbDensity_mul_principalCurv2 {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hp : IsProperFrontalOn x w U) {p : ℝ²} (hpu : p ∈ U) :
    Tendsto (fun q ↦ tmbDensity x w q * tmbPrincipalCurv2 x w q)
      (𝓝[U \ singularSet x] p) (𝓝 (tmbRelPrincipalCurv2 x w p)) := by
  have hH : ContinuousAt (tmbRelMeanCurv x w) p :=
    (hp.1.contDiffOn_tmbRelMeanCurv.contDiffAt (hp.1.isOpen.mem_nhds hpu)).continuousAt
  have hlam : ContinuousAt (tmbDensity x w) p :=
    (hp.1.contDiffOn_tmbDensity.contDiffAt (hp.1.isOpen.mem_nhds hpu)).continuousAt
  have hK : ContinuousAt (tmbRelCurv w) p :=
    (hp.1.contDiffOn_tmbRelCurv.contDiffAt (hp.1.isOpen.mem_nhds hpu)).continuousAt
  have hcont : ContinuousAt (tmbRelPrincipalCurv2 x w) p :=
    hH.add ((hH.pow 2).sub (hlam.mul hK)).sqrt
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (relPrincipalCurv_eq_mul_on_regular hp.1 hq).2

end

end Papers.arxiv_2011_09511
