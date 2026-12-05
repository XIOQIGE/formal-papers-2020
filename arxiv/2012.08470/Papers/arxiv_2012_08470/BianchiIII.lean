module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Osetrin, Evgeny Osetrin, Altair
   Filippov, "Exact models of pure radiation in R2 gravity for spatially homogeneous wave-like
   Shapovalov spacetimes type II", arXiv:2012.08470, https://arxiv.org/abs/2012.08470v1, DOI:
   https://doi.org/10.1063/5.0054684. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Geometry.PseudoRiemannian.KillingAlgebra
public import Papers.arxiv_2012_08470.Defs

/-!
# Bianchi Type III Spatial Homogeneity Killing Subalgebras and Lorentzian Signature

This module formalizes the Lorentzian signature `(3, 1)` of `waveMetric U f` and constructs the
genuine Killing vector-field Lie subalgebras `LieSubalgebra ℝ g.KillingAlgebra` for Bianchi type
III Killing frames `(X₀, X₁, X₂, X₃)` in `arXiv:2012.08470` (Osetrin, Osetrin, and Filippov,
*J. Math. Phys.* 2021):

- Every `waveMetric U f` (`f(x⁰) > 0`, `x³ ≠ 0`) has Lorentzian signature `(3, 1)`
  (`isLorentzianMetric_waveMetric`).
- Smooth Killing vector fields `X₀, X₁, X₂, X₃` on `U : Opens (Fin 4 → ℝ)` lift directly to
  elements of `g.KillingAlgebra` (`killingSectionOfOpen`), where their commutator relations
  `[X₀, X₁] = 0`, `[X₀, X₂] = 2 X₀`, `[X₀, X₃] = 0`, `[X₁, X₂] = X₁`, `[X₁, X₃] = c X₁`,
  and `[X₂, X₃] = 0` hold in the manifold Killing Lie algebra.
- The genuine spatial-homogeneity Lie subalgebra `spatialHomogeneityKillingSubalgebra` spanned by
  `(X₁, X₂, X₃)` inside `g.KillingAlgebra` is isomorphic as a real Lie algebra (`LieEquiv ℝ`) to
  `LieAlgebra.AffineLineProdReal` ($\mathfrak{aff}(1, \mathbb{R}) \oplus \mathbb{R}$) via
  `bianchiIIIKillingSubalgebraEquiv`, and sweeps out a three-dimensional tangent orbit subspace
  everywhere on `U` (`finrank_spatialHomogeneityOrbit_eq_three`).
- When `c = 0` (`α β = 0` in B1 or `α = 1` in B2), the Killing Lie subalgebra spanned by
  `(X₀, X₁, X₃)` is abelian (`IsLieAbelian`).

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Section 2 (lines 142–160,
  Equation (8), and line 231) and Section 3 (lines 374–391, Equation (26), and line 439).

## Formalization notes

None.
-/

public section

open Bundle Manifold Module PseudoRiemannian TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2012_08470

/-! ### 1. Lorentzian Signature `(3, 1)` of `waveMetric U f` -/

/-- Every `waveMetric U f` with `f(x⁰) > 0` and `x³ ≠ 0` is a Lorentzian metric of signature
`(3, 1)` (`IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_waveMetric (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0) :
    IsLorentzianMetric 3 (waveMetric U f hf hf_pos hx3) := by
  refine isLorentzianMetric_of_forall_basis (waveMetric U f hf hf_pos hx3) fun x ↦ ?_
  have hfp : 0 < f ((x : Fin 4 → ℝ) 0) := hf_pos x.1 x.2
  have hx3p : (x : Fin 4 → ℝ) 3 ≠ 0 := hx3 x.1 x.2
  let v : Fin 4 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x
    | 0 => ((x : Fin 4 → ℝ) 3 / Real.sqrt 2) • ![1, -1, 0, 0]
    | 1 => ((x : Fin 4 → ℝ) 3 / Real.sqrt 2) • ![1, 1, 0, 0]
    | 2 => ((x : Fin 4 → ℝ) 3 / Real.sqrt (f ((x : Fin 4 → ℝ) 0))) • ![0, 0, 1, 0]
    | 3 => (x : Fin 4 → ℝ) 3 • ![0, 0, 0, 1]
  have hortho : ∀ i j,
      waveMetric U f hf hf_pos hx3 x (v i) (v j) =
        if i = j then (if i = 0 then -1 else 1) else 0 := by
    intro i j
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqf : Real.sqrt (f ((x : Fin 4 → ℝ) 0)) ^ 2 = f ((x : Fin 4 → ℝ) 0) :=
      Real.sq_sqrt hfp.le
    have hfp_ne : f ((x : Fin 4 → ℝ) 0) ≠ 0 := hfp.ne'
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hsqrtf_ne : Real.sqrt (f ((x : Fin 4 → ℝ) 0)) ≠ 0 := (Real.sqrt_pos.mpr hfp).ne'
    rw [waveMetric_tangent_apply]
    fin_cases i <;> fin_cases j <;>
      simp [TangentSpace, v] <;>
      field_simp [hx3p, hfp_ne, hsqrt2_ne, hsqrtf_ne] <;>
      (try rw [hsq2]) <;> (try rw [hsqf]) <;>
      ring
  have hlin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let φ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →ₗ[ℝ] ℝ :=
      ((waveMetric U f hf hf_pos hx3 x).toBilinForm).flip (v i)
    have hφ (j : Fin 4) : φ (v j) = waveMetric U f hf hf_pos hx3 x (v j) (v i) := rfl
    have hpair := congrArg φ hc
    rw [map_sum, map_zero] at hpair
    simp_rw [map_smul, smul_eq_mul, hφ] at hpair
    rw [Fin.sum_univ_four] at hpair
    fin_cases i <;>
      simp [hortho] at hpair ⊢ <;>
      linarith
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hrank : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) = Fintype.card (Fin 4) := by
      change Module.finrank ℝ (Fin 4 → ℝ) = Fintype.card (Fin 4)
      simp
    exact (Submodule.eq_top_of_finrank_eq
      ((linearIndependent_iff_card_eq_finrank_span.mp hlin).symm.trans hrank.symm)).ge
  refine ⟨Basis.mk hlin hsp, 0, fun i j ↦ ?_⟩
  rw [Basis.mk_apply, Basis.mk_apply]
  exact hortho i j

/-! ### 2. Bundled Killing Sections and Genuine Bianchi III Killing Lie Subalgebras -/

/-- Lift a smooth coordinate Killing vector field `X` on `U : Opens (Fin 4 → ℝ)` to an element
of the Killing Lie algebra `g.KillingAlgebra`. -/
def killingSectionOfOpen {U : Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    (X : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hXs : ContDiffOn ℝ ∞ X U)
    (hXK : g.IsKillingField g.leviCivitaConnection (openVectorField U X)) :
    g.KillingAlgebra where
  toSection :=
    { toFun := openVectorField U X
      contMDiff_toFun := contMDiff_openVectorField hXs }
  isKillingField := hXK

@[simp] theorem killingSectionOfOpen_apply {U : Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    (X : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hXs : ContDiffOn ℝ ∞ X U)
    (hXK : g.IsKillingField g.leviCivitaConnection (openVectorField U X))
    (x : U) :
    (killingSectionOfOpen g X hXs hXK).toSection x = X (x : Fin 4 → ℝ) := by
  rw [killingSectionOfOpen]
  rfl

/-- Lie bracket of two `killingSectionOfOpen` elements agrees pointwise with `coordBracket`. -/
theorem bracket_killingSectionOfOpen {U : Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {X Y : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hXs : ContDiffOn ℝ ∞ X U) (hYs : ContDiffOn ℝ ∞ Y U)
    (hXK : g.IsKillingField g.leviCivitaConnection (openVectorField U X))
    (hYK : g.IsKillingField g.leviCivitaConnection (openVectorField U Y))
    (x : U) :
    ⁅killingSectionOfOpen g X hXs hXK, killingSectionOfOpen g Y hYs hYK⁆.toSection x =
      coordBracket X Y (x : Fin 4 → ℝ) := by
  rw [ContMDiffNondegenerateMetric.KillingAlgebra.bracket_apply]
  exact mlieBracket_openVectorField_eq_coordBracket
    ((hXs.contDiffAt (U.2.mem_nhds x.2)).differentiableAt (by simp))
    ((hYs.contDiffAt (U.2.mem_nhds x.2)).differentiableAt (by simp))

/-- When `coordBracket X Y = c • Z` on `U`, the bracket in `g.KillingAlgebra` equals
`c • killingSectionOfOpen g Z ...`. -/
theorem bracket_killingSectionOfOpen_eq_smul {U : Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {X Y Z : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {c : ℝ}
    (hXs : ContDiffOn ℝ ∞ X U) (hYs : ContDiffOn ℝ ∞ Y U) (hZs : ContDiffOn ℝ ∞ Z U)
    (hXK : g.IsKillingField g.leviCivitaConnection (openVectorField U X))
    (hYK : g.IsKillingField g.leviCivitaConnection (openVectorField U Y))
    (hZK : g.IsKillingField g.leviCivitaConnection (openVectorField U Z))
    (hbr : ∀ x ∈ U, coordBracket X Y x = c • Z x) :
    ⁅killingSectionOfOpen g X hXs hXK, killingSectionOfOpen g Y hYs hYK⁆ =
      c • killingSectionOfOpen g Z hZs hZK := by
  ext x
  rw [bracket_killingSectionOfOpen g hXs hYs hXK hYK x, hbr x.1 x.2]
  rfl

/-- Genuine three-dimensional spatial-homogeneity Lie subalgebra
`LieSubalgebra.lieSpan ℝ g.KillingAlgebra {K₁, K₂, K₃}` inside `g.KillingAlgebra`. -/
def spatialHomogeneityKillingSubalgebra {U : Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (h1s : ContDiffOn ℝ ∞ X₁ U) (h2s : ContDiffOn ℝ ∞ X₂ U) (h3s : ContDiffOn ℝ ∞ X₃ U)
    (h1K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₁))
    (h2K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₂))
    (h3K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₃)) :
    LieSubalgebra ℝ g.KillingAlgebra :=
  LieSubalgebra.lieSpan ℝ g.KillingAlgebra
    {killingSectionOfOpen g X₁ h1s h1K,
      killingSectionOfOpen g X₂ h2s h2K,
      killingSectionOfOpen g X₃ h3s h3K}

/-- Genuine abelian Killing Lie subalgebra
`LieSubalgebra.lieSpan ℝ g.KillingAlgebra {K₀, K₁, K₃}` inside `g.KillingAlgebra` at the `c = 0`
commuting degeneration. -/
def abelianKillingSubalgebra {U : Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {X₀ X₁ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (h0s : ContDiffOn ℝ ∞ X₀ U) (h1s : ContDiffOn ℝ ∞ X₁ U) (h3s : ContDiffOn ℝ ∞ X₃ U)
    (h0K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₀))
    (h1K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₁))
    (h3K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₃)) :
    LieSubalgebra ℝ g.KillingAlgebra :=
  LieSubalgebra.lieSpan ℝ g.KillingAlgebra
    {killingSectionOfOpen g X₀ h0s h0K,
      killingSectionOfOpen g X₁ h1s h1K,
      killingSectionOfOpen g X₃ h3s h3K}

/-- Pointwise linear independence of `(X₀, X₁, X₂, X₃)` at a single point `x₀ ∈ U` implies
linear independence of `(K₁, K₂, K₃)` and `(K₀, K₁, K₃)` in `g.KillingAlgebra`. -/
theorem IsBianchiIIIKillingFrame.linearIndependent_spatial_sections
    {U : Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {c : ℝ} {X₀ X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsBianchiIIIKillingFrame U c X₀ X₁ X₂ X₃)
    (hU : (U : Set (Fin 4 → ℝ)).Nonempty)
    (h1K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₁))
    (h2K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₂))
    (h3K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₃)) :
    LinearIndependent ℝ
      ![killingSectionOfOpen g X₁ hf.smooth_X₁ h1K,
        killingSectionOfOpen g X₂ hf.smooth_X₂ h2K,
        killingSectionOfOpen g X₃ hf.smooth_X₃ h3K] := by
  obtain ⟨x₀, hx₀⟩ := hU
  let u₀ : U := ⟨x₀, hx₀⟩
  refine LinearIndependent.of_comp (ContMDiffNondegenerateMetric.KillingAlgebra.evalLM g u₀) ?_
  have h4 := hf.linearIndependent x₀ hx₀
  rw [Fintype.linearIndependent_iff] at h4 ⊢
  intro a ha i
  have ha' : ∑ j : Fin 3, a j • ![X₁ x₀, X₂ x₀, X₃ x₀] j = (0 : Fin 4 → ℝ) := by
    rw [Fin.sum_univ_three] at ha ⊢
    funext k
    exact congr_fun ha k
  let a4 : Fin 4 → ℝ := ![0, a 0, a 1, a 2]
  have hsum4 : ∑ j : Fin 4, a4 j • ![X₀ x₀, X₁ x₀, X₂ x₀, X₃ x₀] j = 0 := by
    rw [Fin.sum_univ_four]
    rw [Fin.sum_univ_three] at ha'
    simpa [a4, zero_smul, zero_add] using ha'
  fin_cases i
  · exact h4 a4 hsum4 1
  · exact h4 a4 hsum4 2
  · exact h4 a4 hsum4 3

theorem IsBianchiIIIKillingFrame.linearIndependent_commuting_sections
    {U : Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {c : ℝ} {X₀ X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsBianchiIIIKillingFrame U c X₀ X₁ X₂ X₃)
    (hU : (U : Set (Fin 4 → ℝ)).Nonempty)
    (h0K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₀))
    (h1K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₁))
    (h3K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₃)) :
    LinearIndependent ℝ
      ![killingSectionOfOpen g X₀ hf.smooth_X₀ h0K,
        killingSectionOfOpen g X₁ hf.smooth_X₁ h1K,
        killingSectionOfOpen g X₃ hf.smooth_X₃ h3K] := by
  obtain ⟨x₀, hx₀⟩ := hU
  let u₀ : U := ⟨x₀, hx₀⟩
  refine LinearIndependent.of_comp (ContMDiffNondegenerateMetric.KillingAlgebra.evalLM g u₀) ?_
  have h4 := hf.linearIndependent x₀ hx₀
  rw [Fintype.linearIndependent_iff] at h4 ⊢
  intro a ha i
  have ha' : ∑ j : Fin 3, a j • ![X₀ x₀, X₁ x₀, X₃ x₀] j = (0 : Fin 4 → ℝ) := by
    rw [Fin.sum_univ_three] at ha ⊢
    funext k
    exact congr_fun ha k
  let a4 : Fin 4 → ℝ := ![a 0, a 1, 0, a 2]
  have hsum4 : ∑ j : Fin 4, a4 j • ![X₀ x₀, X₁ x₀, X₂ x₀, X₃ x₀] j = 0 := by
    rw [Fin.sum_univ_four]
    rw [Fin.sum_univ_three] at ha'
    simpa [a4, zero_smul, add_zero] using ha'
  fin_cases i
  · exact h4 a4 hsum4 0
  · exact h4 a4 hsum4 1
  · exact h4 a4 hsum4 3

/-- **Canonical Bianchi type III Lie algebra equivalence**: for any metric `g` on a nonempty open
chart `U` admitting a Bianchi type III Killing frame `(X₀, X₁, X₂, X₃)` with parameter `c`, the
genuine spatial-homogeneity Lie subalgebra `spatialHomogeneityKillingSubalgebra g ...` inside
`g.KillingAlgebra` is Lie-isomorphic (`≃ₗ⁅ℝ⁆`) to `LieAlgebra.AffineLineProdReal`
($\mathfrak{aff}(1, \mathbb{R}) \oplus \mathbb{R}$). -/
def bianchiIIIKillingSubalgebraEquiv {U : Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {c : ℝ} {X₀ X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsBianchiIIIKillingFrame U c X₀ X₁ X₂ X₃)
    (hU : (U : Set (Fin 4 → ℝ)).Nonempty)
    (h1K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₁))
    (h2K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₂))
    (h3K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₃)) :
    ↥(spatialHomogeneityKillingSubalgebra
        g hf.smooth_X₁ hf.smooth_X₂ hf.smooth_X₃ h1K h2K h3K) ≃ₗ⁅ℝ⁆
      LieAlgebra.AffineLineProdReal :=
  bianchiIIISubalgebraEquivAffineLineProdReal
    (killingSectionOfOpen g X₁ hf.smooth_X₁ h1K)
    (killingSectionOfOpen g X₂ hf.smooth_X₂ h2K)
    (killingSectionOfOpen g X₃ hf.smooth_X₃ h3K)
    c
    (hf.linearIndependent_spatial_sections g hU h1K h2K h3K)
    (by
      simpa only [one_smul] using
        bracket_killingSectionOfOpen_eq_smul g (c := (1 : ℝ))
          hf.smooth_X₁ hf.smooth_X₂ hf.smooth_X₁ h1K h2K h1K
          (fun x hx ↦ by rw [hf.bracket_X₁_X₂ x hx, one_smul]))
    (bracket_killingSectionOfOpen_eq_smul g (c := c)
      hf.smooth_X₁ hf.smooth_X₃ hf.smooth_X₁ h1K h3K h1K hf.bracket_X₁_X₃)
    (by
      simpa only [zero_smul] using
        bracket_killingSectionOfOpen_eq_smul g (c := (0 : ℝ))
          hf.smooth_X₂ hf.smooth_X₃ hf.smooth_X₁ h2K h3K h1K
          (fun x hx ↦ by rw [hf.bracket_X₂_X₃ x hx, zero_smul]))

/-- Everywhere on `U`, the spatial-homogeneity Killing subalgebra spans a three-dimensional
tangent subspace `orbitSubmodule g S x` of `TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x`. -/
theorem finrank_spatialHomogeneityOrbit_eq_three {U : Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {c : ℝ} {X₀ X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsBianchiIIIKillingFrame U c X₀ X₁ X₂ X₃)
    (h1K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₁))
    (h2K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₂))
    (h3K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₃))
    (x : U) :
    Module.finrank ℝ
      (ContMDiffNondegenerateMetric.KillingAlgebra.orbitSubmodule g
        (spatialHomogeneityKillingSubalgebra g hf.smooth_X₁ hf.smooth_X₂ hf.smooth_X₃ h1K h2K h3K)
        x) = 3 := by
  let K₁ := killingSectionOfOpen g X₁ hf.smooth_X₁ h1K
  let K₂ := killingSectionOfOpen g X₂ hf.smooth_X₂ h2K
  let K₃ := killingSectionOfOpen g X₃ hf.smooth_X₃ h3K
  have h12 : ⁅K₁, K₂⁆ = K₁ := by
    simpa only [one_smul] using
      bracket_killingSectionOfOpen_eq_smul g (c := (1 : ℝ))
        hf.smooth_X₁ hf.smooth_X₂ hf.smooth_X₁ h1K h2K h1K
        (fun y hy ↦ by rw [hf.bracket_X₁_X₂ y hy, one_smul])
  have h13 : ⁅K₁, K₃⁆ = c • K₁ :=
    bracket_killingSectionOfOpen_eq_smul g (c := c)
      hf.smooth_X₁ hf.smooth_X₃ hf.smooth_X₁ h1K h3K h1K hf.bracket_X₁_X₃
  have h23 : ⁅K₂, K₃⁆ = 0 := by
    simpa only [zero_smul] using
      bracket_killingSectionOfOpen_eq_smul g (c := (0 : ℝ))
        hf.smooth_X₂ hf.smooth_X₃ hf.smooth_X₁ h2K h3K h1K
        (fun y hy ↦ by rw [hf.bracket_X₂_X₃ y hy, zero_smul])
  have hspan :
      (spatialHomogeneityKillingSubalgebra g hf.smooth_X₁ hf.smooth_X₂ hf.smooth_X₃
        h1K h2K h3K).toSubmodule ≤
        Submodule.span ℝ ({K₁, K₂, K₃} : Set g.KillingAlgebra) :=
    (lieSubalgebra_lieSpan_three_eq_submodule_span K₁ K₂ K₃ c h12 h13 h23).le
  have hlin : LinearIndependent ℝ ![K₁.toSection x, K₂.toSection x, K₃.toSection x] := by
    have h4 := hf.linearIndependent x.1 x.2
    rw [Fintype.linearIndependent_iff] at h4 ⊢
    intro a ha i
    have ha' : ∑ j : Fin 3, a j • ![X₁ x.1, X₂ x.1, X₃ x.1] j = (0 : Fin 4 → ℝ) := by
      simp only [Fin.sum_univ_three, K₁, K₂, K₃, killingSectionOfOpen_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at ha ⊢
      funext k
      exact congr_fun ha k
    let a4 : Fin 4 → ℝ := ![0, a 0, a 1, a 2]
    have hsum4 : ∑ j : Fin 4, a4 j • ![X₀ x.1, X₁ x.1, X₂ x.1, X₃ x.1] j = 0 := by
      rw [Fin.sum_univ_four]
      rw [Fin.sum_univ_three] at ha'
      simpa [a4, zero_smul, zero_add] using ha'
    fin_cases i
    · exact h4 a4 hsum4 1
    · exact h4 a4 hsum4 2
    · exact h4 a4 hsum4 3
  exact ContMDiffNondegenerateMetric.KillingAlgebra.finrank_orbitSubmodule_eq_three g
    (LieSubalgebra.subset_lieSpan (Set.mem_insert K₁ _))
    (LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem K₁ (Set.mem_insert K₂ _)))
    (LieSubalgebra.subset_lieSpan
      (Set.mem_insert_of_mem K₁ (Set.mem_insert_of_mem K₂ (Set.mem_singleton K₃))))
    hspan hlin

/-- Membership in `KillingAlgebra.orbitSubmodule` of the spatial-homogeneity subalgebra is
equivalent to being an ℝ-linear combination of `X₁ x`, `X₂ x`, and `X₃ x`. -/
theorem IsBianchiIIIKillingFrame.mem_spatialHomogeneityOrbit_iff
    {U : Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {c : ℝ} {X₀ X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsBianchiIIIKillingFrame U c X₀ X₁ X₂ X₃)
    (h1K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₁))
    (h2K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₂))
    (h3K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₃))
    (x : U) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    v ∈ ContMDiffNondegenerateMetric.KillingAlgebra.orbitSubmodule g
        (spatialHomogeneityKillingSubalgebra g hf.smooth_X₁ hf.smooth_X₂ hf.smooth_X₃ h1K h2K h3K)
        x ↔
      ∃ c₁ c₂ c₃ : ℝ,
        v = c₁ • X₁ (x : Fin 4 → ℝ) + c₂ • X₂ (x : Fin 4 → ℝ) + c₃ • X₃ (x : Fin 4 → ℝ) := by
  let K₁ := killingSectionOfOpen g X₁ hf.smooth_X₁ h1K
  let K₂ := killingSectionOfOpen g X₂ hf.smooth_X₂ h2K
  let K₃ := killingSectionOfOpen g X₃ hf.smooth_X₃ h3K
  have h12 : ⁅K₁, K₂⁆ = K₁ := by
    simpa only [one_smul] using
      bracket_killingSectionOfOpen_eq_smul g (c := (1 : ℝ))
        hf.smooth_X₁ hf.smooth_X₂ hf.smooth_X₁ h1K h2K h1K
        (fun y hy ↦ by rw [hf.bracket_X₁_X₂ y hy, one_smul])
  have h13 : ⁅K₁, K₃⁆ = c • K₁ :=
    bracket_killingSectionOfOpen_eq_smul g (c := c)
      hf.smooth_X₁ hf.smooth_X₃ hf.smooth_X₁ h1K h3K h1K hf.bracket_X₁_X₃
  have h23 : ⁅K₂, K₃⁆ = 0 := by
    simpa only [zero_smul] using
      bracket_killingSectionOfOpen_eq_smul g (c := (0 : ℝ))
        hf.smooth_X₂ hf.smooth_X₃ hf.smooth_X₁ h2K h3K h1K
        (fun y hy ↦ by rw [hf.bracket_X₂_X₃ y hy, zero_smul])
  have hspan :
      (spatialHomogeneityKillingSubalgebra g hf.smooth_X₁ hf.smooth_X₂ hf.smooth_X₃
        h1K h2K h3K).toSubmodule =
        Submodule.span ℝ ({K₁, K₂, K₃} : Set g.KillingAlgebra) :=
    lieSubalgebra_lieSpan_three_eq_submodule_span K₁ K₂ K₃ c h12 h13 h23
  rw [ContMDiffNondegenerateMetric.KillingAlgebra.mem_orbitSubmodule_iff]
  constructor
  · rintro ⟨V, hV, rfl⟩
    have hVm : V ∈ (spatialHomogeneityKillingSubalgebra g hf.smooth_X₁ hf.smooth_X₂ hf.smooth_X₃
        h1K h2K h3K).toSubmodule := hV
    rw [hspan, Submodule.mem_span_triple] at hVm
    rcases hVm with ⟨c₁, c₂, c₃, rfl⟩
    refine ⟨c₁, c₂, c₃, ?_⟩
    simp only [ContMDiffNondegenerateMetric.KillingAlgebra.coe_add,
      ContMDiffNondegenerateMetric.KillingAlgebra.coe_smul, ContMDiffSection.coe_add,
      ContMDiffSection.coe_smul, Pi.add_apply, Pi.smul_apply, K₁, K₂, K₃,
      killingSectionOfOpen_apply]
    abel
  · rintro ⟨c₁, c₂, c₃, rfl⟩
    refine ⟨c₁ • K₁ + c₂ • K₂ + c₃ • K₃, ?_, ?_⟩
    · change c₁ • K₁ + c₂ • K₂ + c₃ • K₃ ∈
        (spatialHomogeneityKillingSubalgebra g hf.smooth_X₁ hf.smooth_X₂ hf.smooth_X₃
          h1K h2K h3K).toSubmodule
      rw [hspan, Submodule.mem_span_triple]
      exact ⟨c₁, c₂, c₃, rfl⟩
    · simp only [ContMDiffNondegenerateMetric.KillingAlgebra.coe_add,
        ContMDiffNondegenerateMetric.KillingAlgebra.coe_smul, ContMDiffSection.coe_add,
        ContMDiffSection.coe_smul, Pi.add_apply, Pi.smul_apply, K₁, K₂, K₃,
        killingSectionOfOpen_apply]
      abel

/-- **Commuting Killing-vector degeneration (`c = 0`)**: when the structure parameter `c` vanishes
(`α β = 0` in model B1 or `α = 1` in model B2), `X₃` commutes with `X₀, X₁, X₂`, and
`(X₀, X₁, X₃)` spans an abelian three-dimensional Killing Lie subalgebra
`abelianKillingSubalgebra g ...` (`IsLieAbelian`). -/
theorem IsBianchiIIIKillingFrame.commuting_degeneration_of_c_eq_zero
    {U : Opens (Fin 4 → ℝ)} {c : ℝ} {X₀ X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsBianchiIIIKillingFrame U c X₀ X₁ X₂ X₃) (hc : c = 0) :
    (∀ x ∈ U, coordBracket X₀ X₁ x = 0) ∧
      (∀ x ∈ U, coordBracket X₀ X₃ x = 0) ∧
      (∀ x ∈ U, coordBracket X₁ X₃ x = 0) ∧
      (∀ x ∈ U, coordBracket X₂ X₃ x = 0) :=
  ⟨hf.bracket_X₀_X₁, hf.bracket_X₀_X₃,
    fun x hx ↦ by rw [hf.bracket_X₁_X₃ x hx, hc, zero_smul], hf.bracket_X₂_X₃⟩

theorem isLieAbelian_killingSubalgebra_of_c_eq_zero {U : Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {c : ℝ} {X₀ X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsBianchiIIIKillingFrame U c X₀ X₁ X₂ X₃) (hc : c = 0)
    (h0K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₀))
    (h1K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₁))
    (h3K : g.IsKillingField g.leviCivitaConnection (openVectorField U X₃)) :
    IsLieAbelian
      (abelianKillingSubalgebra g hf.smooth_X₀ hf.smooth_X₁ hf.smooth_X₃ h0K h1K h3K) := by
  refine isLieAbelian_lieSpan_three_of_bracket_eq_zero
    (killingSectionOfOpen g X₀ hf.smooth_X₀ h0K)
    (killingSectionOfOpen g X₁ hf.smooth_X₁ h1K)
    (killingSectionOfOpen g X₃ hf.smooth_X₃ h3K) ?_ ?_ ?_
  · simpa only [zero_smul] using
      bracket_killingSectionOfOpen_eq_smul g (c := (0 : ℝ))
        hf.smooth_X₀ hf.smooth_X₁ hf.smooth_X₀ h0K h1K h0K
        (fun x hx ↦ by rw [hf.bracket_X₀_X₁ x hx, zero_smul])
  · simpa only [zero_smul] using
      bracket_killingSectionOfOpen_eq_smul g (c := (0 : ℝ))
        hf.smooth_X₀ hf.smooth_X₃ hf.smooth_X₀ h0K h3K h0K
        (fun x hx ↦ by rw [hf.bracket_X₀_X₃ x hx, zero_smul])
  · simpa only [zero_smul] using
      bracket_killingSectionOfOpen_eq_smul g (c := (0 : ℝ))
        hf.smooth_X₁ hf.smooth_X₃ hf.smooth_X₀ h1K h3K h0K
        (fun x hx ↦ by rw [hf.bracket_X₁_X₃ x hx, hc, zero_smul, zero_smul])

end Papers.arxiv_2012_08470

end
