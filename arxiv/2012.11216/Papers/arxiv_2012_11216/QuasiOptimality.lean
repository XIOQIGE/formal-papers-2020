module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Christopher Hofmann,
   Peter Mathé, and Robert Plato, "Nonlinear Tikhonov regularization in Hilbert scales with
   oversmoothing penalty: inspecting balancing principles", arXiv:2012.11216 (v1),
   https://arxiv.org/abs/2012.11216v1 (DOI: 10.1201/9781003050575-4). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2012_11216.IndexFunction

/-!
# Worst-Case Error, Quasi-Optimality, Geometric Grids, and Oracle Sets

This module formalizes worst-case reconstruction error, convergent parameter choice rules, the
oracle infimum, Raus–Hämarik quasi-optimality and its rate/convergence guarantees, the two-sided
oracle bound for power-type noise amplification $\lambda(\alpha) = \alpha^{\varkappa} / K_2$,
the finite geometric regularization grid $\Delta_\delta$, and the unimplementable oracle set
$M_\delta$ from Sections 3–3.2 of `arXiv:2012.11216v1`.

## Main declarations

* `Papers.arxiv_2012_11216.worstCaseError`,
  `Papers.arxiv_2012_11216.IsConvergentParameterChoice`, and
  `Papers.arxiv_2012_11216.IsUniformlyConvergentOnClass`: worst-case error in `ENNReal` and
  pointwise/uniform convergence as $\delta \to 0^+$.
* `Papers.arxiv_2012_11216.oracleInf`, `Papers.arxiv_2012_11216.oracleInfOn`, and
  `Papers.arxiv_2012_11216.IsQuasiOptimal`: greatest lower bound of
  $\alpha \mapsto \varphi(\alpha) + \delta / \lambda(\alpha)$ and quasi-optimality.
* `Papers.arxiv_2012_11216.quasiOptimal_rate_guarantee` and
  `Papers.arxiv_2012_11216.quasiOptimal_tendsto_zero`: rate transfer and convergence to $0$.
* `Papers.arxiv_2012_11216.oracle_bound_of_two_sided`: two-sided oracle inequality for
  `noiseLambda`.
* `Papers.arxiv_2012_11216.geomGridPoint`, `Papers.arxiv_2012_11216.geomGrid`, and
  `Papers.arxiv_2012_11216.oracleSet`: geometric parameter grid $\Delta_\delta$ and oracle
  subset $M_\delta$.

## Source correspondence

* `hhmp.tex`, Section 3 intro (lines 553–570):
  `worstCaseError`, `IsConvergentParameterChoice`, `IsUniformlyConvergentOnClass`.
* `hhmp.tex`, Section 3.1, Definition 2 (,
  lines 630–647) and Proposition 1 (, lines 655–681):
  `oracleInf`, `oracleInfOn`, `IsQuasiOptimal`, `quasiOptimal_rate_guarantee`,
  `quasiOptimal_tendsto_zero`.
* `hhmp.tex`, Section 3.2, Lemma 1 (,
  lines 719–771) and lines 774–812:
  `oracle_bound_of_two_sided`, `geomGridPoint`, `geomGrid`, `exists_geomGrid_bounds`, `oracleSet`,
  `oracleSet_max'_oracle_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Set Topology

namespace Papers.arxiv_2012_11216

/-! ### Worst-case uniform error and convergent parameter choices -/

section WorstCaseError

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- Worst-case reconstruction error `e(xdag, R, δ)` at `xdag` over noisy data `‖F xdag - yd‖ ≤ δ`,
valued in `ENNReal` so unbounded error sets evaluate to `⊤`. -/
noncomputable def worstCaseError (F : X → Y) (xdag : X) (R : Y → X) (δ : ℝ) : ENNReal :=
  ⨆ (yd : Y) (_ : ‖F xdag - yd‖ ≤ δ), ENNReal.ofReal ‖R yd - xdag‖

theorem worstCaseError_def (F : X → Y) (xdag : X) (R : Y → X) (δ : ℝ) :
    worstCaseError F xdag R δ =
      ⨆ (yd : Y) (_ : ‖F xdag - yd‖ ≤ δ), ENNReal.ofReal ‖R yd - xdag‖ := rfl

/-- Any admissible noisy datum `yd` with `‖F xdag - yd‖ ≤ δ` has reconstruction error bounded by
`worstCaseError F xdag R δ`. -/
theorem ofReal_norm_sub_le_worstCaseError {F : X → Y} {xdag : X} {R : Y → X} {δ : ℝ} {yd : Y}
    (hyd : ‖F xdag - yd‖ ≤ δ) :
    ENNReal.ofReal ‖R yd - xdag‖ ≤ worstCaseError F xdag R δ :=
  le_iSup₂ (f := fun (yd : Y) (_ : ‖F xdag - yd‖ ≤ δ) ↦ ENNReal.ofReal ‖R yd - xdag‖) yd hyd

/-- For `δ ≥ 0`, `worstCaseError` bounds the noise-free error `‖R (F xdag) - xdag‖`. -/
theorem ofReal_norm_apply_sub_le_worstCaseError (F : X → Y) (xdag : X) (R : Y → X) {δ : ℝ}
    (hδ : 0 ≤ δ) : ENNReal.ofReal ‖R (F xdag) - xdag‖ ≤ worstCaseError F xdag R δ :=
  ofReal_norm_sub_le_worstCaseError (by simpa only [sub_self, norm_zero] using hδ)

@[simp, grind =]
theorem worstCaseError_le_iff {F : X → Y} {xdag : X} {R : Y → X} {δ : ℝ} {B : ENNReal} :
    worstCaseError F xdag R δ ≤ B ↔ ∀ yd, ‖F xdag - yd‖ ≤ δ → ENNReal.ofReal ‖R yd - xdag‖ ≤ B :=
  iSup₂_le_iff

/-- Worst-case reconstruction error is monotone with respect to `δ`. -/
theorem worstCaseError_mono (F : X → Y) (xdag : X) (R : Y → X) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    worstCaseError F xdag R δ₁ ≤ worstCaseError F xdag R δ₂ :=
  worstCaseError_le_iff.mpr fun _ hyd ↦ ofReal_norm_sub_le_worstCaseError (hyd.trans hδ)

/-- A parameter choice rule `αRule : Y → ℝ → ℝ` for `R : ℝ → Y → X` is *convergent* at `xdag` if
its worst-case error tends to `0` as `δ → 0⁺`. -/
def IsConvergentParameterChoice (F : X → Y) (xdag : X) (R : ℝ → Y → X) (αRule : Y → ℝ → ℝ) : Prop :=
  Tendsto (fun δ ↦ worstCaseError F xdag (fun yd ↦ R (αRule yd δ) yd) δ) (𝓝[>] 0) (𝓝 0)

theorem isConvergentParameterChoice_def (F : X → Y) (xdag : X) (R : ℝ → Y → X) (αRule : Y → ℝ → ℝ) :
    IsConvergentParameterChoice F xdag R αRule ↔
      Tendsto (fun δ ↦ worstCaseError F xdag (fun yd ↦ R (αRule yd δ) yd) δ) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

@[simp, grind =]
theorem isConvergentParameterChoice_iff {F : X → Y} {xdag : X} {R : ℝ → Y → X} {αRule : Y → ℝ → ℝ} :
    IsConvergentParameterChoice F xdag R αRule ↔
      Tendsto (fun δ ↦ worstCaseError F xdag (fun yd ↦ R (αRule yd δ) yd) δ) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- Real-norm characterization of `IsConvergentParameterChoice`. -/
theorem isConvergentParameterChoice_iff_forall_pos {F : X → Y} {xdag : X} {R : ℝ → Y → X}
    {αRule : Y → ℝ → ℝ} :
    IsConvergentParameterChoice F xdag R αRule ↔
      ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ yd, ‖F xdag - yd‖ ≤ δ → ‖R (αRule yd δ) yd - xdag‖ ≤ ε := by
  rw [isConvergentParameterChoice_iff, ENNReal.tendsto_nhds_zero]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)] with δ hδ yd hyd
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp ((worstCaseError_le_iff.mp hδ) yd hyd)
  · rcases eq_or_ne ε ⊤ with rfl | htop
    · exact Eventually.of_forall fun _ ↦ le_top
    · filter_upwards [h ε.toReal (ENNReal.toReal_pos hε.ne' htop)] with δ hδ
      exact worstCaseError_le_iff.mpr fun yd hyd ↦
        ENNReal.ofReal_toReal htop ▸ ENNReal.ofReal_le_ofReal (hδ yd hyd)

/-- A parameter choice rule `αRule : Y → ℝ → ℝ` is *uniformly convergent* on `M ⊆ X` if
`⨆ xdag ∈ M, worstCaseError F xdag (fun yd ↦ R (αRule yd δ) yd) δ → 0` as `δ → 0⁺`. -/
def IsUniformlyConvergentOnClass (F : X → Y) (M : Set X) (R : ℝ → Y → X)
    (αRule : Y → ℝ → ℝ) : Prop :=
  Tendsto (fun δ ↦ ⨆ xdag ∈ M, worstCaseError F xdag (fun yd ↦ R (αRule yd δ) yd) δ)
    (𝓝[>] 0) (𝓝 0)

theorem isUniformlyConvergentOnClass_def (F : X → Y) (M : Set X) (R : ℝ → Y → X)
    (αRule : Y → ℝ → ℝ) :
    IsUniformlyConvergentOnClass F M R αRule ↔
      Tendsto (fun δ ↦ ⨆ xdag ∈ M, worstCaseError F xdag (fun yd ↦ R (αRule yd δ) yd) δ)
        (𝓝[>] 0) (𝓝 0) := Iff.rfl

@[simp, grind =]
theorem isUniformlyConvergentOnClass_iff {F : X → Y} {M : Set X} {R : ℝ → Y → X}
    {αRule : Y → ℝ → ℝ} :
    IsUniformlyConvergentOnClass F M R αRule ↔
      Tendsto (fun δ ↦ ⨆ xdag ∈ M, worstCaseError F xdag (fun yd ↦ R (αRule yd δ) yd) δ)
        (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Uniform convergence on `M` implies pointwise convergence at every `xdag ∈ M`. -/
theorem IsUniformlyConvergentOnClass.isConvergentParameterChoice {F : X → Y} {M : Set X}
    {R : ℝ → Y → X} {αRule : Y → ℝ → ℝ} (hunif : IsUniformlyConvergentOnClass F M R αRule)
    {xdag : X} (hxdag : xdag ∈ M) : IsConvergentParameterChoice F xdag R αRule :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunif (fun _ ↦ bot_le)
    (fun δ ↦ le_iSup₂ (f := fun x (_ : x ∈ M) ↦
      worstCaseError F x (fun yd ↦ R (αRule yd δ) yd) δ) xdag hxdag)

end WorstCaseError

/-! ### Oracle infimum, quasi-optimality, and rate transfer -/

/-- Oracle infimum `inf_{α > 0} (φ(α) + δ / lam(α))`, defined via `sInf` on `(0, ∞)`. -/
noncomputable def oracleInf (φ lam : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sInf ((fun α ↦ φ α + δ / lam α) '' Ioi 0)

theorem oracleInf_def (φ lam : ℝ → ℝ) (δ : ℝ) :
    oracleInf φ lam δ = sInf ((fun α ↦ φ α + δ / lam α) '' Ioi 0) := rfl

/-- Restricted oracle infimum `inf_{α ∈ I} (φ(α) + δ / lam(α))` over `I ⊆ ℝ`. -/
noncomputable def oracleInfOn (I : Set ℝ) (φ lam : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sInf ((fun α ↦ φ α + δ / lam α) '' I)

theorem oracleInfOn_def (I : Set ℝ) (φ lam : ℝ → ℝ) (δ : ℝ) :
    oracleInfOn I φ lam δ = sInf ((fun α ↦ φ α + δ / lam α) '' I) := rfl

@[simp, grind =]
theorem oracleInfOn_Ioi (φ lam : ℝ → ℝ) (δ : ℝ) :
    oracleInfOn (Ioi 0) φ lam δ = oracleInf φ lam δ := rfl

private lemma bddBelow_oracle_image {I : Set ℝ} {φ lam : ℝ → ℝ} {δ : ℝ} (hI : I ⊆ Ioi 0)
    (hφ : IsIndexFunction φ) (hlam : IsIndexFunction lam) (hδ : 0 ≤ δ) :
    BddBelow ((fun α ↦ φ α + δ / lam α) '' I) :=
  ⟨0, by
    rintro _ ⟨α, hα, rfl⟩
    exact add_nonneg (hφ.nonneg (hI hα)) (div_nonneg hδ (hlam.nonneg (hI hα)))⟩

/-- Upper bound on `oracleInfOn` by evaluating at `α ∈ I` when `I ⊆ (0, ∞)`. -/
theorem oracleInfOn_le {I : Set ℝ} {φ lam : ℝ → ℝ} {δ α : ℝ} (hI : I ⊆ Ioi 0) (hα : α ∈ I)
    (hφ : IsIndexFunction φ) (hlam : IsIndexFunction lam) (hδ : 0 ≤ δ) :
    oracleInfOn I φ lam δ ≤ φ α + δ / lam α :=
  csInf_le (bddBelow_oracle_image hI hφ hlam hδ) ⟨α, hα, rfl⟩

/-- Lower bound on `oracleInfOn` on a nonempty parameter set `I`. -/
theorem le_oracleInfOn {I : Set ℝ} {φ lam : ℝ → ℝ} {δ B : ℝ} (hI : I.Nonempty)
    (hB : ∀ α ∈ I, B ≤ φ α + δ / lam α) : B ≤ oracleInfOn I φ lam δ :=
  le_csInf (hI.image _) (by rintro _ ⟨α, hα, rfl⟩; exact hB α hα)

/-- Nonnegativity of `oracleInfOn` on a nonempty subset `I ⊆ (0, ∞)` for `δ ≥ 0`. -/
theorem oracleInfOn_nonneg {I : Set ℝ} {φ lam : ℝ → ℝ} {δ : ℝ} (hI_ne : I.Nonempty)
    (hI : I ⊆ Ioi 0) (hφ : IsIndexFunction φ) (hlam : IsIndexFunction lam) (hδ : 0 ≤ δ) :
    0 ≤ oracleInfOn I φ lam δ :=
  le_oracleInfOn hI_ne fun _ hα ↦
    add_nonneg (hφ.nonneg (hI hα)) (div_nonneg hδ (hlam.nonneg (hI hα)))

/-- Upper bound on `oracleInf` by evaluating at any `α > 0`. -/
theorem oracleInf_le {φ lam : ℝ → ℝ} {δ α : ℝ} (hα : 0 < α) (hφ : IsIndexFunction φ)
    (hlam : IsIndexFunction lam) (hδ : 0 ≤ δ) : oracleInf φ lam δ ≤ φ α + δ / lam α :=
  oracleInfOn_le Subset.rfl hα hφ hlam hδ

/-- Greatest-lower-bound introduction rule for `oracleInf`. -/
theorem le_oracleInf {φ lam : ℝ → ℝ} {δ B : ℝ} (hB : ∀ α > 0, B ≤ φ α + δ / lam α) :
    B ≤ oracleInf φ lam δ := le_oracleInfOn ⟨1, zero_lt_one⟩ hB

/-- Nonnegativity of `oracleInf` for index functions `φ, lam` and `δ ≥ 0`. -/
theorem oracleInf_nonneg {φ lam : ℝ → ℝ} {δ : ℝ} (hφ : IsIndexFunction φ)
    (hlam : IsIndexFunction lam) (hδ : 0 ≤ δ) : 0 ≤ oracleInf φ lam δ :=
  oracleInfOn_nonneg ⟨1, zero_lt_one⟩ Subset.rfl hφ hlam hδ

/-- Restricting the infimum from `(0, ∞)` to a nonempty `I ⊆ (0, ∞)` does not decrease it. -/
theorem oracleInf_le_oracleInfOn {I : Set ℝ} {φ lam : ℝ → ℝ} {δ : ℝ} (hI_ne : I.Nonempty)
    (hI : I ⊆ Ioi 0) (hφ : IsIndexFunction φ) (hlam : IsIndexFunction lam) (hδ : 0 ≤ δ) :
    oracleInf φ lam δ ≤ oracleInfOn I φ lam δ :=
  le_oracleInfOn hI_ne fun _ hα ↦ oracleInf_le (hI hα) hφ hlam hδ

/-- Strict positivity of `oracleInf φ lam δ` for index functions `φ, lam` and `δ > 0`. -/
theorem oracleInf_pos {φ lam : ℝ → ℝ} {δ : ℝ} (hφ : IsIndexFunction φ)
    (hlam : IsIndexFunction lam) (hδ : 0 < δ) : 0 < oracleInf φ lam δ := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  refine (lt_min (hφ.pos h1) (div_pos hδ (hlam.pos h1))).trans_le (le_oracleInf fun α hα ↦ ?_)
  rcases le_total 1 α with hle | hle
  · exact (min_le_left _ _).trans
      ((hφ.monotoneOn h1 hα hle).trans (le_add_of_nonneg_right (div_nonneg hδ.le (hlam.nonneg hα))))
  · exact (min_le_right _ _).trans
      ((div_le_div_of_nonneg_left hδ.le (hlam.pos hα) (hlam.monotoneOn hα h1 hle)).trans
        (le_add_of_nonneg_left (hφ.nonneg hα)))

/-- `oracleInf φ lam δ` tends to `0` as `δ → 0⁺` for index functions `φ` and `lam`. -/
theorem tendsto_oracleInf_zero {φ lam : ℝ → ℝ} (hφ : IsIndexFunction φ)
    (hlam : IsIndexFunction lam) : Tendsto (oracleInf φ lam) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ.tendsto_zero (ε / 2) (half_pos hε)
  have hα_pos : 0 < η / 2 := half_pos hη_pos
  have hφα : φ (η / 2) < ε / 2 := by
    have hd := hη hα_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
      exact half_lt_self hη_pos)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hφ.pos hα_pos)] at hd
  have hlam_α : 0 < lam (η / 2) := hlam.pos hα_pos
  refine ⟨(ε / 2) * lam (η / 2), mul_pos (half_pos hε) hlam_α, fun δ hδ_pos hδ_dist ↦ ?_⟩
  have hδ : 0 < δ := hδ_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at hδ_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (oracleInf_nonneg hφ hlam hδ.le)]
  linarith [oracleInf_le hα_pos hφ hlam hδ.le, (div_lt_iff₀ hlam_α).mpr hδ_dist]

/-- A parameter choice `αStar : ℝ → ℝ` is *quasi-optimal* on `(0, δ₀]` relative to `(φ, lam)` for
`xReg : ℝ → ℝ → X` and target `xdag : X` if `‖xReg (αStar δ) δ - xdag‖ ≤ c₂ * oracleInf φ lam δ`
for all `δ ∈ (0, δ₀]` and some `c₂ > 0`. -/
def IsQuasiOptimal {X : Type*} [SeminormedAddCommGroup X] (xdag : X) (xReg : ℝ → ℝ → X)
    (φ lam : ℝ → ℝ) (δ₀ : ℝ) (αStar : ℝ → ℝ) : Prop :=
  ∃ c₂ > 0, ∀ δ ∈ Ioc 0 δ₀, ‖xReg (αStar δ) δ - xdag‖ ≤ c₂ * oracleInf φ lam δ

theorem isQuasiOptimal_def {X : Type*} [SeminormedAddCommGroup X] (xdag : X) (xReg : ℝ → ℝ → X)
    (φ lam : ℝ → ℝ) (δ₀ : ℝ) (αStar : ℝ → ℝ) :
    IsQuasiOptimal xdag xReg φ lam δ₀ αStar ↔
      ∃ c₂ > 0, ∀ δ ∈ Ioc 0 δ₀, ‖xReg (αStar δ) δ - xdag‖ ≤ c₂ * oracleInf φ lam δ := Iff.rfl

@[simp, grind =]
theorem isQuasiOptimal_iff {X : Type*} [SeminormedAddCommGroup X] {xdag : X} {xReg : ℝ → ℝ → X}
    {φ lam : ℝ → ℝ} {δ₀ : ℝ} {αStar : ℝ → ℝ} :
    IsQuasiOptimal xdag xReg φ lam δ₀ αStar ↔
      ∃ c₂ > 0, ∀ δ ∈ Ioc 0 δ₀, ‖xReg (αStar δ) δ - xdag‖ ≤ c₂ * oracleInf φ lam δ := Iff.rfl

/-- Rate transfer for quasi-optimal parameter choices: if an eventually positive rule `αPlus`
achieves `φ (αPlus δ) + δ / lam (αPlus δ) = O(ϱ δ)` as `δ → 0⁺`, then any quasi-optimal `αStar`
achieves `‖xReg (αStar δ) δ - xdag‖ = O(ϱ δ)` as `δ → 0⁺`. -/
theorem quasiOptimal_rate_guarantee {X : Type*} [SeminormedAddCommGroup X] {xdag : X}
    {xReg : ℝ → ℝ → X} {φ lam ϱ : ℝ → ℝ} {δ₀ : ℝ} {αStar αPlus : ℝ → ℝ}
    (hφ : IsIndexFunction φ) (hlam : IsIndexFunction lam) (hδ₀ : 0 < δ₀)
    (hqo : IsQuasiOptimal xdag xReg φ lam δ₀ αStar) (hαPlus : ∀ᶠ δ in 𝓝[>] 0, 0 < αPlus δ)
    (hrate : (fun δ ↦ φ (αPlus δ) + δ / lam (αPlus δ)) =O[𝓝[>] 0] ϱ) :
    (fun δ ↦ ‖xReg (αStar δ) δ - xdag‖) =O[𝓝[>] 0] ϱ := by
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := hqo
  refine (IsBigO.of_bound c₂ ?_).trans hrate
  filter_upwards [Ioc_mem_nhdsGT hδ₀, hαPlus] with δ hδ hα_pos
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
    (add_nonneg (hφ.nonneg hα_pos) (div_nonneg hδ.1.le (hlam.nonneg hα_pos)))]
  exact (hc₂ δ hδ).trans
    (mul_le_mul_of_nonneg_left (oracleInf_le hα_pos hφ hlam hδ.1.le) hc₂_pos.le)

/-- Convergence of any quasi-optimal parameter choice:
`‖xReg (αStar δ) δ - xdag‖ → 0` as `δ → 0⁺`. -/
theorem quasiOptimal_tendsto_zero {X : Type*} [SeminormedAddCommGroup X] {xdag : X}
    {xReg : ℝ → ℝ → X} {φ lam : ℝ → ℝ} {δ₀ : ℝ} {αStar : ℝ → ℝ}
    (hφ : IsIndexFunction φ) (hlam : IsIndexFunction lam) (hδ₀ : 0 < δ₀)
    (hqo : IsQuasiOptimal xdag xReg φ lam δ₀ αStar) :
    Tendsto (fun δ ↦ ‖xReg (αStar δ) δ - xdag‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c₂, _, hc₂⟩ := hqo
  have hlim : Tendsto (fun δ ↦ c₂ * oracleInf φ lam δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_oracleInf_zero hφ hlam).const_mul c₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ; exact hc₂ δ hδ

/-! ### Two-sided oracle bound for power-type noise amplification -/

/-- Two-sided oracle bound for `λ(α) = α ^ κ / K₂`: if `αPlus > 0` satisfies
`φ αPlus ≤ c₃ * (δ / noiseLambda K₂ κ αPlus)` and
`δ / noiseLambda K₂ κ (ϱ * αPlus) ≤ c₄ * φ (ϱ * αPlus)` with `c₃, c₄ > 0` and `ϱ ≥ 1`, then
`φ αPlus + δ / noiseLambda K₂ κ αPlus ≤
  (ϱ ^ κ * (1 + max c₃ c₄)) * oracleInf φ (noiseLambda K₂ κ) δ`. -/
theorem oracle_bound_of_two_sided {φ : ℝ → ℝ} {K₂ κ δ αPlus c₃ c₄ ϱ : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hαPlus : 0 < αPlus)
    (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) (hϱ : 1 ≤ ϱ)
    (hle_low : φ αPlus ≤ c₃ * (δ / noiseLambda K₂ κ αPlus))
    (hle_high : δ / noiseLambda K₂ κ (ϱ * αPlus) ≤ c₄ * φ (ϱ * αPlus)) :
    φ αPlus + δ / noiseLambda K₂ κ αPlus ≤
      (ϱ ^ κ * (1 + max c₃ c₄)) * oracleInf φ (noiseLambda K₂ κ) δ := by
  have hϱ_pos : 0 < ϱ := zero_lt_one.trans_le hϱ
  have hϱα_pos : 0 < ϱ * αPlus := mul_pos hϱ_pos hαPlus
  have hϱκ_ge_one : 1 ≤ ϱ ^ κ := Real.one_le_rpow hϱ hκ.le
  have hϱκ_pos : 0 < ϱ ^ κ := zero_lt_one.trans_le hϱκ_ge_one
  set C := ϱ ^ κ * (1 + max c₃ c₄)
  have hC_pos : 0 < C := mul_pos hϱκ_pos (add_pos zero_lt_one (lt_max_of_lt_right hc₄))
  suffices hpt : ∀ α > 0, φ αPlus + δ / noiseLambda K₂ κ αPlus ≤
      C * (φ α + δ / noiseLambda K₂ κ α) by
    have hdiv : ∀ α > 0, (φ αPlus + δ / noiseLambda K₂ κ αPlus) / C ≤
        φ α + δ / noiseLambda K₂ κ α :=
      fun α hα ↦ (div_le_iff₀ hC_pos).mpr (by linarith [hpt α hα])
    linarith [(div_le_iff₀ hC_pos).mp (le_oracleInf hdiv)]
  intro α hα
  have hlam := isIndexFunction_noiseLambda hK₂ hκ
  rcases le_total α (ϱ * αPlus) with hα_le | hα_ge
  · have hlam_le : noiseLambda K₂ κ α ≤ ϱ ^ κ * noiseLambda K₂ κ αPlus :=
      (hlam.monotoneOn hα hϱα_pos hα_le).trans_eq (noiseLambda_mul hϱ_pos.le hαPlus.le)
    have hdiv_le : δ / noiseLambda K₂ κ αPlus ≤ ϱ ^ κ * (δ / noiseLambda K₂ κ α) := by
      calc
        δ / noiseLambda K₂ κ αPlus = ϱ ^ κ * (δ / (ϱ ^ κ * noiseLambda K₂ κ αPlus)) := by
          rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hϱκ_pos.ne']
        _ ≤ ϱ ^ κ * (δ / noiseLambda K₂ κ α) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hδ (noiseLambda_pos hK₂ κ hα) hlam_le) hϱκ_pos.le
    calc
      φ αPlus + δ / noiseLambda K₂ κ αPlus ≤ (c₃ + 1) * (δ / noiseLambda K₂ κ αPlus) := by linarith
      _ ≤ (c₃ + 1) * (ϱ ^ κ * (δ / noiseLambda K₂ κ α)) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = (ϱ ^ κ * (c₃ + 1)) * (δ / noiseLambda K₂ κ α) := by ring
      _ ≤ C * (δ / noiseLambda K₂ κ α) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [le_max_left c₃ c₄]) hϱκ_pos.le)
          (div_nonneg hδ (hlam.nonneg hα))
      _ ≤ C * (φ α + δ / noiseLambda K₂ κ α) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hφ.nonneg hα)) hC_pos.le
  · have hdiv_αPlus : δ / noiseLambda K₂ κ αPlus ≤ c₄ * ϱ ^ κ * φ (ϱ * αPlus) := by
      calc
        δ / noiseLambda K₂ κ αPlus = ϱ ^ κ * (δ / noiseLambda K₂ κ (ϱ * αPlus)) := by
          rw [noiseLambda_mul hϱ_pos.le hαPlus.le, div_mul_eq_div_div_swap,
            mul_div_cancel₀ _ hϱκ_pos.ne']
        _ ≤ ϱ ^ κ * (c₄ * φ (ϱ * αPlus)) := mul_le_mul_of_nonneg_left hle_high hϱκ_pos.le
        _ = c₄ * ϱ ^ κ * φ (ϱ * αPlus) := by ring
    have hφ_step : φ αPlus ≤ φ (ϱ * αPlus) :=
      hφ.monotoneOn hαPlus hϱα_pos (le_mul_of_one_le_left hαPlus.le hϱ)
    have hc₄_le : 1 + c₄ * ϱ ^ κ ≤ C := by nlinarith [le_max_right c₃ c₄]
    calc
      φ αPlus + δ / noiseLambda K₂ κ αPlus ≤ (1 + c₄ * ϱ ^ κ) * φ (ϱ * αPlus) := by linarith
      _ ≤ C * φ (ϱ * αPlus) := mul_le_mul_of_nonneg_right hc₄_le (hφ.nonneg hϱα_pos)
      _ ≤ C * φ α := mul_le_mul_of_nonneg_left (hφ.monotoneOn hϱα_pos hα hα_ge) hC_pos.le
      _ ≤ C * (φ α + δ / noiseLambda K₂ κ α) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg hδ (hlam.nonneg hα)))
          hC_pos.le

/-! ### Geometric parameter grid, oracle subset, and balancing principles -/

/-- The `j`-th point `α_j = q ^ j * α₀` of the geometric regularization grid. -/
noncomputable def geomGridPoint (α₀ q : ℝ) (j : ℕ) : ℝ := q ^ j * α₀

theorem geomGridPoint_def (α₀ q : ℝ) (j : ℕ) : geomGridPoint α₀ q j = q ^ j * α₀ := rfl

@[simp, grind =]
theorem geomGridPoint_zero (α₀ q : ℝ) : geomGridPoint α₀ q 0 = α₀ := by simp [geomGridPoint]

@[simp, grind =]
theorem geomGridPoint_succ (α₀ q : ℝ) (j : ℕ) :
    geomGridPoint α₀ q (j + 1) = q * geomGridPoint α₀ q j := by
  rw [geomGridPoint, geomGridPoint, pow_succ', mul_assoc]

/-- Strict positivity of `geomGridPoint α₀ q j` when `α₀ > 0` and `q > 0`. -/
theorem geomGridPoint_pos {α₀ q : ℝ} (hα₀ : 0 < α₀) (hq : 0 < q) (j : ℕ) :
    0 < geomGridPoint α₀ q j := mul_pos (pow_pos hq j) hα₀

/-- Strict monotonicity of `j ↦ geomGridPoint α₀ q j` for `α₀ > 0` and `q > 1`. -/
theorem strictMono_geomGridPoint {α₀ q : ℝ} (hα₀ : 0 < α₀) (hq : 1 < q) :
    StrictMono (geomGridPoint α₀ q) :=
  fun _ _ hij ↦ mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hq hij) hα₀

/-- Injectivity of `geomGridPoint α₀ q` for `α₀ > 0` and `q > 1`. -/
theorem geomGridPoint_injective {α₀ q : ℝ} (hα₀ : 0 < α₀) (hq : 1 < q) :
    Function.Injective (geomGridPoint α₀ q) := (strictMono_geomGridPoint hα₀ hq).injective

@[simp]
theorem geomGridPoint_le_iff {α₀ q : ℝ} (hα₀ : 0 < α₀) (hq : 1 < q) {i j : ℕ} :
    geomGridPoint α₀ q i ≤ geomGridPoint α₀ q j ↔ i ≤ j :=
  (strictMono_geomGridPoint hα₀ hq).le_iff_le

@[simp]
theorem geomGridPoint_lt_iff {α₀ q : ℝ} (hα₀ : 0 < α₀) (hq : 1 < q) {i j : ℕ} :
    geomGridPoint α₀ q i < geomGridPoint α₀ q j ↔ i < j :=
  (strictMono_geomGridPoint hα₀ hq).lt_iff_lt

/-- Finite geometric regularization grid `Δ_δ = {q ^ j * α₀ : 0 ≤ j ≤ N}`. -/
noncomputable def geomGrid (α₀ q : ℝ) (N : ℕ) : Finset ℝ :=
  (Finset.range (N + 1)).image (geomGridPoint α₀ q)

theorem geomGrid_def (α₀ q : ℝ) (N : ℕ) :
    geomGrid α₀ q N = (Finset.range (N + 1)).image (geomGridPoint α₀ q) := rfl

@[simp, grind =]
theorem mem_geomGrid_iff {α₀ q : ℝ} {N : ℕ} {α : ℝ} :
    α ∈ geomGrid α₀ q N ↔ ∃ j ≤ N, geomGridPoint α₀ q j = α := by
  simp only [geomGrid, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- Every grid index `j ≤ N` defines an element of `geomGrid α₀ q N`. -/
theorem geomGridPoint_mem_geomGrid {α₀ q : ℝ} {N j : ℕ} (hj : j ≤ N) :
    geomGridPoint α₀ q j ∈ geomGrid α₀ q N := mem_geomGrid_iff.mpr ⟨j, hj, rfl⟩

/-- The initial point `α₀` always belongs to `geomGrid α₀ q N`. -/
theorem α₀_mem_geomGrid (α₀ q : ℝ) (N : ℕ) : α₀ ∈ geomGrid α₀ q N := by
  simpa only [geomGridPoint_zero] using geomGridPoint_mem_geomGrid (Nat.zero_le N)

/-- `geomGrid α₀ q N` is unconditionally nonempty. -/
theorem geomGrid_nonempty (α₀ q : ℝ) (N : ℕ) : (geomGrid α₀ q N).Nonempty :=
  ⟨α₀, α₀_mem_geomGrid α₀ q N⟩

/-- Every element of `geomGrid α₀ q N` lies in `[α₀, α_N]` when `α₀ > 0` and `q > 1`. -/
theorem mem_Icc_of_mem_geomGrid {α₀ q : ℝ} {N : ℕ} {α : ℝ} (hα₀ : 0 < α₀) (hq : 1 < q)
    (hα : α ∈ geomGrid α₀ q N) : α ∈ Icc α₀ (geomGridPoint α₀ q N) := by
  obtain ⟨j, hj, rfl⟩ := mem_geomGrid_iff.mp hα
  exact ⟨by simpa only [geomGridPoint_zero] using (geomGridPoint_le_iff hα₀ hq).mpr (Nat.zero_le j),
    (geomGridPoint_le_iff hα₀ hq).mpr hj⟩

/-- Every element of `geomGrid α₀ q N` is strictly positive when `α₀ > 0` and `q > 0`. -/
theorem pos_of_mem_geomGrid {α₀ q : ℝ} {N : ℕ} {α : ℝ} (hα₀ : 0 < α₀) (hq : 0 < q)
    (hα : α ∈ geomGrid α₀ q N) : 0 < α := by
  obtain ⟨j, _, rfl⟩ := mem_geomGrid_iff.mp hα; exact geomGridPoint_pos hα₀ hq j

/-- Non-vacuity of the geometric grid coverage bounds: for any `c₅, c₆ > 0`, `c₇ ≥ c₆`, `q > 1`,
`κ : ℝ`, and `δ > 0`, there exist `α₀ > 0` and `N : ℕ` with `α₀ ≤ c₅ * δ ^ (1 / κ)` and
`c₆ ≤ geomGridPoint α₀ q N ≤ c₇`. -/
theorem exists_geomGrid_bounds {c₅ c₆ c₇ q κ δ : ℝ} (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
    (hc₆₇ : c₆ ≤ c₇) (hq : 1 < q) (hδ : 0 < δ) :
    ∃ α₀ > 0, ∃ N : ℕ, α₀ ≤ c₅ * δ ^ (1 / κ) ∧
      c₆ ≤ geomGridPoint α₀ q N ∧ geomGridPoint α₀ q N ≤ c₇ := by
  have hbound_pos : 0 < c₅ * δ ^ (1 / κ) := mul_pos hc₅ (Real.rpow_pos_of_pos hδ (1 / κ))
  obtain ⟨N, hN⟩ := exists_nat_gt ((c₆ / (c₅ * δ ^ (1 / κ))) / (q - 1))
  have hbern : 1 + (N : ℝ) * (q - 1) ≤ q ^ N := one_add_mul_sub_le_pow (by linarith : -1 ≤ q) N
  have hlt : c₆ / (c₅ * δ ^ (1 / κ)) < q ^ N := by
    linarith [(div_lt_iff₀ (sub_pos.mpr hq)).mp hN]
  have hqN_pos : 0 < q ^ N := pow_pos (zero_lt_one.trans hq) N
  refine ⟨c₆ / q ^ N, div_pos hc₆ hqN_pos, N,
    (div_le_iff₀ hqN_pos).mpr (by linarith [(div_lt_iff₀ hbound_pos).mp hlt]), ?_, ?_⟩
  · rw [geomGridPoint, mul_div_cancel₀ _ hqN_pos.ne']
  · rw [geomGridPoint, mul_div_cancel₀ _ hqN_pos.ne']; exact hc₆₇

/-- Unimplementable oracle set `M_δ = {α ∈ Δ_δ : φ(α) ≤ σ * (δ / lam(α))}`. -/
noncomputable def oracleSet (α₀ q : ℝ) (N : ℕ) (φ lam : ℝ → ℝ) (σ δ : ℝ) : Finset ℝ :=
  (geomGrid α₀ q N).filter (fun α ↦ φ α ≤ σ * (δ / lam α))

theorem oracleSet_def (α₀ q : ℝ) (N : ℕ) (φ lam : ℝ → ℝ) (σ δ : ℝ) :
    oracleSet α₀ q N φ lam σ δ = (geomGrid α₀ q N).filter (fun α ↦ φ α ≤ σ * (δ / lam α)) := rfl

@[simp, grind =]
theorem mem_oracleSet_iff {α₀ q : ℝ} {N : ℕ} {φ lam : ℝ → ℝ} {σ δ α : ℝ} :
    α ∈ oracleSet α₀ q N φ lam σ δ ↔ α ∈ geomGrid α₀ q N ∧ φ α ≤ σ * (δ / lam α) :=
  Finset.mem_filter

/-- `oracleSet` is always a subset of `geomGrid`. -/
theorem oracleSet_subset_geomGrid (α₀ q : ℝ) (N : ℕ) (φ lam : ℝ → ℝ) (σ δ : ℝ) :
    oracleSet α₀ q N φ lam σ δ ⊆ geomGrid α₀ q N := Finset.filter_subset _ _

/-- Downward closure of `oracleSet` on the geometric grid. -/
theorem geomGridPoint_mem_oracleSet_of_le {α₀ q : ℝ} {N j k : ℕ} {φ lam : ℝ → ℝ} {σ δ : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hlam : IsIndexFunction lam)
    (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (hjk : j ≤ k)
    (hk : geomGridPoint α₀ q k ∈ oracleSet α₀ q N φ lam σ δ) :
    geomGridPoint α₀ q j ∈ oracleSet α₀ q N φ lam σ δ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  obtain ⟨hk_mem, hk_ineq⟩ := mem_oracleSet_iff.mp hk
  obtain ⟨k', hk'N, hk_eq⟩ := mem_geomGrid_iff.mp hk_mem
  cases geomGridPoint_injective hα₀ hq hk_eq
  refine mem_oracleSet_iff.mpr ⟨geomGridPoint_mem_geomGrid (hjk.trans hk'N), ?_⟩
  have hαj_pos : 0 < geomGridPoint α₀ q j := geomGridPoint_pos hα₀ hq_pos j
  have hαk_pos : 0 < geomGridPoint α₀ q k := geomGridPoint_pos hα₀ hq_pos k
  have hle_grid : geomGridPoint α₀ q j ≤ geomGridPoint α₀ q k :=
    (geomGridPoint_le_iff hα₀ hq).mpr hjk
  exact (hφ.monotoneOn hαj_pos hαk_pos hle_grid).trans
    (hk_ineq.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hδ (hlam.pos hαj_pos) (hlam.monotoneOn hαj_pos hαk_pos hle_grid))
      hσ))

/-- When `M_δ` is nonempty and `M_δ ≠ Δ_δ`, `α_+ = max' M_δ` satisfies both oracle inequalities at
`α_+` and `q * α_+`. -/
theorem oracleSet_max'_two_sided {α₀ q : ℝ} {N : ℕ} {φ lam : ℝ → ℝ} {σ δ : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hlam : IsIndexFunction lam)
    (hσ : 0 < σ) (hδ : 0 ≤ δ) (hne : (oracleSet α₀ q N φ lam σ δ).Nonempty)
    (hproper : oracleSet α₀ q N φ lam σ δ ≠ geomGrid α₀ q N) :
    let αPlus := (oracleSet α₀ q N φ lam σ δ).max' hne
    0 < αPlus ∧ φ αPlus ≤ σ * (δ / lam αPlus) ∧
      δ / lam (q * αPlus) ≤ (1 / σ) * φ (q * αPlus) := by
  intro αPlus
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hmem : αPlus ∈ oracleSet α₀ q N φ lam σ δ := Finset.max'_mem _ hne
  obtain ⟨hgrid, hlow⟩ := mem_oracleSet_iff.mp hmem
  obtain ⟨k, hkN, hk_eq⟩ := mem_geomGrid_iff.mp hgrid
  have hk_lt_N : k < N := by
    rcases eq_or_lt_of_le hkN with rfl | hlt
    · refine absurd (Finset.Subset.antisymm (oracleSet_subset_geomGrid _ _ _ _ _ _ _)
        fun α hα ↦ ?_) hproper
      obtain ⟨j, hjN, rfl⟩ := mem_geomGrid_iff.mp hα
      exact geomGridPoint_mem_oracleSet_of_le hα₀ hq hφ hlam hσ.le hδ hjN (hk_eq.symm ▸ hmem)
    · exact hlt
  have hsucc_grid : q * αPlus ∈ geomGrid α₀ q N := by
    rw [← hk_eq, ← geomGridPoint_succ]
    exact geomGridPoint_mem_geomGrid (Nat.succ_le_of_lt hk_lt_N)
  have hαPlus_pos : 0 < αPlus := pos_of_mem_geomGrid hα₀ hq_pos hgrid
  have hgt : σ * (δ / lam (q * αPlus)) < φ (q * αPlus) := lt_of_not_ge fun h ↦
    not_lt_of_ge (Finset.le_max' _ _ (mem_oracleSet_iff.mpr ⟨hsucc_grid, h⟩))
      (lt_mul_of_one_lt_left hαPlus_pos hq)
  refine ⟨hαPlus_pos, hlow, ?_⟩
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hσ, mul_comm]; exact hgt.le

/-- When `M_δ` is nonempty and `M_δ ≠ Δ_δ` for `λ = noiseLambda K₂ κ`, `max' M_δ` satisfies the
oracle inequality with constant `q ^ κ * (1 + max σ (1 / σ))`. -/
theorem oracleSet_max'_oracle_bound {α₀ q : ℝ} {N : ℕ} {φ : ℝ → ℝ} {K₂ κ σ δ : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hne : (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).Nonempty)
    (hproper : oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ≠ geomGrid α₀ q N) :
    let αPlus := (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).max' hne
    φ αPlus + δ / noiseLambda K₂ κ αPlus ≤
      (q ^ κ * (1 + max σ (1 / σ))) * oracleInf φ (noiseLambda K₂ κ) δ := by
  intro αPlus
  obtain ⟨hαPlus_pos, hlow, hhigh⟩ :=
    oracleSet_max'_two_sided hα₀ hq hφ (isIndexFunction_noiseLambda hK₂ hκ) hσ hδ hne hproper
  exact oracle_bound_of_two_sided hφ hK₂ hκ hδ hαPlus_pos hσ (one_div_pos.mpr hσ) hq.le hlow hhigh

end Papers.arxiv_2012_11216
