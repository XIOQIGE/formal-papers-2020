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

public import Papers.arxiv_2012_11216.BalancingConstants
public import Papers.arxiv_2012_11216.ErrorDecomposition
public import Papers.arxiv_2012_11216.ExponentialScale

/-!
# Oversmoothing Balancing Principles: Rates, Convergence, and Exponential Growth Instantiation

Combines oversmoothing error decompositions (`ErrorDecomposition`), quasi-optimality and interval
oracle bounds for all three balancing principles (`BalancingPrinciples`), and the exponential growth
model (`ExponentialScale`) from `hhmp.tex` Sections 3.4 & 4.1–4.2 (`arXiv:2012.11216v1`).

## Formalization Notes
None.
-/

public section

open Asymptotics Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2012_11216

section Helpers

private lemma osLam_eq (c_a a : ℝ) :
    oversmoothingLambda c_a a = noiseLambda (oversmoothingK2 c_a) (a / (2 * a + 2)) :=
  funext (oversmoothingLambda_def c_a a)

private abbrev BalParam (X : Type*) := ℝ → ℝ → ℕ → (ℝ → X) → (ℝ → ℝ) → ℝ → ℝ → ℝ

private noncomputable abbrev lamN (c_a a : ℝ) :=
  noiseLambda (oversmoothingK2 c_a) (a / (2 * a + 2))

private abbrev GridOracle {X : Type*} [SeminormedAddCommGroup X] (p : BalParam X)
    (a c_a δ₀ q τL : ℝ) (α₀ : ℝ → ℝ) (N : ℝ → ℕ) :=
  ∀ {φ : ℝ → ℝ}, IsIndexFunction φ → ∃ c₂ > 0, ∀ {xdag : X} {xReg : ℝ → X} {δ : ℝ},
    δ ∈ Ioc 0 δ₀ → (∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / oversmoothingLambda c_a a α) →
    ‖xReg (p (α₀ δ) q (N δ) xReg (oversmoothingLambda c_a a) τL δ) - xdag‖ ≤
      c₂ * oracleInf φ (oversmoothingLambda c_a a) δ

private abbrev IccOracle {X : Type*} [SeminormedAddCommGroup X] (p : BalParam X)
    (a c_a q τL : ℝ) (α₀ : ℝ → ℝ) (N : ℝ → ℕ) :=
  ∃ C₂ : ℝ, ∀ {xdag : X} {xReg : ℝ → X} {φ : ℝ → ℝ} {δ : ℝ}, 0 < α₀ δ → IsIndexFunction φ →
    0 < δ → (∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / oversmoothingLambda c_a a α) →
    ‖xReg (p (α₀ δ) q (N δ) xReg (oversmoothingLambda c_a a) τL δ) - xdag‖ ≤ C₂ *
      oracleInfOn (Icc (α₀ δ) (geomGridPoint (α₀ δ) q (N δ))) φ (oversmoothingLambda c_a a) δ

private lemma gridOracle_of {X : Type*} [SeminormedAddCommGroup X] {p : BalParam X}
    {a c_a δ₀ q τL : ℝ} {α₀ : ℝ → ℝ} {N : ℝ → ℕ} {C : (ℝ → ℝ) → ℝ} (ha : 0 < a) (hδ₀ : 0 < δ₀)
    (hbd : ∀ {xdag : X} {xReg : ℝ → X} {φ : ℝ → ℝ} {δ : ℝ}, IsIndexFunction φ →
      0 < oversmoothingK2 c_a → 0 < a / (2 * a + 2) → δ ∈ Ioc 0 δ₀ →
      (∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / lamN c_a a α) → 0 < C φ ∧ ‖xReg (p (α₀ δ) q
        (N δ) xReg (lamN c_a a) τL δ) - xdag‖ ≤ C φ * oracleInf φ (lamN c_a a) δ) :
    GridOracle p a c_a δ₀ q τL α₀ N := fun {φ} hφ ↦
  have hK2 := oversmoothingK2_pos c_a; have ha2 : 0 < a / (2 * a + 2) := div_pos ha (by positivity)
  ⟨C φ, (hbd (xdag := 0) (xReg := fun _ ↦ 0) hφ hK2 ha2 ⟨hδ₀, le_rfl⟩ fun α hα ↦ by
      rw [sub_self, norm_zero]; exact add_nonneg (hφ.nonneg hα)
        (div_nonneg hδ₀.le (noiseLambda_nonneg hK2 _ hα.le))).1,
    fun hδ herr ↦ by rw [osLam_eq] at herr ⊢; exact (hbd hφ hK2 ha2 hδ herr).2⟩

private lemma iccOracle_of {X : Type*} [SeminormedAddCommGroup X] {p : BalParam X}
    {a c_a q τL : ℝ} {α₀ : ℝ → ℝ} {N : ℝ → ℕ} (C₂ : ℝ) (ha : 0 < a)
    (hbd : ∀ {xdag : X} {xReg : ℝ → X} {φ : ℝ → ℝ} {δ : ℝ}, 0 < α₀ δ → IsIndexFunction φ →
      0 < oversmoothingK2 c_a → 0 < a / (2 * a + 2) → 0 < δ → (∀ α > 0, ‖xReg α - xdag‖ ≤
        φ α + δ / lamN c_a a α) → ‖xReg (p (α₀ δ) q (N δ) xReg (lamN c_a a) τL δ) - xdag‖ ≤
        C₂ * oracleInfOn (Icc (α₀ δ) (geomGridPoint (α₀ δ) q (N δ))) φ (lamN c_a a) δ) :
    IccOracle p a c_a q τL α₀ N :=
  ⟨C₂, fun hα₀ hφ hδ herr ↦ by
    rw [osLam_eq] at herr ⊢
    exact hbd hα₀ hφ (oversmoothingK2_pos c_a) (div_pos ha (by positivity)) hδ herr⟩

section
variable {X : Type*} [SeminormedAddCommGroup X] {a c_a δ₀ q c₅ c₆ c₇ τL : ℝ} {α₀ : ℝ → ℝ}
  {N : ℝ → ℕ}
section
variable (ha : 0 < a) (hδ₀ : 0 < δ₀) (hq : 1 < q) (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
  (hτL : 1 + q ^ (-(a / (2 * a + 2))) < τL) (hgrid : ∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧
    α₀ δ ≤ c₅ * δ ^ (1 / (a / (2 * a + 2))) ∧ c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧
    geomGridPoint (α₀ δ) q (N δ) ≤ c₇)
include ha hδ₀ hq hc₅ hc₆ hτL hgrid
private lemma go1 : GridOracle (X := X) balancingParamFirst a c_a δ₀ q τL α₀ N :=
  gridOracle_of ha hδ₀ fun hφ hK ha2 hδ ↦
    balancingFirst_le_oracleInf hφ hK ha2 hq hc₅ hc₆ hτL hδ (hgrid _ hδ)
private lemma go2 : GridOracle (X := X) balancingParamStd a c_a δ₀ q τL α₀ N :=
  gridOracle_of ha hδ₀ fun hφ hK ha2 hδ ↦
    balancingStd_le_oracleInf hφ hK ha2 hq hc₅ hc₆ hτL hδ (hgrid _ hδ)
private lemma go3 : GridOracle (X := X) balancingParamThird a c_a δ₀ q τL α₀ N :=
  gridOracle_of ha hδ₀ fun hφ hK ha2 hδ ↦
    balancingThird_le_oracleInf hφ hK ha2 hq hc₅ hc₆ hτL hδ (hgrid _ hδ)
end
section
variable (ha : 0 < a) (hq : 1 < q) (hτL : 1 + q ^ (-(a / (2 * a + 2))) < τL)
include ha hq hτL
private lemma io1 : IccOracle (X := X) balancingParamFirst a c_a q τL α₀ N :=
  iccOracle_of _ ha fun hα₀ hφ hK ha2 hδ ↦
    balancingParamFirst_le_oracleInfOn hα₀ hq hφ hK ha2 hτL hδ
private lemma io2 : IccOracle (X := X) balancingParamStd a c_a q τL α₀ N :=
  iccOracle_of _ ha fun hα₀ hφ hK ha2 hδ ↦
    balancingParamStd_le_oracleInfOn hα₀ hq hφ hK ha2 hτL hδ
private lemma io3 : IccOracle (X := X) balancingParamThird a c_a q τL α₀ N :=
  iccOracle_of _ ha fun hα₀ hφ hK ha2 hδ ↦
    balancingParamThird_le_oracleInfOn hα₀ hq hφ hK ha2 hτL hδ
end
end

private abbrev TikhBound {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [SeminormedAddCommGroup Y] (B : X →ₗ.[ℝ] X) (DF : Set X) (F : X → Y) (xdag xbar : X)
    (φ lam : ℝ → ℝ) := ∀ {α δ : ℝ} {yd : Y} {x : X}, 0 < α → 0 ≤ δ → ‖F xdag - yd‖ ≤ δ →
  IsTikhonovMinimizer B DF F xbar yd α x → ‖x - xdag‖ ≤ φ α + δ / lam α

private noncomputable abbrev BalErr {X : Type*} [SeminormedAddCommGroup X] (param : BalParam X)
    (xdag : X) (a c_a q τL : ℝ) (α₀ : ℝ → ℝ) (N : ℝ → ℕ) (xad : ℝ → ℝ → X) (δ : ℝ) : ℝ :=
  ‖xad (param (α₀ δ) q (N δ) (fun α ↦ xad α δ) (oversmoothingLambda c_a a) τL δ) δ - xdag‖

private abbrev MinEv {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [SeminormedAddCommGroup Y] (B : X →ₗ.[ℝ] X) (DF : Set X) (F : X → Y) (xbar : X) (yd : ℝ → Y)
    (xad : ℝ → ℝ → X) := ∀ᶠ δ in 𝓝[>] 0, ∀ α > 0, IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)

private abbrev RateClaim {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [SeminormedAddCommGroup Y] (B : X →ₗ.[ℝ] X) (DF : Set X) (F : X → Y) (xdag xbar : X)
    (param : BalParam X) (a c_a δMax q τL : ℝ) (α₀ : ℝ → ℝ) (N : ℝ → ℕ) (ϱ : ℝ → ℝ) :=
  (∃ C > 0, ∀ {δ : ℝ} {yd : Y} {xReg : ℝ → X}, δ ∈ Ioc 0 δMax → ‖F xdag - yd‖ ≤ δ → (∀ α > 0,
    IsTikhonovMinimizer B DF F xbar yd α (xReg α)) → ‖xReg (param (α₀ δ) q (N δ) xReg
    (oversmoothingLambda c_a a) τL δ) - xdag‖ ≤ C * ϱ δ) ∧ (∀ {yd : ℝ → Y} {xad : ℝ → ℝ → X},
    (∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ) → MinEv B DF F xbar yd xad →
    BalErr param xdag a c_a q τL α₀ N xad =O[𝓝[>] 0] ϱ)

section AbstractCores
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [SeminormedAddCommGroup Y]
  {B : X →ₗ.[ℝ] X} {DF : Set X} {F : X → Y} {xdag xbar : X} {ψ ϱ αApriori : ℝ → ℝ}
  {a c_a δ₀ δMax q τL : ℝ} {α₀ : ℝ → ℝ} {N : ℝ → ℕ} {yd : ℝ → Y} {xad : ℝ → ℝ → X}

private lemma rate_core {param : BalParam X} (hψ : IsIndexFunction ψ) (hδM : 0 < δMax)
    (hδM_le : δMax ≤ δ₀) (hϱ_nn : ∀ δ ∈ Ioc 0 δMax, 0 ≤ ϱ δ)
    (herr : ∃ c₁ > 0, TikhBound B DF F xdag xbar (fun α ↦ c₁ * ψ α) (oversmoothingLambda c_a a))
    (hor : ∀ {c₁ : ℝ}, 0 < c₁ → ∃ C₁ > 0, ∀ δ ∈ Ioc 0 δMax,
      oracleInf (fun α ↦ c₁ * ψ α) (oversmoothingLambda c_a a) δ ≤ C₁ * ϱ δ)
    (hbo : GridOracle param a c_a δ₀ q τL α₀ N) :
    RateClaim B DF F xdag xbar param a c_a δMax q τL α₀ N ϱ := by
  obtain ⟨c₁, hc₁, hbd₀⟩ := herr; obtain ⟨c₂, hc₂, hbo_bd⟩ := hbo (hψ.const_mul hc₁)
  obtain ⟨C₁, hC₁, hC₁_bd⟩ := hor hc₁
  have hbd : ∀ {δ : ℝ} {yd : Y} {xReg : ℝ → X}, δ ∈ Ioc 0 δMax → ‖F xdag - yd‖ ≤ δ → (∀ α > 0,
      IsTikhonovMinimizer B DF F xbar yd α (xReg α)) → ‖xReg (param (α₀ δ) q (N δ) xReg
      (oversmoothingLambda c_a a) τL δ) - xdag‖ ≤ (c₂ * C₁) * ϱ δ := fun hδ hyd hm ↦
    (hbo_bd ⟨hδ.1, hδ.2.trans hδM_le⟩ fun α hα ↦ hbd₀ hα hδ.1.le hyd (hm α hα)).trans
      ((mul_le_mul_of_nonneg_left (hC₁_bd _ hδ) hc₂.le).trans_eq (by ring))
  refine ⟨⟨c₂ * C₁, mul_pos hc₂ hC₁, hbd⟩, fun hyd hm ↦ IsBigO.of_bound (c₂ * C₁) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hδM, hyd, hm] with δ hδ hyd_δ hm_δ
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hϱ_nn δ hδ)]
  exact hbd hδ hyd_δ hm_δ

private lemma mem_Icc_core {param : BalParam X} (ha : 0 < a) (hψ : IsIndexFunction ψ)
    (hδM : 0 < δMax) (herr : ∃ c₁ > 0, TikhBound B DF F xdag xbar (fun α ↦ c₁ * ψ α)
      (oversmoothingLambda c_a a)) (hor : ∀ {c₁ : ℝ}, 0 < c₁ → ∃ C₁ > 0, ∀ {δ : ℝ} (I : Set ℝ),
      δ ∈ Ioc 0 δMax → I ⊆ Ioi 0 → αApriori δ ∈ I → 0 ≤ ϱ δ ∧ oracleInfOn I (fun t ↦ c₁ * ψ t)
      (oversmoothingLambda c_a a) δ ≤ C₁ * ϱ δ) (hα₀ : ∀ᶠ δ in 𝓝[>] 0, 0 < α₀ δ)
    (hmem : ∀ᶠ δ in 𝓝[>] 0, αApriori δ ∈ Icc (α₀ δ) (geomGridPoint (α₀ δ) q (N δ)))
    (hyd : ∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ) (hmin : MinEv B DF F xbar yd xad)
    (hbo : IccOracle param a c_a q τL α₀ N) :
    BalErr param xdag a c_a q τL α₀ N xad =O[𝓝[>] 0] ϱ := by
  obtain ⟨c₁, hc₁, hbd₀⟩ := herr; obtain ⟨C₁, _, hC₁⟩ := hor hc₁; obtain ⟨C₂, hbo_bd⟩ := hbo
  refine IsBigO.of_bound (|C₂| * C₁) ?_
  filter_upwards [Ioc_mem_nhdsGT hδM, hα₀, hmem, hyd, hmin] with δ hδ hα₀_δ hmem_δ hyd_δ hm_δ
  have hI : Icc (α₀ δ) (geomGridPoint (α₀ δ) q (N δ)) ⊆ Ioi 0 :=
    fun _ hα ↦ mem_Ioi.mpr (hα₀_δ.trans_le hα.1)
  obtain ⟨hϱ_nn, hor_le⟩ := hC₁ _ hδ hI hmem_δ
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hϱ_nn]
  exact (hbo_bd (xReg := fun α ↦ xad α δ) hα₀_δ (hψ.const_mul hc₁) hδ.1 fun α hα ↦
    hbd₀ hα hδ.1.le hyd_δ (hm_δ α hα)).trans ((mul_le_mul_of_nonneg_right (le_abs_self C₂)
      (oracleInfOn_nonneg ⟨_, hmem_δ⟩ hI (hψ.const_mul hc₁) (isIndexFunction_oversmoothingLambda c_a
      ha) hδ.1.le)).trans ((mul_le_mul_of_nonneg_left hor_le (abs_nonneg C₂)).trans_eq (by ring)))

private lemma oracleInfOn_const_mul_le {c₁ K₀ a c_a δ t₀ ϱδ : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (ha : 0 < a) (hφ : IsIndexFunction φ) (hc₁ : 0 < c₁) (hδ : 0 < δ) (hI : I ⊆ Ioi 0)
    (hmem : t₀ ∈ I) (ht₀ : 0 < t₀) (hsum : φ t₀ + δ / oversmoothingLambda c_a a t₀ ≤ K₀ * ϱδ) :
    oracleInfOn I (fun t ↦ c₁ * φ t) (oversmoothingLambda c_a a) δ ≤ (max c₁ 1 * K₀) * ϱδ :=
  (oracleInfOn_le hI hmem (hφ.const_mul hc₁) (isIndexFunction_oversmoothingLambda c_a ha)
    hδ.le).trans ((by nlinarith [hφ.nonneg ht₀, div_nonneg hδ.le (oversmoothingLambda_pos c_a a
    ht₀).le, le_max_left c₁ 1, le_max_right c₁ 1] : c₁ * φ t₀ + δ / oversmoothingLambda c_a a t₀
    ≤ max c₁ 1 * (φ t₀ + δ / oversmoothingLambda c_a a t₀)).trans ((mul_le_mul_of_nonneg_left hsum
    (zero_le_one.trans (le_max_right c₁ 1))).trans_eq (by ring)))

private lemma holder_oracle_spec (c_a : ℝ) {a p : ℝ} (ha : 0 < a) (hp : 0 < p) {c₁ : ℝ}
    (hc₁ : 0 < c₁) : ∃ C₁ > 0, ∀ {δ : ℝ} (I : Set ℝ), 0 < δ → I ⊆ Ioi 0 →
      δ ^ ((2 * a + 2) / (a + p)) ∈ I → 0 ≤ δ ^ (p / (a + p)) ∧ oracleInfOn I (fun t ↦ c₁ *
        powerIndex (p / (2 * a + 2)) t) (oversmoothingLambda c_a a) δ ≤ C₁ * δ ^ (p / (a + p)) :=
  ⟨max c₁ 1 * (1 + oversmoothingK2 c_a), mul_pos (zero_lt_one.trans_le (le_max_right c₁ 1))
    (add_pos zero_lt_one (oversmoothingK2_pos c_a)), fun {δ} I hδ hI hmem ↦
    ⟨Real.rpow_nonneg hδ.le _, oracleInfOn_const_mul_le ha (isIndexFunction_powerIndex (div_pos hp
      (by positivity : 0 < 2 * a + 2))) hc₁ hδ hI hmem (Real.rpow_pos_of_pos hδ _)
      (apriori_holder_sum_eq c_a ha hp hδ).le⟩⟩

private lemma log_oracle_spec (c_a : ℝ) {a K μ : ℝ} (ha : 0 < a) (hK : 0 < K) (hμ : 0 < μ)
    {c₁ : ℝ} (hc₁ : 0 < c₁) : ∃ C₁ > 0, ∀ {δ : ℝ} (I : Set ℝ), δ ∈ Ioc 0 (Real.exp (-1)) →
      I ⊆ Ioi 0 → δ ∈ I → 0 ≤ (Real.log (1 / δ)) ^ (-μ) ∧ oracleInfOn I (fun t ↦ c₁ *
        logIndex K μ t) (oversmoothingLambda c_a a) δ ≤ C₁ * (Real.log (1 / δ)) ^ (-μ) := by
  set β := (a + 2) / (2 * a + 2); set s := β / μ; have hs : 0 < s := div_pos (by positivity) hμ
  have hK2 := oversmoothingK2_pos c_a
  refine ⟨max c₁ 1 * (K + oversmoothingK2 c_a * (s⁻¹) ^ μ), by positivity, fun {δ} I hδ hI m ↦ ?_⟩
  have hδ₀ := hδ.1; have ht : 0 < 1 / δ := div_pos zero_lt_one hδ₀
  have hlog := Real.log_pos ((one_lt_div hδ₀).mpr
    (hδ.2.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))))
  have hrpow := Real.rpow_le_rpow_of_nonpos hlog (show Real.log (1 / δ) ≤ s⁻¹ * (1 / δ) ^ s by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht s)
    rw [Real.log_rpow ht s] at h1; rw [← div_eq_inv_mul, le_div_iff₀' hs]; linarith)
    (neg_nonpos.mpr hμ.le)
  rw [Real.mul_rpow (inv_nonneg.mpr hs.le) (Real.rpow_nonneg ht.le s), ← Real.rpow_mul ht.le,
    mul_neg, div_mul_cancel₀ β hμ.ne', show (1 / δ) ^ (-β) = δ ^ β by
      rw [one_div, Real.inv_rpow hδ₀.le, Real.rpow_neg hδ₀.le, inv_inv]] at hrpow
  have hδβ : δ ^ β ≤ (s⁻¹) ^ μ * (Real.log (1 / δ)) ^ (-μ) := by
    simpa only [← mul_assoc, ← Real.rpow_add (inv_pos.mpr hs), add_neg_cancel, Real.rpow_zero,
      one_mul] using mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (inv_nonneg.mpr hs.le) μ)
  have hns : δ / oversmoothingLambda c_a a δ = oversmoothingK2 c_a * δ ^ β := by
    rw [div_oversmoothingLambda_eq c_a a δ hδ₀, mul_assoc]; congr 1
    nth_rw 1 [← Real.rpow_one δ]; rw [← Real.rpow_add hδ₀]; congr 1; dsimp only [β]
    field_simp; ring
  refine ⟨Real.rpow_nonneg hlog.le _, oracleInfOn_const_mul_le ha (isIndexFunction_logIndex hK hμ)
    hc₁ hδ₀ hI m hδ₀ ?_⟩; rw [logIndex_of_mem_Ioc K μ hδ, hns]; nlinarith [hK2, hδβ]
end AbstractCores

section ConcreteCores
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SeminormedAddCommGroup Y] {B : X →ₗ.[ℝ] X} {DF : Set X} {F : X → Y} {xdag xbar w : X}
  {ψ : ℝ → ℝ} {a c_a C_a p K μ δ₀ q τL : ℝ} {α₀ : ℝ → ℝ} {N : ℝ → ℕ} {yd : ℝ → Y}
  {xad : ℝ → ℝ → X} (hB : IsHilbertScaleGenerator B) (ha : 0 < a) (hc_a : 0 < c_a)
  (hC_a : c_a ≤ C_a) (hxdag : xdag ∈ interior DF) (hxbar_DF : xbar ∈ DF)
  (hxbar_B : xbar ∈ B.domain) (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a)
include hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF

private lemma qo {param : BalParam X} (hψ : IsIndexFunction ψ)
    (hsub : IsSublinearIndexFunction (fun t ↦ (ψ t) ^ (2 * a + 2)))
    (hsrc : xdag - xbar = hB.spectralIndexOp a ψ w) (hbo : GridOracle param a c_a δ₀ q τL α₀ N) :
    ∃ c₁ > 0, ∃ c₂ > 0, (∀ {δ : ℝ} {yd : Y} {xReg : ℝ → X}, δ ∈ Ioc 0 δ₀ → ‖F xdag - yd‖ ≤ δ →
      (∀ α > 0, IsTikhonovMinimizer B DF F xbar yd α (xReg α)) → ‖xReg (param (α₀ δ) q (N δ)
        xReg (oversmoothingLambda c_a a) τL δ) - xdag‖ ≤ c₂ * oracleInf (fun α ↦ c₁ * ψ α)
        (oversmoothingLambda c_a a) δ) ∧ (∀ {yd : ℝ → Y} {xad : ℝ → ℝ → X}, (∀ δ ∈ Ioc 0 δ₀,
      ‖F xdag - yd δ‖ ≤ δ) → (∀ δ ∈ Ioc 0 δ₀, ∀ α > 0, IsTikhonovMinimizer B DF F xbar (yd δ) α
      (xad α δ)) → IsQuasiOptimal xdag xad (fun α ↦ c₁ * ψ α) (oversmoothingLambda c_a a) δ₀
      (fun δ ↦ param (α₀ δ) q (N δ) (fun α ↦ xad α δ) (oversmoothingLambda c_a a) τL δ)) := by
  obtain ⟨c₁, hc₁, hbd⟩ :=
    tikhonov_oversmoothing_error_estimate hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hψ hsub hsrc
  obtain ⟨c₂, hc₂, hbo_bd⟩ := hbo (hψ.const_mul hc₁)
  have hpt {δ : ℝ} {yd : Y} {xReg : ℝ → X} (hδ : δ ∈ Ioc 0 δ₀) (hyd : ‖F xdag - yd‖ ≤ δ)
      (hm : ∀ α > 0, IsTikhonovMinimizer B DF F xbar yd α (xReg α)) :=
    hbo_bd hδ fun α hα ↦ hbd hα hδ.1.le hyd (hm α hα)
  exact ⟨c₁, hc₁, c₂, hc₂, fun hδ hyd hm ↦ hpt hδ hyd hm,
    fun hyd hm ↦ ⟨c₂, hc₂, fun δ hδ ↦ hpt hδ (hyd δ hδ) (hm δ hδ)⟩⟩

private lemma ns {param : BalParam X} (hδ₀ : 0 < δ₀) (hbo : GridOracle param a c_a δ₀ q τL α₀ N) :
    (∀ {xReg : ℝ → Y → X}, (∀ᶠ δ in 𝓝[>] 0, ∀ yd : Y, ‖F xdag - yd‖ ≤ δ → ∀ α > 0,
      IsTikhonovMinimizer B DF F xbar yd α (xReg α yd)) → IsConvergentParameterChoice F xdag xReg
      (fun yd δ ↦ param (α₀ δ) q (N δ) (fun α ↦ xReg α yd) (oversmoothingLambda c_a a) τL δ)) ∧
    (∀ {yd : ℝ → Y} {xad : ℝ → ℝ → X}, (∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ) →
      MinEv B DF F xbar yd xad →
        Tendsto (BalErr param xdag a c_a q τL α₀ N xad) (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨φ₀, hφ₀, hbd⟩ :=
    exists_tikhonov_oversmoothing_index_bound hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF
  obtain ⟨c₂, _, hbo_bd⟩ := hbo hφ₀
  have hpt {δ : ℝ} {yd : Y} {xReg : ℝ → X} (hδ : δ ∈ Ioc 0 δ₀) (hyd : ‖F xdag - yd‖ ≤ δ)
      (hm : ∀ α > 0, IsTikhonovMinimizer B DF F xbar yd α (xReg α)) :=
    hbo_bd hδ fun α hα ↦ hbd hα hδ.1.le hyd (hm α hα)
  have hlim : Tendsto (fun δ ↦ c₂ * oracleInf φ₀ (oversmoothingLambda c_a a) δ) (𝓝[>] 0) (𝓝 0) :=
    by simpa only [mul_zero] using
      (tendsto_oracleInf_zero hφ₀ (isIndexFunction_oversmoothingLambda c_a ha)).const_mul c₂
  refine ⟨fun {xReg} hm ↦ ?_, fun {yd xad} hyd hm ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_⟩
  · rw [isConvergentParameterChoice_iff_forall_pos]; intro ε hε
    filter_upwards [Ioc_mem_nhdsGT hδ₀, hm, hlim (Iio_mem_nhds hε)] with δ hδ h1 h2 yd hyd
    exact (hpt hδ hyd (h1 yd hyd)).trans (mem_Iio.mp h2).le
  · filter_upwards [Ioc_mem_nhdsGT hδ₀, hyd, hm] with δ hδ hyd_δ hm_δ; exact hpt hδ hyd_δ hm_δ

private lemma holderErr (hp0 : 0 < p) (hp1 : p ≤ 1) (hsrc : xdag - xbar ∈ hB.scaleSubmodule p) :
    ∃ c₁ > 0, TikhBound B DF F xdag xbar (fun α ↦ c₁ * powerIndex (p / (2 * a + 2)) α)
      (oversmoothingLambda c_a a) :=
  let ⟨c₁, hc₁, hbd⟩ := tikhonov_oversmoothing_holder_error_estimate hB ha hc_a hC_a hp0 hp1 hxdag
    hxbar_DF hxbar_B hF hsrc
  ⟨c₁, hc₁, fun hα hδ hyd hm ↦ by simpa only [powerIndex_of_pos _ hα] using hbd hα hδ hyd hm⟩

private lemma hr {param : BalParam X} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsrc : xdag - xbar ∈ hB.scaleSubmodule p) (hδ₀ : 0 < δ₀)
    (hbo : GridOracle param a c_a δ₀ q τL α₀ N) :
    RateClaim B DF F xdag xbar param a c_a δ₀ q τL α₀ N (fun δ ↦ δ ^ (p / (a + p))) :=
  rate_core (isIndexFunction_powerIndex (div_pos hp0 (by positivity : 0 < 2 * a + 2)))
    hδ₀ le_rfl (fun _ hδ ↦ Real.rpow_nonneg hδ.1.le _)
    (holderErr hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hp0 hp1 hsrc)
    (fun hc ↦ let ⟨C, hC, h⟩ := holder_oracle_spec c_a ha hp0 hc; ⟨C, hC, fun δ hδ ↦ by
      simpa only [oracleInfOn_Ioi] using
        (h (Ioi 0) hδ.1 Subset.rfl (Real.rpow_pos_of_pos hδ.1 _)).2⟩) hbo

private lemma hm {param : BalParam X} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsrc : xdag - xbar ∈ hB.scaleSubmodule p) (hα₀ : ∀ᶠ δ in 𝓝[>] 0, 0 < α₀ δ)
    (hmem : ∀ᶠ δ in 𝓝[>] 0, δ ^ ((2 * a + 2) / (a + p)) ∈ Icc (α₀ δ) (geomGridPoint (α₀ δ) q
      (N δ))) (hyd : ∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ) (hmin : MinEv B DF F xbar yd xad)
    (hbo : IccOracle param a c_a q τL α₀ N) :
    BalErr param xdag a c_a q τL α₀ N xad =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (a + p))) :=
  mem_Icc_core ha (isIndexFunction_powerIndex (div_pos hp0 (by positivity : 0 < 2 * a + 2)))
    zero_lt_one (holderErr hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hp0 hp1 hsrc) (fun hc ↦
      let ⟨C, hC, h⟩ := holder_oracle_spec c_a ha hp0 hc; ⟨C, hC, fun I hδ hI m ↦ h I hδ.1 hI m⟩)
    hα₀ hmem hyd hmin hbo

private lemma lr {param : BalParam X} (hK : 0 < K) (hμ : 0 < μ)
    (hsrc : xdag - xbar = hB.spectralIndexOp a (logIndex K μ) w) (hδ₀ : 0 < δ₀)
    (hbo : GridOracle param a c_a δ₀ q τL α₀ N) :
    RateClaim B DF F xdag xbar param a c_a (min δ₀ (Real.exp (-1))) q τL α₀ N
      (fun δ ↦ (Real.log (1 / δ)) ^ (-μ)) :=
  let ⟨_, _, hlog⟩ := log_oracle_spec c_a ha hK hμ zero_lt_one
  rate_core (isIndexFunction_logIndex hK hμ) (lt_min hδ₀ (Real.exp_pos (-1))) (min_le_left _ _)
    (fun _ hδ ↦ (hlog (Ioi 0) ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ Subset.rfl hδ.1).1)
    (tikhonov_oversmoothing_log_error_estimate hB ha hc_a hC_a hK hμ hxdag hxbar_DF hxbar_B hF
      hsrc) (fun hc ↦ let ⟨C₁, hC₁, h⟩ := log_oracle_spec c_a ha hK hμ hc; ⟨C₁, hC₁, fun δ hδ ↦
        by simpa only [oracleInfOn_Ioi] using
          (h (Ioi 0) ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ Subset.rfl hδ.1).2⟩) hbo

private lemma lm {param : BalParam X} (hK : 0 < K) (hμ : 0 < μ)
    (hsrc : xdag - xbar = hB.spectralIndexOp a (logIndex K μ) w) (hα₀ : ∀ᶠ δ in 𝓝[>] 0, 0 < α₀ δ)
    (hmem : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Icc (α₀ δ) (geomGridPoint (α₀ δ) q (N δ)))
    (hyd : ∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ) (hmin : MinEv B DF F xbar yd xad)
    (hbo : IccOracle param a c_a q τL α₀ N) :
    BalErr param xdag a c_a q τL α₀ N xad =O[𝓝[>] 0] (fun δ ↦ (Real.log (1 / δ)) ^ (-μ)) :=
  mem_Icc_core ha (isIndexFunction_logIndex hK hμ) (Real.exp_pos (-1))
    (tikhonov_oversmoothing_log_error_estimate hB ha hc_a hC_a hK hμ hxdag hxbar_DF hxbar_B hF
      hsrc) (fun hc ↦ log_oracle_spec c_a ha hK hμ hc) hα₀ hmem hyd hmin hbo
end ConcreteCores

end Helpers

/-! ### Quasi-optimality and rates for all three oversmoothing balancing principles -/

section OversmoothingBalancing

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SeminormedAddCommGroup Y] {B : X →ₗ.[ℝ] X} {DF : Set X} {F : X → Y} {xdag xbar w : X}
  {ψ : ℝ → ℝ} {a c_a C_a p K μ δ₀ q c₅ c₆ c₇ τL : ℝ} {α₀ : ℝ → ℝ} {N : ℝ → ℕ}
  (hB : IsHilbertScaleGenerator B) (ha : 0 < a) (hc_a : 0 < c_a) (hC_a : c_a ≤ C_a)
  (hxdag : xdag ∈ interior DF) (hxbar_DF : xbar ∈ DF) (hxbar_B : xbar ∈ B.domain)
  (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a)
include hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF

section GridHypotheses
variable (hδ₀ : 0 < δ₀) (hq : 1 < q) (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
  (hτL : 1 + q ^ (-(a / (2 * a + 2))) < τL) (hgrid : ∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧
    α₀ δ ≤ c₅ * δ ^ (1 / (a / (2 * a + 2))) ∧ c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧
    geomGridPoint (α₀ δ) q (N δ) ≤ c₇)
include hδ₀ hq hc₅ hc₆ hτL hgrid

/-- Quasi-optimality and uniform-in-`yd` oracle bound for `balancingParamFirst`. -/
theorem oversmoothing_balancingFirst_quasiOptimal (hψ : IsIndexFunction ψ)
    (hsub : IsSublinearIndexFunction (fun t ↦ (ψ t) ^ (2 * a + 2)))
    (hsrc : xdag - xbar = hB.spectralIndexOp a ψ w) : ∃ c₁ > 0, ∃ c₂ > 0, (∀ {δ : ℝ} {yd : Y}
      {xReg : ℝ → X}, δ ∈ Ioc 0 δ₀ → ‖F xdag - yd‖ ≤ δ → (∀ α > 0, IsTikhonovMinimizer B DF F
      xbar yd α (xReg α)) → ‖xReg (balancingParamFirst (α₀ δ) q (N δ) xReg (oversmoothingLambda c_a
      a) τL δ) - xdag‖ ≤ c₂ * oracleInf (fun α ↦ c₁ * ψ α) (oversmoothingLambda c_a a) δ) ∧
      (∀ {yd : ℝ → Y} {xad : ℝ → ℝ → X}, (∀ δ ∈ Ioc 0 δ₀, ‖F xdag - yd δ‖ ≤ δ) → (∀ δ ∈ Ioc 0 δ₀,
      ∀ α > 0, IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)) → IsQuasiOptimal xdag xad
      (fun α ↦ c₁ * ψ α) (oversmoothingLambda c_a a) δ₀ (fun δ ↦ balancingParamFirst (α₀ δ) q
      (N δ) (fun α ↦ xad α δ) (oversmoothingLambda c_a a) τL δ)) :=
  qo hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hψ hsub hsrc (go1 ha hδ₀ hq hc₅ hc₆ hτL hgrid)
/-- Quasi-optimality and uniform-in-`yd` oracle bound for `balancingParamStd`. -/
theorem oversmoothing_balancingStd_quasiOptimal (hψ : IsIndexFunction ψ)
    (hsub : IsSublinearIndexFunction (fun t ↦ (ψ t) ^ (2 * a + 2)))
    (hsrc : xdag - xbar = hB.spectralIndexOp a ψ w) : ∃ c₁ > 0, ∃ c₂ > 0, (∀ {δ : ℝ} {yd : Y}
      {xReg : ℝ → X}, δ ∈ Ioc 0 δ₀ → ‖F xdag - yd‖ ≤ δ → (∀ α > 0, IsTikhonovMinimizer B DF F
      xbar yd α (xReg α)) → ‖xReg (balancingParamStd (α₀ δ) q (N δ) xReg (oversmoothingLambda c_a
      a) τL δ) - xdag‖ ≤ c₂ * oracleInf (fun α ↦ c₁ * ψ α) (oversmoothingLambda c_a a) δ) ∧
      (∀ {yd : ℝ → Y} {xad : ℝ → ℝ → X}, (∀ δ ∈ Ioc 0 δ₀, ‖F xdag - yd δ‖ ≤ δ) → (∀ δ ∈ Ioc 0 δ₀,
      ∀ α > 0, IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)) → IsQuasiOptimal xdag xad
      (fun α ↦ c₁ * ψ α) (oversmoothingLambda c_a a) δ₀ (fun δ ↦ balancingParamStd (α₀ δ) q (N δ)
      (fun α ↦ xad α δ) (oversmoothingLambda c_a a) τL δ)) :=
  qo hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hψ hsub hsrc (go2 ha hδ₀ hq hc₅ hc₆ hτL hgrid)
/-- Quasi-optimality and uniform-in-`yd` oracle bound for `balancingParamThird`. -/
theorem oversmoothing_balancingThird_quasiOptimal (hψ : IsIndexFunction ψ)
    (hsub : IsSublinearIndexFunction (fun t ↦ (ψ t) ^ (2 * a + 2)))
    (hsrc : xdag - xbar = hB.spectralIndexOp a ψ w) : ∃ c₁ > 0, ∃ c₂ > 0, (∀ {δ : ℝ} {yd : Y}
      {xReg : ℝ → X}, δ ∈ Ioc 0 δ₀ → ‖F xdag - yd‖ ≤ δ → (∀ α > 0, IsTikhonovMinimizer B DF F
      xbar yd α (xReg α)) → ‖xReg (balancingParamThird (α₀ δ) q (N δ) xReg (oversmoothingLambda c_a
      a) τL δ) - xdag‖ ≤ c₂ * oracleInf (fun α ↦ c₁ * ψ α) (oversmoothingLambda c_a a) δ) ∧
      (∀ {yd : ℝ → Y} {xad : ℝ → ℝ → X}, (∀ δ ∈ Ioc 0 δ₀, ‖F xdag - yd δ‖ ≤ δ) → (∀ δ ∈ Ioc 0 δ₀,
      ∀ α > 0, IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)) → IsQuasiOptimal xdag xad
      (fun α ↦ c₁ * ψ α) (oversmoothingLambda c_a a) δ₀ (fun δ ↦ balancingParamThird (α₀ δ) q
      (N δ) (fun α ↦ xad α δ) (oversmoothingLambda c_a a) τL δ)) :=
  qo hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hψ hsub hsrc (go3 ha hδ₀ hq hc₅ hc₆ hτL hgrid)

/-- Uniform-in-`yd` and asymptotic Hölder rate `O(δ ^ (p / (a + p)))` for `balancingParamFirst`. -/
theorem oversmoothing_balancingFirst_holder_rate (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsrc : xdag - xbar ∈ hB.scaleSubmodule p) : (∃ C > 0, ∀ {δ : ℝ} {yd : Y} {xReg : ℝ → X},
      δ ∈ Ioc 0 δ₀ → ‖F xdag - yd‖ ≤ δ → (∀ α > 0, IsTikhonovMinimizer B DF F xbar yd α (xReg α))
      → ‖xReg (balancingParamFirst (α₀ δ) q (N δ) xReg (oversmoothingLambda c_a a) τL δ) - xdag‖ ≤
      C * δ ^ (p / (a + p))) ∧ (∀ {yd : ℝ → Y} {xad : ℝ → ℝ → X}, (∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖
      ≤ δ) → (∀ᶠ δ in 𝓝[>] 0, ∀ α > 0, IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)) →
      (fun δ ↦ ‖xad (balancingParamFirst (α₀ δ) q (N δ) (fun α ↦ xad α δ)
      (oversmoothingLambda c_a a) τL δ) δ - xdag‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (a + p)))) :=
  hr hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hp0 hp1 hsrc hδ₀ (go1 ha hδ₀ hq hc₅ hc₆ hτL hgrid)
/-- Uniform-in-`yd` and asymptotic Hölder rate `O(δ ^ (p / (a + p)))` for `balancingParamStd`. -/
theorem oversmoothing_balancingStd_holder_rate (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsrc : xdag - xbar ∈ hB.scaleSubmodule p) : (∃ C > 0, ∀ {δ : ℝ} {yd : Y} {xReg : ℝ → X},
      δ ∈ Ioc 0 δ₀ → ‖F xdag - yd‖ ≤ δ → (∀ α > 0, IsTikhonovMinimizer B DF F xbar yd α (xReg α))
      → ‖xReg (balancingParamStd (α₀ δ) q (N δ) xReg (oversmoothingLambda c_a a) τL δ) - xdag‖ ≤
      C * δ ^ (p / (a + p))) ∧ (∀ {yd : ℝ → Y} {xad : ℝ → ℝ → X}, (∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖
      ≤ δ) → (∀ᶠ δ in 𝓝[>] 0, ∀ α > 0, IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)) →
      (fun δ ↦ ‖xad (balancingParamStd (α₀ δ) q (N δ) (fun α ↦ xad α δ) (oversmoothingLambda c_a a)
      τL δ) δ - xdag‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (a + p)))) :=
  hr hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hp0 hp1 hsrc hδ₀ (go2 ha hδ₀ hq hc₅ hc₆ hτL hgrid)
/-- Uniform-in-`yd` and asymptotic Hölder rate `O(δ ^ (p / (a + p)))` for `balancingParamThird`. -/
theorem oversmoothing_balancingThird_holder_rate (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsrc : xdag - xbar ∈ hB.scaleSubmodule p) : (∃ C > 0, ∀ {δ : ℝ} {yd : Y} {xReg : ℝ → X},
      δ ∈ Ioc 0 δ₀ → ‖F xdag - yd‖ ≤ δ → (∀ α > 0, IsTikhonovMinimizer B DF F xbar yd α (xReg α))
      → ‖xReg (balancingParamThird (α₀ δ) q (N δ) xReg (oversmoothingLambda c_a a) τL δ) - xdag‖ ≤
      C * δ ^ (p / (a + p))) ∧ (∀ {yd : ℝ → Y} {xad : ℝ → ℝ → X}, (∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖
      ≤ δ) → (∀ᶠ δ in 𝓝[>] 0, ∀ α > 0, IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)) →
      (fun δ ↦ ‖xad (balancingParamThird (α₀ δ) q (N δ) (fun α ↦ xad α δ)
      (oversmoothingLambda c_a a) τL δ) δ - xdag‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (a + p)))) :=
  hr hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hp0 hp1 hsrc hδ₀ (go3 ha hδ₀ hq hc₅ hc₆ hτL hgrid)

/-- Uniform-in-`yd` and asymptotic log rate `O((log (1 / δ)) ^ (-μ))` for `balancingParamFirst`. -/
theorem oversmoothing_balancingFirst_log_rate (hK : 0 < K) (hμ : 0 < μ)
    (hsrc : xdag - xbar = hB.spectralIndexOp a (logIndex K μ) w) : (∃ C > 0, ∀ {δ : ℝ} {yd : Y}
      {xReg : ℝ → X}, δ ∈ Ioc 0 (min δ₀ (Real.exp (-1))) → ‖F xdag - yd‖ ≤ δ → (∀ α > 0,
      IsTikhonovMinimizer B DF F xbar yd α (xReg α)) → ‖xReg (balancingParamFirst (α₀ δ) q (N δ)
      xReg (oversmoothingLambda c_a a) τL δ) - xdag‖ ≤ C * (Real.log (1 / δ)) ^ (-μ)) ∧ (∀ {yd : ℝ →
      Y} {xad : ℝ → ℝ → X}, (∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ) → (∀ᶠ δ in 𝓝[>] 0, ∀ α > 0,
      IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)) → (fun δ ↦ ‖xad (balancingParamFirst
      (α₀ δ) q (N δ) (fun α ↦ xad α δ) (oversmoothingLambda c_a a) τL δ) δ - xdag‖) =O[𝓝[>] 0]
      (fun δ ↦ (Real.log (1 / δ)) ^ (-μ))) :=
  lr hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hK hμ hsrc hδ₀ (go1 ha hδ₀ hq hc₅ hc₆ hτL hgrid)
/-- Uniform-in-`yd` and asymptotic log rate `O((log (1 / δ)) ^ (-μ))` for `balancingParamStd`. -/
theorem oversmoothing_balancingStd_log_rate (hK : 0 < K) (hμ : 0 < μ)
    (hsrc : xdag - xbar = hB.spectralIndexOp a (logIndex K μ) w) : (∃ C > 0, ∀ {δ : ℝ} {yd : Y}
      {xReg : ℝ → X}, δ ∈ Ioc 0 (min δ₀ (Real.exp (-1))) → ‖F xdag - yd‖ ≤ δ → (∀ α > 0,
      IsTikhonovMinimizer B DF F xbar yd α (xReg α)) → ‖xReg (balancingParamStd (α₀ δ) q (N δ) xReg
      (oversmoothingLambda c_a a) τL δ) - xdag‖ ≤ C * (Real.log (1 / δ)) ^ (-μ)) ∧ (∀ {yd : ℝ → Y}
      {xad : ℝ → ℝ → X}, (∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ) → (∀ᶠ δ in 𝓝[>] 0, ∀ α > 0,
      IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)) → (fun δ ↦ ‖xad (balancingParamStd (α₀ δ)
      q (N δ) (fun α ↦ xad α δ) (oversmoothingLambda c_a a) τL δ) δ - xdag‖) =O[𝓝[>] 0] (fun δ ↦
      (Real.log (1 / δ)) ^ (-μ))) :=
  lr hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hK hμ hsrc hδ₀ (go2 ha hδ₀ hq hc₅ hc₆ hτL hgrid)
/-- Uniform-in-`yd` and asymptotic log rate `O((log (1 / δ)) ^ (-μ))` for `balancingParamThird`. -/
theorem oversmoothing_balancingThird_log_rate (hK : 0 < K) (hμ : 0 < μ)
    (hsrc : xdag - xbar = hB.spectralIndexOp a (logIndex K μ) w) : (∃ C > 0, ∀ {δ : ℝ} {yd : Y}
      {xReg : ℝ → X}, δ ∈ Ioc 0 (min δ₀ (Real.exp (-1))) → ‖F xdag - yd‖ ≤ δ → (∀ α > 0,
      IsTikhonovMinimizer B DF F xbar yd α (xReg α)) → ‖xReg (balancingParamThird (α₀ δ) q (N δ)
      xReg (oversmoothingLambda c_a a) τL δ) - xdag‖ ≤ C * (Real.log (1 / δ)) ^ (-μ)) ∧ (∀ {yd : ℝ →
      Y} {xad : ℝ → ℝ → X}, (∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ) → (∀ᶠ δ in 𝓝[>] 0, ∀ α > 0,
      IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)) → (fun δ ↦ ‖xad (balancingParamThird
      (α₀ δ) q (N δ) (fun α ↦ xad α δ) (oversmoothingLambda c_a a) τL δ) δ - xdag‖) =O[𝓝[>] 0]
      (fun δ ↦ (Real.log (1 / δ)) ^ (-μ))) :=
  lr hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hK hμ hsrc hδ₀ (go3 ha hδ₀ hq hc₅ hc₆ hτL hgrid)

/-- Worst-case & pointwise norm convergence without source condition for `balancingParamFirst`. -/
theorem oversmoothing_balancingFirst_no_smoothness_convergent :
    (∀ {xReg : ℝ → Y → X}, (∀ᶠ δ in 𝓝[>] 0, ∀ yd : Y, ‖F xdag - yd‖ ≤ δ → ∀ α > 0,
      IsTikhonovMinimizer B DF F xbar yd α (xReg α yd)) → IsConvergentParameterChoice F xdag xReg
      (fun yd δ ↦ balancingParamFirst (α₀ δ) q (N δ) (fun α ↦ xReg α yd) (oversmoothingLambda c_a
      a) τL δ)) ∧ (∀ {yd : ℝ → Y} {xad : ℝ → ℝ → X}, (∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ) →
      (∀ᶠ δ in 𝓝[>] 0, ∀ α > 0, IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)) → Tendsto (fun
      δ ↦ ‖xad (balancingParamFirst (α₀ δ) q (N δ) (fun α ↦ xad α δ) (oversmoothingLambda c_a a) τL
      δ) δ - xdag‖) (𝓝[>] 0) (𝓝 0)) :=
  ns hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hδ₀ (go1 ha hδ₀ hq hc₅ hc₆ hτL hgrid)
/-- Worst-case & pointwise norm convergence without source condition for `balancingParamStd`. -/
theorem oversmoothing_balancingStd_no_smoothness_convergent :
    (∀ {xReg : ℝ → Y → X}, (∀ᶠ δ in 𝓝[>] 0, ∀ yd : Y, ‖F xdag - yd‖ ≤ δ → ∀ α > 0,
      IsTikhonovMinimizer B DF F xbar yd α (xReg α yd)) → IsConvergentParameterChoice F xdag xReg
      (fun yd δ ↦ balancingParamStd (α₀ δ) q (N δ) (fun α ↦ xReg α yd) (oversmoothingLambda c_a a)
      τL δ)) ∧ (∀ {yd : ℝ → Y} {xad : ℝ → ℝ → X}, (∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ) →
      (∀ᶠ δ in 𝓝[>] 0, ∀ α > 0, IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)) → Tendsto (fun
      δ ↦ ‖xad (balancingParamStd (α₀ δ) q (N δ) (fun α ↦ xad α δ) (oversmoothingLambda c_a a) τL δ)
      δ - xdag‖) (𝓝[>] 0) (𝓝 0)) :=
  ns hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hδ₀ (go2 ha hδ₀ hq hc₅ hc₆ hτL hgrid)
/-- Worst-case & pointwise norm convergence without source condition for `balancingParamThird`. -/
theorem oversmoothing_balancingThird_no_smoothness_convergent :
    (∀ {xReg : ℝ → Y → X}, (∀ᶠ δ in 𝓝[>] 0, ∀ yd : Y, ‖F xdag - yd‖ ≤ δ → ∀ α > 0,
      IsTikhonovMinimizer B DF F xbar yd α (xReg α yd)) → IsConvergentParameterChoice F xdag xReg
      (fun yd δ ↦ balancingParamThird (α₀ δ) q (N δ) (fun α ↦ xReg α yd) (oversmoothingLambda c_a
      a) τL δ)) ∧ (∀ {yd : ℝ → Y} {xad : ℝ → ℝ → X}, (∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ) →
      (∀ᶠ δ in 𝓝[>] 0, ∀ α > 0, IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ)) → Tendsto (fun
      δ ↦ ‖xad (balancingParamThird (α₀ δ) q (N δ) (fun α ↦ xad α δ) (oversmoothingLambda c_a a) τL
      δ) δ - xdag‖) (𝓝[>] 0) (𝓝 0)) :=
  ns hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hδ₀ (go3 ha hδ₀ hq hc₅ hc₆ hτL hgrid)
end GridHypotheses

/-- Any quasi-optimal parameter choice rule converges in norm to `x†` without a source condition. -/
theorem oversmoothing_quasiOptimal_tendsto_zero_of_no_smoothness {xad : ℝ → ℝ → X}
    {αStar : ℝ → ℝ} (hδ₀ : 0 < δ₀) (hqo_any : ∀ φ : ℝ → ℝ, IsIndexFunction φ → (∀ {α δ : ℝ}
      {yd : Y} {x : X}, 0 < α → 0 ≤ δ → ‖F xdag - yd‖ ≤ δ → IsTikhonovMinimizer B DF F xbar yd α x
      → ‖x - xdag‖ ≤ φ α + δ / oversmoothingLambda c_a a α) →
      IsQuasiOptimal xdag xad φ (oversmoothingLambda c_a a) δ₀ αStar) :
    Tendsto (fun δ ↦ ‖xad (αStar δ) δ - xdag‖) (𝓝[>] 0) (𝓝 0) :=
  let ⟨φ, hφ, hb⟩ := exists_tikhonov_oversmoothing_index_bound hB ha hc_a hC_a hxdag hxbar_DF
    hxbar_B hF
  quasiOptimal_tendsto_zero hφ (isIndexFunction_oversmoothingLambda c_a ha) hδ₀ (hqo_any φ hφ hb)

section IntervalTransfer
variable {yd : ℝ → Y} {xad : ℝ → ℝ → X} (hq : 1 < q)
  (hτL : 1 + q ^ (-(a / (2 * a + 2))) < τL) (hα₀ : ∀ᶠ δ in 𝓝[>] 0, 0 < α₀ δ)
  (hyd : ∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ)
  (hmin : ∀ᶠ δ in 𝓝[>] 0, ∀ α > 0, IsTikhonovMinimizer B DF F xbar (yd δ) α (xad α δ))
include hq hτL hα₀ hyd hmin

/-- Interval-containment Hölder rate transfer without endpoint bounds for `balancingParamFirst`. -/
theorem oversmoothing_balancingFirst_holder_isBigO_of_mem_Icc (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsrc : xdag - xbar ∈ hB.scaleSubmodule p) (hmem : ∀ᶠ δ in 𝓝[>] 0,
      δ ^ ((2 * a + 2) / (a + p)) ∈ Icc (α₀ δ) (geomGridPoint (α₀ δ) q (N δ))) :
    (fun δ ↦ ‖xad (balancingParamFirst (α₀ δ) q (N δ) (fun α ↦ xad α δ)
      (oversmoothingLambda c_a a) τL δ) δ - xdag‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (a + p))) :=
  hm hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hp0 hp1 hsrc hα₀ hmem hyd hmin (io1 ha hq hτL)
/-- Interval-containment Hölder rate transfer without endpoint bounds for `balancingParamStd`. -/
theorem oversmoothing_balancingStd_holder_isBigO_of_mem_Icc (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsrc : xdag - xbar ∈ hB.scaleSubmodule p) (hmem : ∀ᶠ δ in 𝓝[>] 0,
      δ ^ ((2 * a + 2) / (a + p)) ∈ Icc (α₀ δ) (geomGridPoint (α₀ δ) q (N δ))) :
    (fun δ ↦ ‖xad (balancingParamStd (α₀ δ) q (N δ) (fun α ↦ xad α δ)
      (oversmoothingLambda c_a a) τL δ) δ - xdag‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (a + p))) :=
  hm hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hp0 hp1 hsrc hα₀ hmem hyd hmin (io2 ha hq hτL)
/-- Interval-containment Hölder rate transfer without endpoint bounds for `balancingParamThird`. -/
theorem oversmoothing_balancingThird_holder_isBigO_of_mem_Icc (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsrc : xdag - xbar ∈ hB.scaleSubmodule p) (hmem : ∀ᶠ δ in 𝓝[>] 0,
      δ ^ ((2 * a + 2) / (a + p)) ∈ Icc (α₀ δ) (geomGridPoint (α₀ δ) q (N δ))) :
    (fun δ ↦ ‖xad (balancingParamThird (α₀ δ) q (N δ) (fun α ↦ xad α δ)
      (oversmoothingLambda c_a a) τL δ) δ - xdag‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (a + p))) :=
  hm hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hp0 hp1 hsrc hα₀ hmem hyd hmin (io3 ha hq hτL)

/-- Interval-containment log rate transfer without endpoint bounds for `balancingParamFirst`. -/
theorem oversmoothing_balancingFirst_log_isBigO_of_mem_Icc (hK : 0 < K) (hμ : 0 < μ)
    (hsrc : xdag - xbar = hB.spectralIndexOp a (logIndex K μ) w)
    (hmem : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Icc (α₀ δ) (geomGridPoint (α₀ δ) q (N δ))) :
    (fun δ ↦ ‖xad (balancingParamFirst (α₀ δ) q (N δ) (fun α ↦ xad α δ)
      (oversmoothingLambda c_a a) τL δ) δ - xdag‖) =O[𝓝[>] 0] (fun δ ↦ (Real.log (1 / δ)) ^ (-μ)) :=
  lm hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hK hμ hsrc hα₀ hmem hyd hmin (io1 ha hq hτL)
/-- Interval-containment log rate transfer without endpoint bounds for `balancingParamStd`. -/
theorem oversmoothing_balancingStd_log_isBigO_of_mem_Icc (hK : 0 < K) (hμ : 0 < μ)
    (hsrc : xdag - xbar = hB.spectralIndexOp a (logIndex K μ) w)
    (hmem : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Icc (α₀ δ) (geomGridPoint (α₀ δ) q (N δ))) :
    (fun δ ↦ ‖xad (balancingParamStd (α₀ δ) q (N δ) (fun α ↦ xad α δ)
      (oversmoothingLambda c_a a) τL δ) δ - xdag‖) =O[𝓝[>] 0] (fun δ ↦ (Real.log (1 / δ)) ^ (-μ)) :=
  lm hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hK hμ hsrc hα₀ hmem hyd hmin (io2 ha hq hτL)
/-- Interval-containment log rate transfer without endpoint bounds for `balancingParamThird`. -/
theorem oversmoothing_balancingThird_log_isBigO_of_mem_Icc (hK : 0 < K) (hμ : 0 < μ)
    (hsrc : xdag - xbar = hB.spectralIndexOp a (logIndex K μ) w)
    (hmem : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Icc (α₀ δ) (geomGridPoint (α₀ δ) q (N δ))) :
    (fun δ ↦ ‖xad (balancingParamThird (α₀ δ) q (N δ) (fun α ↦ xad α δ)
      (oversmoothingLambda c_a a) τL δ) δ - xdag‖) =O[𝓝[>] 0] (fun δ ↦ (Real.log (1 / δ)) ^ (-μ)) :=
  lm hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF hK hμ hsrc hα₀ hmem hyd hmin (io3 ha hq hτL)
end IntervalTransfer

end OversmoothingBalancing

/-! ### End-to-end concrete instantiation on the exponential growth model -/

section ExponentialGrowthPipeline

private lemma expGrowth_pipeline_core {xdag xbar : UnitL2} {r : ℝ} (c_a C_a : ℝ)
    (hr01 : r ∈ Ioo (0 : ℝ) 1) (hxbar_ball : xbar ∈ closedBall xdag r)
    (hxbar_dom : xbar ∈ volterraB.domain) (hc_eq : Real.exp (-‖xdag‖) / (1 + r) = c_a)
    (hC_eq : Real.exp ‖xdag‖ / (1 - r) = C_a) {δ₀ q c₅ c₆ c₇ τL : ℝ} (hδ₀ : 0 < δ₀) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hc₆₇ : c₆ ≤ c₇) (hτL : 1 + q ^ (-(1 / (2 * (1 : ℝ) + 2))) < τL)
    (hsrc_p : ∀ p ∈ Ioo (0 : ℝ) (1 / 2),
      xdag - xbar ∈ isHilbertScaleGenerator_volterraB.scaleSubmodule p) :
    xdag ∈ interior (closedBall xdag r) ∧ ObeysTwoSidedCondition isHilbertScaleGenerator_volterraB
      (closedBall xdag r) expGrowthF xdag 1 c_a C_a ∧ ∃ (α₀ : ℝ → ℝ) (N : ℝ → ℕ)
      (xMin : ℝ → UnitL2 → UnitL2), (∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧ α₀ δ ≤ c₅ * δ ^ (1 / (1 /
        (2 * (1 : ℝ) + 2))) ∧ c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧ geomGridPoint (α₀ δ) q (N δ) ≤
        c₇) ∧ (∀ (α : ℝ) (yd : UnitL2), 0 < α → IsTikhonovMinimizer volterraB (closedBall xdag r)
      expGrowthF xbar yd α (xMin α yd)) ∧ (∀ p ∈ Ioo (0 : ℝ) (1 / 2), ∀ {yd : ℝ → UnitL2},
      (∀ᶠ δ in 𝓝[>] 0, ‖expGrowthF xdag - yd δ‖ ≤ δ) → (fun δ ↦ ‖xMin (balancingParamFirst (α₀ δ) q
        (N δ) (fun α ↦ xMin α (yd δ)) (oversmoothingLambda c_a 1) τL δ) (yd δ) - xdag‖)
        =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (1 + p))) ∧ (fun δ ↦ ‖xMin (balancingParamStd (α₀ δ) q (N δ)
        (fun α ↦ xMin α (yd δ)) (oversmoothingLambda c_a 1) τL δ) (yd δ) - xdag‖) =O[𝓝[>] 0]
        (fun δ ↦ δ ^ (p / (1 + p))) ∧ (fun δ ↦ ‖xMin (balancingParamThird (α₀ δ) q (N δ)
        (fun α ↦ xMin α (yd δ)) (oversmoothingLambda c_a 1) τL δ) (yd δ) - xdag‖) =O[𝓝[>] 0]
        (fun δ ↦ δ ^ (p / (1 + p)))) := by
  classical
  obtain ⟨hc_a_pos, hC_a_le⟩ := expGrowth_twoSided_constants_pos_and_le xdag hr01
  have hc_a : 0 < c_a := hc_eq ▸ hc_a_pos; have hC_a : c_a ≤ C_a := hc_eq ▸ hC_eq ▸ hC_a_le
  have hxdag_int := (closedBall_admissible_expGrowthF xdag hr01.1).1
  have hF : ObeysTwoSidedCondition isHilbertScaleGenerator_volterraB (closedBall xdag r) expGrowthF
      xdag 1 c_a C_a := hc_eq ▸ hC_eq ▸ obeysTwoSidedCondition_expGrowthF xdag hr01
  let gb {δ : ℝ} (hδ : 0 < δ) :=
    exists_geomGrid_bounds (κ := 1 / (2 * (1 : ℝ) + 2)) hc₅ hc₆ hc₆₇ hq hδ
  let xm {α : ℝ} (hα : 0 < α) (yd : UnitL2) :=
    exists_mem_volterraB_domain_and_isTikhonovMinimizer_expGrowthF hxbar_ball hxbar_dom yd hα
  let α₀ : ℝ → ℝ := fun δ ↦ if hδ : 0 < δ then (gb hδ).choose else 1
  let N : ℝ → ℕ := fun δ ↦ if hδ : 0 < δ then (gb hδ).choose_spec.2.choose else 0
  let xMin : ℝ → UnitL2 → UnitL2 := fun α yd ↦ if hα : 0 < α then (xm hα yd).choose else xbar
  have hgrid : ∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧ α₀ δ ≤ c₅ * δ ^ (1 / (1 / (2 * (1 : ℝ) + 2))) ∧
      c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧ geomGridPoint (α₀ δ) q (N δ) ≤ c₇ := fun δ hδ ↦ by
    have hs := (gb hδ.1).choose_spec
    simp only [α₀, N, dite_eq_left_of_eq_true (eq_true hδ.1)]; exact ⟨hs.1, hs.2.choose_spec⟩
  have hmin : ∀ (α : ℝ) (yd : UnitL2), 0 < α → IsTikhonovMinimizer volterraB (closedBall xdag r)
      expGrowthF xbar yd α (xMin α yd) := fun α yd hα ↦ by
    simp only [xMin, dite_eq_left_of_eq_true (eq_true hα)]; exact (xm hα yd).choose_spec.2
  refine ⟨hxdag_int, hF, α₀, N, xMin, hgrid, hmin, fun p hp {yd} hyd ↦ ?_⟩
  have hrate {param} (hbo : GridOracle param 1 c_a δ₀ q τL α₀ N) :=
    (hr isHilbertScaleGenerator_volterraB zero_lt_one hc_a hC_a hxdag_int hxbar_ball hxbar_dom hF
      hp.1 (by linarith [hp.2]) (hsrc_p p hp) hδ₀ hbo).2 (xad := fun α δ ↦ xMin α (yd δ)) hyd
      (Filter.Eventually.of_forall (f := 𝓝[>] 0) fun δ α hα ↦ hmin α (yd δ) hα)
  exact ⟨hrate (go1 zero_lt_one hδ₀ hq hc₅ hc₆ hτL hgrid),
    hrate (go2 zero_lt_one hδ₀ hq hc₅ hc₆ hτL hgrid),
    hrate (go3 zero_lt_one hδ₀ hq hc₅ hc₆ hτL hgrid)⟩

/-- Joint intended-domain end-to-end instantiation on `UnitL2 = L²(0, 1)` with `volterraB`,
`expGrowthF` on `closedBall ((1 / 2) • constOne) (3 / 4)`, exact solution `(1 / 2) • constOne`,
and reference `0`. -/
theorem expGrowth_halfConstOne_balancing_pipeline {δ₀ q c₅ c₆ c₇ τL : ℝ} (hδ₀ : 0 < δ₀)
    (hq : 1 < q) (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hc₆₇ : c₆ ≤ c₇)
    (hτL : 1 + q ^ (-(1 / (2 * (1 : ℝ) + 2))) < τL) :
    ¬ FiniteDimensional ℝ UnitL2 ∧ (1 / 2 : ℝ) • constOne ∈ interior (closedBall
      ((1 / 2 : ℝ) • constOne) (3 / 4 : ℝ)) ∧ (0 : UnitL2) ∈ closedBall ((1 / 2 : ℝ) • constOne)
      (3 / 4 : ℝ) ∧ (0 : UnitL2) ∈ volterraB.domain ∧ (1 / 2 : ℝ) • constOne ∉ volterraB.domain ∧
    (∀ (yd : UnitL2) (α : ℝ), tikhonovEReal volterraB (closedBall ((1 / 2 : ℝ) • constOne)
      (3 / 4 : ℝ)) expGrowthF (0 : UnitL2) yd α ((1 / 2 : ℝ) • constOne) = ⊤) ∧
    ObeysTwoSidedCondition isHilbertScaleGenerator_volterraB (closedBall ((1 / 2 : ℝ) • constOne)
      (3 / 4 : ℝ)) expGrowthF ((1 / 2 : ℝ) • constOne) 1 (Real.exp (-(1 / 2 : ℝ)) / (7 / 4 : ℝ))
      (Real.exp (1 / 2 : ℝ) / (1 / 4 : ℝ)) ∧ (∀ p ∈ Ioo (0 : ℝ) (1 / 2), (1 / 2 : ℝ) • constOne -
      (0 : UnitL2) ∈ isHilbertScaleGenerator_volterraB.scaleSubmodule p) ∧ ∃ (α₀ : ℝ → ℝ)
      (N : ℝ → ℕ) (xMin : ℝ → UnitL2 → UnitL2), (∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧ α₀ δ ≤ c₅ * δ ^
        (1 / (1 / (2 * (1 : ℝ) + 2))) ∧ c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧
        geomGridPoint (α₀ δ) q (N δ) ≤ c₇) ∧ (∀ (α : ℝ) (yd : UnitL2), 0 < α →
      IsTikhonovMinimizer volterraB (closedBall ((1 / 2 : ℝ) • constOne) (3 / 4 : ℝ)) expGrowthF
        (0 : UnitL2) yd α (xMin α yd)) ∧ (∀ p ∈ Ioo (0 : ℝ) (1 / 2), ∀ {yd : ℝ → UnitL2},
      (∀ᶠ δ in 𝓝[>] 0, ‖expGrowthF ((1 / 2 : ℝ) • constOne) - yd δ‖ ≤ δ) →
      (fun δ ↦ ‖xMin (balancingParamFirst (α₀ δ) q (N δ) (fun α ↦ xMin α (yd δ))
        (oversmoothingLambda (Real.exp (-(1 / 2 : ℝ)) / (7 / 4 : ℝ)) 1) τL δ) (yd δ) -
          (1 / 2 : ℝ) • constOne‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (1 + p))) ∧
      (fun δ ↦ ‖xMin (balancingParamStd (α₀ δ) q (N δ) (fun α ↦ xMin α (yd δ))
        (oversmoothingLambda (Real.exp (-(1 / 2 : ℝ)) / (7 / 4 : ℝ)) 1) τL δ) (yd δ) -
          (1 / 2 : ℝ) • constOne‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (1 + p))) ∧
      (fun δ ↦ ‖xMin (balancingParamThird (α₀ δ) q (N δ) (fun α ↦ xMin α (yd δ))
        (oversmoothingLambda (Real.exp (-(1 / 2 : ℝ)) / (7 / 4 : ℝ)) 1) τL δ) (yd δ) -
          (1 / 2 : ℝ) • constOne‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (1 + p)))) := by
  have hnorm : ‖(1 / 2 : ℝ) • constOne‖ = (1 / 2 : ℝ) := by
    rw [norm_smul, norm_constOne, mul_one, Real.norm_of_nonneg (by norm_num)]
  have h0_ball : (0 : UnitL2) ∈ closedBall ((1 / 2 : ℝ) • constOne) (3 / 4 : ℝ) := by
    rw [mem_closedBall, dist_zero_left, hnorm]; norm_num
  have hnot : (1 / 2 : ℝ) • constOne ∉ volterraB.domain := fun h ↦
    constOne_notMem_volterraB_domain (by simpa [smul_smul] using volterraB.domain.smul_mem 2 h)
  have hsrc : ∀ p ∈ Ioo (0 : ℝ) (1 / 2), (1 / 2 : ℝ) • constOne - (0 : UnitL2) ∈
      isHilbertScaleGenerator_volterraB.scaleSubmodule p := fun p hp ↦ by
    rw [sub_zero]; exact Submodule.smul_mem _ _ (constOne_mem_scaleSubmodule_of_lt_half hp)
  obtain ⟨hxdag_int, hF, α₀, N, xMin, hgrid, hmin, hrates⟩ := expGrowth_pipeline_core
    (Real.exp (-(1 / 2 : ℝ)) / (7 / 4 : ℝ)) (Real.exp (1 / 2 : ℝ) / (1 / 4 : ℝ))
    ⟨by norm_num, by norm_num⟩ h0_ball volterraB.domain.zero_mem (by rw [hnorm]; norm_num)
    (by rw [hnorm]; norm_num) hδ₀ hq hc₅ hc₆ hc₆₇ hτL hsrc
  exact ⟨not_finiteDimensional_unitL2, hxdag_int, h0_ball, volterraB.domain.zero_mem, hnot,
    fun yd α ↦ tikhonovEReal_eq_top_of_not_mem_domain volterraB _ expGrowthF
      volterraB.domain.zero_mem hnot yd α, hF, hsrc, α₀, N, xMin, hgrid, hmin, hrates⟩

/-- Joint end-to-end instantiation for `xdag = constOne` on `closedBall constOne r` (`0 < r < 1`)
with `xbar ∈ closedBall constOne r ∩ volterraB.domain`. -/
theorem expGrowth_constOne_balancing_pipeline {r δ₀ q c₅ c₆ c₇ τL : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hδ₀ : 0 < δ₀) (hq : 1 < q) (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hc₆₇ : c₆ ≤ c₇)
    (hτL : 1 + q ^ (-(1 / (2 * (1 : ℝ) + 2))) < τL) :
    ∃ xbar ∈ closedBall constOne r, xbar ∈ volterraB.domain ∧
      constOne ∈ interior (closedBall constOne r) ∧ (∀ (yd : UnitL2) (α : ℝ),
        tikhonovEReal volterraB (closedBall constOne r) expGrowthF xbar yd α constOne = ⊤) ∧
      ObeysTwoSidedCondition isHilbertScaleGenerator_volterraB (closedBall constOne r) expGrowthF
        constOne 1 (Real.exp (-1) / (1 + r)) (Real.exp 1 / (1 - r)) ∧ (∀ p ∈ Ioo (0 : ℝ) (1 / 2),
        constOne - xbar ∈ isHilbertScaleGenerator_volterraB.scaleSubmodule p) ∧ ∃ (α₀ : ℝ → ℝ)
        (N : ℝ → ℕ) (xMin : ℝ → UnitL2 → UnitL2), (∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧ α₀ δ ≤ c₅ * δ ^
          (1 / (1 / (2 * (1 : ℝ) + 2))) ∧ c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧
          geomGridPoint (α₀ δ) q (N δ) ≤ c₇) ∧ (∀ (α : ℝ) (yd : UnitL2), 0 < α →
        IsTikhonovMinimizer volterraB (closedBall constOne r) expGrowthF xbar yd α (xMin α yd)) ∧
      (∀ p ∈ Ioo (0 : ℝ) (1 / 2), ∀ {yd : ℝ → UnitL2},
        (∀ᶠ δ in 𝓝[>] 0, ‖expGrowthF constOne - yd δ‖ ≤ δ) →
        (fun δ ↦ ‖xMin (balancingParamFirst (α₀ δ) q (N δ) (fun α ↦ xMin α (yd δ))
          (oversmoothingLambda (Real.exp (-1) / (1 + r)) 1) τL δ) (yd δ) - constOne‖)
          =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (1 + p))) ∧
        (fun δ ↦ ‖xMin (balancingParamStd (α₀ δ) q (N δ) (fun α ↦ xMin α (yd δ))
          (oversmoothingLambda (Real.exp (-1) / (1 + r)) 1) τL δ) (yd δ) - constOne‖)
          =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (1 + p))) ∧
        (fun δ ↦ ‖xMin (balancingParamThird (α₀ δ) q (N δ) (fun α ↦ xMin α (yd δ))
          (oversmoothingLambda (Real.exp (-1) / (1 + r)) 1) τL δ) (yd δ) - constOne‖)
          =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (1 + p)))) := by
  obtain ⟨xbar, hxbar_ball, hxbar_dom⟩ :=
    exists_mem_closedBall_and_mem_volterraB_domain constOne hr.1
  have hsrc : ∀ p ∈ Ioo (0 : ℝ) (1 / 2),
      constOne - xbar ∈ isHilbertScaleGenerator_volterraB.scaleSubmodule p := fun p hp ↦
    Submodule.sub_mem _ (constOne_mem_scaleSubmodule_of_lt_half hp)
      (isHilbertScaleGenerator_volterraB.scaleSubmodule_antitone (by linarith [hp.2])
        ((isHilbertScaleGenerator_volterraB.scaleSubmodule_one).symm ▸ hxbar_dom))
  obtain ⟨hxdag_int, hF, α₀, N, xMin, hgrid, hmin, hrates⟩ :=
    expGrowth_pipeline_core (Real.exp (-1) / (1 + r)) (Real.exp 1 / (1 - r)) hr hxbar_ball
      hxbar_dom (by rw [norm_constOne]) (by rw [norm_constOne]) hδ₀ hq hc₅ hc₆ hc₆₇ hτL hsrc
  exact ⟨xbar, hxbar_ball, hxbar_dom, hxdag_int, tikhonovEReal_constOne_eq_top _ hxbar_dom, hF,
    hsrc, α₀, N, xMin, hgrid, hmin, hrates⟩

/-- Convergence rate `O(δ ^ (p / (1 + p)))` (`0 < p < 1 / 2`) for `balancingParamMod`. -/
theorem expGrowth_balancingParamMod_holder_isBigO {xdag xbar : UnitL2} {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hxbar_ball : xbar ∈ closedBall xdag r)
    (hxbar_dom : xbar ∈ volterraB.domain) {p δ₀ q c₅ c₆ c₇ cBP : ℝ} {α₀ : ℝ → ℝ}
    {N : ℝ → ℕ} {yd : ℝ → UnitL2} {xad : ℝ → ℝ → UnitL2} (hp : p ∈ Ioo (0 : ℝ) (1 / 2))
    (hsrc : xdag - xbar ∈ isHilbertScaleGenerator_volterraB.scaleSubmodule p)
    (hδ₀ : 0 < δ₀) (hq : 1 < q) (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
    (hcBP : oversmoothingK2 (Real.exp (-‖xdag‖) / (1 + r)) * (1 + q ^ (-(1 / (2 * (1 : ℝ) + 2)))) <
      cBP) (hgrid : ∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧ α₀ δ ≤ c₅ * δ ^ (1 / (1 / (2 * (1 : ℝ) + 2))) ∧
      c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧ geomGridPoint (α₀ δ) q (N δ) ≤ c₇)
    (hyd : ∀ᶠ δ in 𝓝[>] 0, ‖expGrowthF xdag - yd δ‖ ≤ δ) (hmin : ∀ᶠ δ in 𝓝[>] 0, ∀ α > 0,
      IsTikhonovMinimizer volterraB (closedBall xdag r) expGrowthF xbar (yd δ) α (xad α δ)) :
    (fun δ ↦ ‖xad (balancingParamMod (α₀ δ) q (N δ) (fun α ↦ xad α δ) 1 cBP δ) δ - xdag‖)
      =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (1 + p))) := by
  obtain ⟨hc_a, hC_a⟩ := expGrowth_twoSided_constants_pos_and_le xdag hr
  have hK2 := oversmoothingK2_pos (Real.exp (-‖xdag‖) / (1 + r))
  refine ((oversmoothing_balancingFirst_holder_rate isHilbertScaleGenerator_volterraB zero_lt_one
    hc_a hC_a (closedBall_admissible_expGrowthF xdag hr.1).1 hxbar_ball hxbar_dom
    (obeysTwoSidedCondition_expGrowthF xdag hr) hδ₀ hq hc₅ hc₆ ((lt_div_iff₀' hK2).mpr hcBP)
    hgrid hp.1 (by linarith [hp.2]) hsrc).2 hyd hmin).congr'
      (Eventually.of_forall fun δ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [osLam_eq, ← balancingParamMod_eq_balancingParamFirst
    (α₀ δ) q (N δ) (fun α ↦ xad α δ) 1 cBP δ hK2]

end ExponentialGrowthPipeline

end Papers.arxiv_2012_11216
