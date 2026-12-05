module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angshuman R. Goswami and Zsolt Páles, "On approximately convex and affine functions",
arXiv:2012.12066v1 (2020-12-22), https://arxiv.org/abs/2012.12066v1.
Original paper copyright (c) 2020 Angshuman R. Goswami and Zsolt Páles, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2012_12066.Defs

import Papers.arxiv_2012_12066.Basic

/-!
# Section 4: Optimal Error Functions

Necessary and sufficient criteria for property $\Gamma$, multivariate telescoping bounds, cone and
limit closure of $\mathscr{E}^\Gamma(I)$ and $\mathscr{E}_0^\Gamma(I)$, iterative construction and
vanishing criteria for the $\Gamma$-envelope $\Phi^\Gamma$, invariance of $\mathscr{C}_\Phi(I)$ and
$\mathscr{A}_\Phi(I)$ under replacement of $\Phi$ by $\Phi^\Gamma$, and rigidity of superquadratic
power error functions, formalizing Section 4 of Angshuman R. Goswami and Zsolt Páles, *On
approximately convex and affine functions* (`arXiv:2012.12066v1`, 2020-12-22).

## Main declarations

- **Subadditivity and property $\Gamma$**:
  - `Papers.arxiv_2012_12066.SubadditiveOn.hasPropertyGamma`,
    `Papers.arxiv_2012_12066.nonempty_interiorErrorDom`,
    `Papers.arxiv_2012_12066.not_subadditiveOn_powerErrorFun_two_of_nonempty`,
    `Papers.arxiv_2012_12066.not_subadditiveOn_powerErrorFun_two`.
- **Necessary and sufficient conditions for property $\Gamma$**:
  - `Papers.arxiv_2012_12066.HasPropertyGamma.subadditiveOn_sqrt_interior`,
    `Papers.arxiv_2012_12066.HasPropertyGamma.subadditiveOn_sqrt`,
    `Papers.arxiv_2012_12066.HasPropertyGamma.subadditiveOn_div_self`,
    `Papers.arxiv_2012_12066.HasPropertyGamma.mul_antitoneOn`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_sq`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_of_antitoneOn_div_sq`.
- **Power error functions and multivariate property $\Gamma$**:
  - `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_of_le`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_two`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_iff_of_nonempty`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_iff`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_Ioi_iff`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_Ici_iff`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_univ_iff`,
    `Papers.arxiv_2012_12066.HasPropertyGamma.sum_le`.
- **Closure properties of $\mathscr{E}^\Gamma(I)$ and $\mathscr{E}_0^\Gamma(I)$**:
  - `Papers.arxiv_2012_12066.HasPropertyGamma.add`,
    `Papers.arxiv_2012_12066.HasPropertyGamma.smul_of_nonneg`,
    `Papers.arxiv_2012_12066.HasPropertyGamma.max`, `Papers.arxiv_2012_12066.isErrorFun_iSup`,
    `Papers.arxiv_2012_12066.isZeroErrorFun_iSup`, `Papers.arxiv_2012_12066.hasPropertyGamma_iSup`,
    `Papers.arxiv_2012_12066.isErrorFun_sSup`, `Papers.arxiv_2012_12066.isZeroErrorFun_sSup`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_sSup`, `Papers.arxiv_2012_12066.isErrorFun_iInf`,
    `Papers.arxiv_2012_12066.isZeroErrorFun_iInf`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_iInf_of_chain`,
    `Papers.arxiv_2012_12066.isErrorFun_sInf`, `Papers.arxiv_2012_12066.isZeroErrorFun_sInf`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_sInf_of_chain`,
    `Papers.arxiv_2012_12066.isErrorFun_limsup`, `Papers.arxiv_2012_12066.isZeroErrorFun_limsup`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_limsup`.
- **Iterative construction and vanishing of the $\Gamma$-envelope**:
  - `Papers.arxiv_2012_12066.gammaIter_antitone_of_isZeroErrorFun`,
    `Papers.arxiv_2012_12066.iInf_gammaIter_eq_gammaEnvelope`,
    `Papers.arxiv_2012_12066.tendsto_gammaIter_gammaEnvelope`,
    `Papers.arxiv_2012_12066.gammaEnvelope_eq_zero_of_tendsto_div_sq`,
    `Papers.arxiv_2012_12066.gammaEnvelope_eq_zero_of_isZeroErrorFun_of_tendsto_div_sq`,
    `Papers.arxiv_2012_12066.gammaEnvelope_powerErrorFun_of_le`,
    `Papers.arxiv_2012_12066.gammaEnvelope_powerErrorFun_of_two_lt`,
    `Papers.arxiv_2012_12066.gammaEnvelope_powerErrorFun_eq_ite`.
- **Invariance under $\Phi \mapsto \Phi^\Gamma$ and superquadratic rigidity**:
  - `Papers.arxiv_2012_12066.isPhiConvexOn_gammaTransform`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_iff_gammaEnvelope`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_iff_gammaEnvelope`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_set_eq_gammaEnvelope`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_set_eq_gammaEnvelope`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_powerErrorFun_iff_zero`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_powerErrorFun_iff_convexOn`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_powerErrorFun_iff_zero`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_powerErrorFun_iff_exists_affine`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_powerErrorFun_set_eq_zero`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_powerErrorFun_set_eq_zero`.
- **Concrete non-degenerate witnesses on $(-1, 2)$**:
  - `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_three_halves`,
    `Papers.arxiv_2012_12066.not_subadditiveOn_powerErrorFun_three_halves`,
    `Papers.arxiv_2012_12066.not_isPhiConvexOn_neg_sq_powerErrorFun_three`.

## Source correspondence

- Section 4, introductory remark on subadditive error functions:
  `Papers.arxiv_2012_12066.SubadditiveOn.hasPropertyGamma`,
  `Papers.arxiv_2012_12066.not_subadditiveOn_powerErrorFun_two_of_nonempty`,
  `Papers.arxiv_2012_12066.not_subadditiveOn_powerErrorFun_two`.
- Section 4, Theorem 4.1: `Papers.arxiv_2012_12066.HasPropertyGamma.subadditiveOn_sqrt_interior`,
  `Papers.arxiv_2012_12066.HasPropertyGamma.subadditiveOn_sqrt`,
  `Papers.arxiv_2012_12066.HasPropertyGamma.subadditiveOn_div_self`,
  `Papers.arxiv_2012_12066.HasPropertyGamma.mul_antitoneOn`,
  `Papers.arxiv_2012_12066.hasPropertyGamma_of_antitoneOn_div_sq`.
- Section 4, Corollary 4.2: `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_of_le`,
  `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_iff_of_nonempty`,
  `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_iff`,
  `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_Ioi_iff`,
  `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_Ici_iff`,
  `Papers.arxiv_2012_12066.hasPropertyGamma_powerErrorFun_univ_iff`.
- Section 4, Proposition 4.3: `Papers.arxiv_2012_12066.HasPropertyGamma.sum_le`.
- Section 4, Proposition 4.4: `Papers.arxiv_2012_12066.HasPropertyGamma.add`,
  `Papers.arxiv_2012_12066.HasPropertyGamma.smul_of_nonneg`,
  `Papers.arxiv_2012_12066.HasPropertyGamma.max`,
  `Papers.arxiv_2012_12066.hasPropertyGamma_iSup`, `Papers.arxiv_2012_12066.hasPropertyGamma_sSup`,
  `Papers.arxiv_2012_12066.hasPropertyGamma_iInf_of_chain`,
  `Papers.arxiv_2012_12066.hasPropertyGamma_sInf_of_chain`,
  `Papers.arxiv_2012_12066.hasPropertyGamma_limsup`,
  `Papers.arxiv_2012_12066.isZeroErrorFun_limsup`.
- Section 4, Theorem 4.5: `Papers.arxiv_2012_12066.gammaIter_antitone_of_isZeroErrorFun`,
  `Papers.arxiv_2012_12066.iInf_gammaIter_eq_gammaEnvelope`,
  `Papers.arxiv_2012_12066.tendsto_gammaIter_gammaEnvelope`.
- Section 4, Theorem 4.6: `Papers.arxiv_2012_12066.gammaEnvelope_eq_zero_of_tendsto_div_sq`,
  `Papers.arxiv_2012_12066.gammaEnvelope_eq_zero_of_isZeroErrorFun_of_tendsto_div_sq`.
- Section 4, Corollary 4.7: `Papers.arxiv_2012_12066.gammaEnvelope_powerErrorFun_of_le`,
  `Papers.arxiv_2012_12066.gammaEnvelope_powerErrorFun_of_two_lt`,
  `Papers.arxiv_2012_12066.gammaEnvelope_powerErrorFun_eq_ite`.
- Section 4, Theorem 4.8: `Papers.arxiv_2012_12066.isPhiConvexOn_gammaTransform`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_iff_gammaEnvelope`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_iff_gammaEnvelope`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_set_eq_gammaEnvelope`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_set_eq_gammaEnvelope`.
- Section 4, Corollary 4.9: `Papers.arxiv_2012_12066.isPhiConvexOn_powerErrorFun_iff_zero`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_powerErrorFun_iff_convexOn`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_powerErrorFun_iff_zero`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_powerErrorFun_iff_exists_affine`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_powerErrorFun_set_eq_zero`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_powerErrorFun_set_eq_zero`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2012_12066

/-! ### Subadditive error functions and property $\Gamma$ -/

/-- Every error function on $I$ that is subadditive on `errorDom I` possesses property $\Gamma$ on
$I$. -/
theorem SubadditiveOn.hasPropertyGamma {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ)
    (hsub : SubadditiveOn Φ (errorDom I)) : HasPropertyGamma Φ I := by
  rw [hasPropertyGamma_iff]
  intro x hx y hy hy₀ hxy
  have hx₀ : 0 ≤ x := (mem_errorDom_iff.mp hx).1
  have hΦy : 0 ≤ Φ y := isErrorFun_iff.mp hΦ y hy
  have hcoef : 1 ≤ (2 * x + y) / y := (le_div_iff₀ hy₀).mpr (by linarith)
  have hmul : Φ y ≤ ((2 * x + y) / y) * Φ y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef hΦy
  linarith [subadditiveOn_iff.mp hsub x hx y hy hxy]

/-- Every nonempty open set $I \subseteq \mathbb{R}$ has nonempty open positive error domain
`interiorErrorDom I`. -/
theorem nonempty_interiorErrorDom {I : Set ℝ} (hne : I.Nonempty) (hI : IsOpen I) :
    (interiorErrorDom I).Nonempty := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨y, hy, huy⟩ := (exists_lt_and_gt_of_mem hI hu).2
  exact ⟨y - u, sub_mem_interiorErrorDom_of_lt hI hu hy huy⟩

/-- Whenever `interiorErrorDom I` is nonempty, the quadratic power error function `powerErrorFun 2`
is not subadditive on `errorDom I` (even though it possesses property $\Gamma$). -/
theorem not_subadditiveOn_powerErrorFun_two_of_nonempty {I : Set ℝ}
    (hne : (interiorErrorDom I).Nonempty) :
    ¬ SubadditiveOn (powerErrorFun 2) (errorDom I) := by
  intro hsub
  obtain ⟨u, hu⟩ := hne
  obtain ⟨hu₀, hu_err⟩ := mem_interiorErrorDom_iff_pos_and_mem_errorDom.mp hu
  have hx₀ : 0 < u / 2 := half_pos hu₀
  have hx_err : u / 2 ∈ errorDom I := mem_errorDom_of_le hx₀.le (half_le_self hu₀.le) hu_err
  have hle := subadditiveOn_iff.mp hsub (u / 2) hx_err (u / 2) hx_err
    (by rwa [add_halves])
  rw [add_halves, powerErrorFun_of_pos 2 hu₀, powerErrorFun_of_pos 2 hx₀,
    Real.rpow_two, Real.rpow_two] at hle
  have hsq_pos : 0 < u ^ 2 := sq_pos_of_pos hu₀
  nlinarith

/-- On any nonempty open set $I \subseteq \mathbb{R}$, `powerErrorFun 2` is not subadditive on
`errorDom I`. -/
theorem not_subadditiveOn_powerErrorFun_two {I : Set ℝ} (hne : I.Nonempty) (hI : IsOpen I) :
    ¬ SubadditiveOn (powerErrorFun 2) (errorDom I) :=
  not_subadditiveOn_powerErrorFun_two_of_nonempty (nonempty_interiorErrorDom hne hI)

/-! ### Necessary and sufficient conditions for property $\Gamma$ -/

/-- If an error function $\Phi$ on $I$ possesses property $\Gamma$, then $t \mapsto \sqrt{\Phi(t)}$
is subadditive on `interiorErrorDom I`. -/
theorem HasPropertyGamma.subadditiveOn_sqrt_interior {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ)
    (hΓ : HasPropertyGamma Φ I) :
    SubadditiveOn (fun t ↦ Real.sqrt (Φ t)) (interiorErrorDom I) := by
  rw [subadditiveOn_iff]
  intro x hx y hy hxy
  obtain ⟨hx₀, hx_err⟩ := mem_interiorErrorDom_iff_pos_and_mem_errorDom.mp hx
  obtain ⟨hy₀, hy_err⟩ := mem_interiorErrorDom_iff_pos_and_mem_errorDom.mp hy
  obtain ⟨_, hxy_err⟩ := mem_interiorErrorDom_iff_pos_and_mem_errorDom.mp hxy
  have hΦx : 0 ≤ Φ x := isErrorFun_iff.mp hΦ x hx_err
  have hΦy : 0 ≤ Φ y := isErrorFun_iff.mp hΦ y hy_err
  have h1 : Φ (x + y) ≤ Φ x + Φ y + 2 * ((x / y) * Φ y) := by
    have h := hasPropertyGamma_iff.mp hΓ x hx_err y hy_err hy₀ hxy_err
    have hEq : ((2 * x + y) / y) * Φ y = Φ y + 2 * ((x / y) * Φ y) := by
      field_simp [hy₀.ne']; ring
    linarith
  have h2 : Φ (x + y) ≤ Φ x + Φ y + 2 * ((y / x) * Φ x) := by
    have h := hasPropertyGamma_iff.mp hΓ y hy_err x hx_err hx₀ (by rwa [add_comm])
    have hEq : ((2 * y + x) / x) * Φ x = Φ x + 2 * ((y / x) * Φ x) := by
      field_simp [hx₀.ne']; ring
    rw [add_comm y x] at h
    linarith
  let a : ℝ := (x / y) * Φ y
  let b : ℝ := (y / x) * Φ x
  let s : ℝ := Real.sqrt (Φ x) * Real.sqrt (Φ y)
  have hs₀ : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hab : a * b = s ^ 2 := by
    dsimp only [a, b, s]
    rw [mul_pow, Real.sq_sqrt hΦx, Real.sq_sqrt hΦy]
    field_simp [hx₀.ne', hy₀.ne']
  have hmin : a ≤ s ∨ b ≤ s := by
    by_contra! hlt
    nlinarith [hlt.1, hlt.2, hs₀, hab]
  have hsq : Φ (x + y) ≤ (Real.sqrt (Φ x) + Real.sqrt (Φ y)) ^ 2 := by
    have hrhs : Φ x + Φ y + 2 * s = (Real.sqrt (Φ x) + Real.sqrt (Φ y)) ^ 2 := by
      dsimp only [s]
      rw [add_sq, Real.sq_sqrt hΦx, Real.sq_sqrt hΦy]
      ring
    rcases hmin with ha | hb
    · linarith
    · linarith
  exact (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hsq

/-- If an error function $\Phi$ on $I$ possesses property $\Gamma$, then $t \mapsto \sqrt{\Phi(t)}$
is subadditive on `errorDom I`. -/
theorem HasPropertyGamma.subadditiveOn_sqrt {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ)
    (hΓ : HasPropertyGamma Φ I) :
    SubadditiveOn (fun t ↦ Real.sqrt (Φ t)) (errorDom I) := by
  rw [subadditiveOn_iff]
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (mem_errorDom_iff.mp hx).1 with rfl | hx₀
  · rw [zero_add]
    linarith [Real.sqrt_nonneg (Φ 0)]
  · rcases eq_or_lt_of_le (mem_errorDom_iff.mp hy).1 with rfl | hy₀
    · rw [add_zero]
      linarith [Real.sqrt_nonneg (Φ 0)]
    · exact subadditiveOn_iff.mp (hΓ.subadditiveOn_sqrt_interior hΦ)
        x (mem_interiorErrorDom_iff_pos_and_mem_errorDom.mpr ⟨hx₀, hx⟩)
        y (mem_interiorErrorDom_iff_pos_and_mem_errorDom.mpr ⟨hy₀, hy⟩)
        (mem_interiorErrorDom_iff_pos_and_mem_errorDom.mpr ⟨add_pos hx₀ hy₀, hxy⟩)

/-- If $\Phi$ possesses property $\Gamma$ on $I$, then $t \mapsto \Phi(t) / t$ is subadditive on
`interiorErrorDom I`. -/
theorem HasPropertyGamma.subadditiveOn_div_self {I : Set ℝ} {Φ : ℝ → ℝ}
    (hΓ : HasPropertyGamma Φ I) :
    SubadditiveOn (fun t ↦ Φ t / t) (interiorErrorDom I) := by
  rw [subadditiveOn_iff]
  intro x hx y hy hxy
  obtain ⟨hx₀, hx_err⟩ := mem_interiorErrorDom_iff_pos_and_mem_errorDom.mp hx
  obtain ⟨hy₀, hy_err⟩ := mem_interiorErrorDom_iff_pos_and_mem_errorDom.mp hy
  obtain ⟨hxy₀, hxy_err⟩ := mem_interiorErrorDom_iff_pos_and_mem_errorDom.mp hxy
  have h1 := hasPropertyGamma_iff.mp hΓ x hx_err y hy_err hy₀ hxy_err
  have h2 := hasPropertyGamma_iff.mp hΓ y hy_err x hx_err hx₀ (by rwa [add_comm])
  rw [add_comm y x] at h2
  have hsum : 2 * Φ (x + y) ≤ 2 * ((x + y) * (Φ x / x + Φ y / y)) := by
    have hEq : (Φ x + ((2 * x + y) / y) * Φ y) + (Φ y + ((2 * y + x) / x) * Φ x) =
        2 * ((x + y) * (Φ x / x + Φ y / y)) := by
      field_simp [hx₀.ne', hy₀.ne']; ring
    linarith
  exact (div_le_iff₀ hxy₀).mpr (by linarith)

/-- Multiplying an error function $\Phi \in \mathscr{E}^\Gamma(I)$ by a function
$\varphi : \mathbb{R} \to \mathbb{R}$ that is nonnegative on `errorDom I` and antitone on
`interiorErrorDom I` preserves property $\Gamma$ on $I$. -/
theorem HasPropertyGamma.mul_antitoneOn {I : Set ℝ} {Φ φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ)
    (hΓ : HasPropertyGamma Φ I) (hφ_nonneg : ∀ t ∈ errorDom I, 0 ≤ φ t)
    (hφ_anti : AntitoneOn φ (interiorErrorDom I)) :
    HasPropertyGamma (fun t ↦ φ t * Φ t) I := by
  rw [hasPropertyGamma_iff]
  intro x hx y hy hy₀ hxy
  rcases eq_or_lt_of_le (mem_errorDom_iff.mp hx).1 with rfl | hx₀
  · rw [zero_add, show (2 * (0 : ℝ) + y) / y = 1 by field_simp [hy₀.ne']; ring, one_mul]
    linarith [mul_nonneg (hφ_nonneg 0 hx) (isErrorFun_iff.mp hΦ 0 hx)]
  · have hx_int : x ∈ interiorErrorDom I :=
      mem_interiorErrorDom_iff_pos_and_mem_errorDom.mpr ⟨hx₀, hx⟩
    have hy_int : y ∈ interiorErrorDom I :=
      mem_interiorErrorDom_iff_pos_and_mem_errorDom.mpr ⟨hy₀, hy⟩
    have hxy_int : x + y ∈ interiorErrorDom I :=
      mem_interiorErrorDom_iff_pos_and_mem_errorDom.mpr ⟨add_pos hx₀ hy₀, hxy⟩
    have hφx : φ (x + y) ≤ φ x := hφ_anti hx_int hxy_int (by linarith)
    have hφy : φ (x + y) ≤ φ y := hφ_anti hy_int hxy_int (by linarith)
    have hcoef : 0 ≤ (2 * x + y) / y := div_nonneg (by linarith) hy₀.le
    have hmul := mul_le_mul_of_nonneg_left (hasPropertyGamma_iff.mp hΓ x hx y hy hy₀ hxy)
      (hφ_nonneg (x + y) hxy)
    have hterm1 : φ (x + y) * Φ x ≤ φ x * Φ x :=
      mul_le_mul_of_nonneg_right hφx (isErrorFun_iff.mp hΦ x hx)
    have hterm2 : φ (x + y) * (((2 * x + y) / y) * Φ y) ≤ ((2 * x + y) / y) * (φ y * Φ y) := by
      calc
        φ (x + y) * (((2 * x + y) / y) * Φ y)
          = ((2 * x + y) / y) * (φ (x + y) * Φ y) := by ring
        _ ≤ ((2 * x + y) / y) * (φ y * Φ y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hφy (isErrorFun_iff.mp hΦ y hy)) hcoef
    linarith

/-- The quadratic function $t \mapsto t^2$ possesses property $\Gamma$ on every $I \subseteq
\mathbb{R}$ (with equality for all $y \ne 0$). -/
theorem hasPropertyGamma_sq (I : Set ℝ) : HasPropertyGamma (fun t ↦ t ^ 2) I := by
  rw [hasPropertyGamma_iff]
  intro x _ y _ hy₀ _
  have hEq : (x + y) ^ 2 = x ^ 2 + ((2 * x + y) / y) * y ^ 2 := by
    field_simp [hy₀.ne']; ring
  exact hEq.le

/-- Any error function $\Psi \in \mathscr{E}(I)$ such that $t \mapsto \Psi(t) / t^2$ is antitone on
`interiorErrorDom I` possesses property $\Gamma$ on $I$. -/
theorem hasPropertyGamma_of_antitoneOn_div_sq {I : Set ℝ} {Ψ : ℝ → ℝ} (hΨ : IsErrorFun I Ψ)
    (hanti : AntitoneOn (fun t ↦ Ψ t / t ^ 2) (interiorErrorDom I)) :
    HasPropertyGamma Ψ I := by
  have hsq_err : IsErrorFun I (fun t ↦ t ^ 2) := isErrorFun_iff.mpr fun t _ ↦ sq_nonneg t
  have hφ_nonneg : ∀ t ∈ errorDom I, 0 ≤ Ψ t / t ^ 2 :=
    fun t ht ↦ div_nonneg (isErrorFun_iff.mp hΨ t ht) (sq_nonneg t)
  have hprod := (hasPropertyGamma_sq I).mul_antitoneOn hsq_err hφ_nonneg hanti
  rw [hasPropertyGamma_iff]
  intro x hx y hy hy₀ hxy
  rcases eq_or_lt_of_le (mem_errorDom_iff.mp hx).1 with rfl | hx₀
  · rw [zero_add, show (2 * (0 : ℝ) + y) / y = 1 by field_simp [hy₀.ne']; ring, one_mul]
    linarith [isErrorFun_iff.mp hΨ 0 hx]
  · have h := hasPropertyGamma_iff.mp hprod x hx y hy hy₀ hxy
    have hxy₀ : 0 < x + y := add_pos hx₀ hy₀
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hxy₀.ne'), div_mul_cancel₀ _ (pow_ne_zero 2 hx₀.ne'),
      div_mul_cancel₀ _ (pow_ne_zero 2 hy₀.ne')] at h

/-! ### Power error functions and multivariate telescoping inequality -/

/-- For every $p \le 2$ and every $I \subseteq \mathbb{R}$, the power error function
`powerErrorFun p` possesses property $\Gamma$ on $I$. -/
theorem hasPropertyGamma_powerErrorFun_of_le {I : Set ℝ} {p : ℝ} (hp : p ≤ 2) :
    HasPropertyGamma (powerErrorFun p) I := by
  refine hasPropertyGamma_of_antitoneOn_div_sq (isErrorFun_powerErrorFun I p) ?_
  intro x hx y hy hxy
  dsimp only
  have hx₀ : 0 < x := (mem_interiorErrorDom_iff.mp hx).1
  have hy₀ : 0 < y := (mem_interiorErrorDom_iff.mp hy).1
  rw [powerErrorFun_of_pos p hx₀, powerErrorFun_of_pos p hy₀,
    ← Real.rpow_two x, ← Real.rpow_two y, ← Real.rpow_sub hx₀ p 2, ← Real.rpow_sub hy₀ p 2]
  exact Real.rpow_le_rpow_of_nonpos hx₀ hxy (sub_nonpos.mpr hp)

/-- The quadratic power error function `powerErrorFun 2` possesses property $\Gamma$ on every
$I \subseteq \mathbb{R}$. -/
theorem hasPropertyGamma_powerErrorFun_two (I : Set ℝ) :
    HasPropertyGamma (powerErrorFun 2) I :=
  hasPropertyGamma_powerErrorFun_of_le le_rfl

/-- Whenever `interiorErrorDom I` is nonempty, `powerErrorFun p` possesses property $\Gamma$ on $I$
if and only if $p \le 2$. -/
theorem hasPropertyGamma_powerErrorFun_iff_of_nonempty {I : Set ℝ}
    (hne : (interiorErrorDom I).Nonempty) {p : ℝ} :
    HasPropertyGamma (powerErrorFun p) I ↔ p ≤ 2 := by
  refine ⟨fun hΓ ↦ ?_, hasPropertyGamma_powerErrorFun_of_le⟩
  obtain ⟨u, hu⟩ := hne
  obtain ⟨hu₀, hu_err⟩ := mem_interiorErrorDom_iff_pos_and_mem_errorDom.mp hu
  have hx₀ : 0 < u / 2 := half_pos hu₀
  have hx_int : u / 2 ∈ interiorErrorDom I :=
    mem_interiorErrorDom_iff_pos_and_mem_errorDom.mpr
      ⟨hx₀, mem_errorDom_of_le hx₀.le (half_le_self hu₀.le) hu_err⟩
  have hsub := subadditiveOn_iff.mp hΓ.subadditiveOn_div_self (u / 2) hx_int (u / 2) hx_int
    (by rwa [add_halves])
  have hdiv : ∀ {t : ℝ}, 0 < t → powerErrorFun p t / t = t ^ (p - 1) := by
    intro t ht
    rw [powerErrorFun_of_pos p ht, Real.rpow_sub ht p 1, Real.rpow_one]
  rw [add_halves, hdiv hu₀, hdiv hx₀, Real.div_rpow hu₀.le zero_le_two (p - 1)] at hsub
  have hu_pos : 0 < u ^ (p - 1) := Real.rpow_pos_of_pos hu₀ (p - 1)
  have h2_pos : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos zero_lt_two (p - 1)
  have hmul : u ^ (p - 1) * (2 : ℝ) ^ (p - 1) ≤ u ^ (p - 1) * (2 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have h := mul_le_mul_of_nonneg_right hsub h2_pos.le
    rw [add_mul, div_mul_cancel₀ _ h2_pos.ne'] at h
    linarith
  have h2_le : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ (1 : ℝ) := le_of_mul_le_mul_left hmul hu_pos
  linarith [(Real.rpow_le_rpow_left_iff one_lt_two).mp h2_le]

/-- On any nonempty open set $I \subseteq \mathbb{R}$, `powerErrorFun p` possesses property
$\Gamma$ on $I$ if and only if $p \le 2$. -/
theorem hasPropertyGamma_powerErrorFun_iff {I : Set ℝ} (hne : I.Nonempty) (hI : IsOpen I)
    {p : ℝ} :
    HasPropertyGamma (powerErrorFun p) I ↔ p ≤ 2 :=
  hasPropertyGamma_powerErrorFun_iff_of_nonempty (nonempty_interiorErrorDom hne hI)

/-- On $(0, \infty)$, `powerErrorFun p` possesses property $\Gamma$ if and only if $p \le 2$. -/
theorem hasPropertyGamma_powerErrorFun_Ioi_iff {p : ℝ} :
    HasPropertyGamma (powerErrorFun p) (Set.Ioi 0) ↔ p ≤ 2 :=
  hasPropertyGamma_powerErrorFun_iff ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ isOpen_Ioi

/-- On $[0, \infty)$, `powerErrorFun p` possesses property $\Gamma$ if and only if $p \le 2$. -/
theorem hasPropertyGamma_powerErrorFun_Ici_iff {p : ℝ} :
    HasPropertyGamma (powerErrorFun p) (Set.Ici 0) ↔ p ≤ 2 := by
  have hediam : Metric.ediam (Set.Ici (0 : ℝ)) = ⊤ :=
    top_unique (ediam_Ioi 0 ▸ Metric.ediam_mono Set.Ioi_subset_Ici_self)
  refine hasPropertyGamma_powerErrorFun_iff_of_nonempty ⟨1, ?_⟩
  rw [interiorErrorDom_of_ediam_eq_top hediam]
  exact Set.mem_Ioi.mpr zero_lt_one

/-- On $\mathbb{R}$, `powerErrorFun p` possesses property $\Gamma$ if and only if $p \le 2$. -/
theorem hasPropertyGamma_powerErrorFun_univ_iff {p : ℝ} :
    HasPropertyGamma (powerErrorFun p) Set.univ ↔ p ≤ 2 :=
  hasPropertyGamma_powerErrorFun_iff Set.univ_nonempty isOpen_univ

/-- Multivariate inequality for property $\Gamma$: if $\Phi$ possesses property $\Gamma$ on $I$,
$u_0 \ge 0$, $u_{i+1} > 0$ for all $i : \mathrm{Fin}\; n$, and
$\sum_i u_i \in \mathrm{errorDom}(I)$, then $\Phi(\sum_i u_i) \le \Phi(u_0) + \sum_{i=0}^{n-1}
\frac{2(\sum_{j < i+1} u_j) + u_{i+1}}{u_{i+1}} \Phi(u_{i+1})$. -/
theorem HasPropertyGamma.sum_le {I : Set ℝ} {Φ : ℝ → ℝ} (hΓ : HasPropertyGamma Φ I)
    {n : ℕ} {u : Fin (n + 1) → ℝ} (hu₀ : 0 ≤ u 0) (hu_pos : ∀ i : Fin n, 0 < u i.succ)
    (hsum : (∑ i, u i) ∈ errorDom I) :
    Φ (∑ i, u i) ≤ Φ (u 0) +
      ∑ i : Fin n, ((2 * (∑ j ∈ Finset.Iio i.succ, u j) + u i.succ) / u i.succ) * Φ (u i.succ) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    let v : Fin (m + 1) → ℝ := fun i ↦ u i.castSucc
    let y : ℝ := u (Fin.last m).succ
    have hv_nonneg : ∀ j : Fin (m + 1), 0 ≤ v j :=
      Fin.cases hu₀ (fun i ↦ by simpa only [v, Fin.succ_castSucc] using (hu_pos i.castSucc).le)
    have hx₀ : 0 ≤ ∑ j : Fin (m + 1), v j := Finset.sum_nonneg fun j _ ↦ hv_nonneg j
    have hy₀ : 0 < y := hu_pos (Fin.last m)
    have hsplit : ∑ i : Fin (m + 2), u i = (∑ j : Fin (m + 1), v j) + y := by
      simpa only [v, y, Fin.succ_last] using Fin.sum_univ_castSucc u
    have hx_err : (∑ j : Fin (m + 1), v j) ∈ errorDom I :=
      mem_errorDom_of_le hx₀ (by linarith) (hsplit ▸ hsum)
    have hstep := hasPropertyGamma_iff_of_nonneg_pos.mp hΓ (∑ j, v j) y hx₀ hy₀ (hsplit ▸ hsum)
    have hih := ih (u := v) hu₀
      (fun i ↦ by simpa only [v, Fin.succ_castSucc] using hu_pos i.castSucc) hx_err
    have hprefix : ∀ i : Fin m,
        ∑ j ∈ Finset.Iio i.succ, v j = ∑ k ∈ Finset.Iio i.castSucc.succ, u k := by
      intro i
      refine Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ j.castSucc) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Iio, Fin.lt_def] at hj ⊢
        simpa [Fin.val_castSucc] using hj
      · intro j₁ _ j₂ _ hEq
        exact Fin.castSucc_inj.mp hEq
      · intro k hk
        rw [Finset.mem_Iio, Fin.lt_def] at hk
        refine ⟨⟨k.val, by omega⟩, ?_, Fin.ext rfl⟩
        rw [Finset.mem_Iio, Fin.lt_def]
        exact hk
      · intro _ _
        rfl
    have hlast : ∑ j : Fin (m + 1), v j = ∑ k ∈ Finset.Iio (Fin.last m).succ, u k := by
      refine Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ j.castSucc) ?_ ?_ ?_ ?_
      · intro j _
        rw [Finset.mem_Iio, Fin.lt_def, Fin.succ_last]
        exact j.isLt
      · intro j₁ _ j₂ _ hEq
        exact Fin.castSucc_inj.mp hEq
      · intro k hk
        rw [Finset.mem_Iio, Fin.lt_def, Fin.succ_last, Fin.val_last] at hk
        exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _
        rfl
    have hrhs : ∑ i : Fin (m + 1),
          ((2 * (∑ k ∈ Finset.Iio i.succ, u k) + u i.succ) / u i.succ) * Φ (u i.succ) =
        (∑ i : Fin m, ((2 * (∑ j ∈ Finset.Iio i.succ, v j) + v i.succ) / v i.succ) * Φ (v i.succ)) +
          ((2 * (∑ j : Fin (m + 1), v j) + y) / y) * Φ y := by
      rw [Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
      · rw [hprefix i]
        simp only [v, Fin.succ_castSucc]
      · rw [hlast]
    have hv0 : v 0 = u 0 := rfl
    rw [hv0] at hih
    rw [hsplit, hrhs]
    linarith

/-! ### Closure properties of $\mathscr{E}^\Gamma(I)$ and $\mathscr{E}_0^\Gamma(I)$ -/

/-- Pointwise addition preserves `HasPropertyGamma` on $I$. -/
theorem HasPropertyGamma.add {I : Set ℝ} {Φ Ψ : ℝ → ℝ} (hΦ : HasPropertyGamma Φ I)
    (hΨ : HasPropertyGamma Ψ I) : HasPropertyGamma (Φ + Ψ) I := by
  rw [hasPropertyGamma_iff]
  intro x hx y hy hy₀ hxy
  have h1 := hasPropertyGamma_iff.mp hΦ x hx y hy hy₀ hxy
  have h2 := hasPropertyGamma_iff.mp hΨ x hx y hy hy₀ hxy
  simp only [Pi.add_apply]
  linarith

/-- Multiplication by a nonnegative scalar preserves `HasPropertyGamma` on $I$. -/
theorem HasPropertyGamma.smul_of_nonneg {I : Set ℝ} {Φ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hΦ : HasPropertyGamma Φ I) : HasPropertyGamma (c • Φ) I := by
  rw [hasPropertyGamma_iff]
  intro x hx y hy hy₀ hxy
  have h := mul_le_mul_of_nonneg_left (hasPropertyGamma_iff.mp hΦ x hx y hy hy₀ hxy) hc
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- Pointwise binary maximum preserves `HasPropertyGamma` on $I$. -/
theorem HasPropertyGamma.max {I : Set ℝ} {Φ Ψ : ℝ → ℝ} (hΦ : HasPropertyGamma Φ I)
    (hΨ : HasPropertyGamma Ψ I) : HasPropertyGamma (fun t ↦ max (Φ t) (Ψ t)) I := by
  rw [hasPropertyGamma_iff]
  intro x hx y hy hy₀ hxy
  have hcoef : 0 ≤ (2 * x + y) / y :=
    div_nonneg (by linarith [(mem_errorDom_iff.mp hx).1]) hy₀.le
  refine max_le ?_ ?_
  · exact (hasPropertyGamma_iff.mp hΦ x hx y hy hy₀ hxy).trans
      (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_left _ _) hcoef))
  · exact (hasPropertyGamma_iff.mp hΨ x hx y hy hy₀ hxy).trans
      (add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hcoef))

/-- The pointwise supremum of a nonempty family of error functions on $I$ is an error function on
$I$. -/
theorem isErrorFun_iSup {I : Set ℝ} {ι : Type*} [Nonempty ι] {Φ : ι → ℝ → ℝ}
    (hΦ : ∀ i, IsErrorFun I (Φ i)) :
    IsErrorFun I (fun t ↦ ⨆ i, Φ i t) := by
  rw [isErrorFun_iff]
  intro t ht
  by_cases hbt : BddAbove (Set.range (fun i ↦ Φ i t))
  · let i₀ : ι := Classical.arbitrary ι
    exact (isErrorFun_iff.mp (hΦ i₀) t ht).trans (le_ciSup hbt i₀)
  · rw [Real.iSup_of_not_bddAbove hbt]

/-- The pointwise supremum of a nonempty family in `IsZeroErrorFun I` belongs to
`IsZeroErrorFun I`. -/
theorem isZeroErrorFun_iSup {I : Set ℝ} {ι : Type*} [Nonempty ι] {Φ : ι → ℝ → ℝ}
    (hΦ : ∀ i, IsZeroErrorFun I (Φ i)) :
    IsZeroErrorFun I (fun t ↦ ⨆ i, Φ i t) := by
  rw [isZeroErrorFun_iff]
  refine ⟨isErrorFun_iSup (fun i ↦ (hΦ i).isErrorFun), ?_⟩
  simp only [(hΦ _).map_zero, ciSup_const]

/-- Pointwise supremum of a nonempty family of functions with property $\Gamma$, assumed pointwise
bounded above on `errorDom I`, possesses property $\Gamma$ on $I$. -/
theorem hasPropertyGamma_iSup {I : Set ℝ} {ι : Type*} [Nonempty ι] {Φ : ι → ℝ → ℝ}
    (hΓ : ∀ i, HasPropertyGamma (Φ i) I)
    (hbdd : ∀ t ∈ errorDom I, BddAbove (Set.range (fun i ↦ Φ i t))) :
    HasPropertyGamma (fun t ↦ ⨆ i, Φ i t) I := by
  rw [hasPropertyGamma_iff]
  intro x hx y hy hy₀ hxy
  have hcoef : 0 ≤ (2 * x + y) / y :=
    div_nonneg (by linarith [(mem_errorDom_iff.mp hx).1]) hy₀.le
  refine ciSup_le fun i ↦ ?_
  have h1 : Φ i x ≤ ⨆ j, Φ j x := le_ciSup (hbdd x hx) i
  have h2 : ((2 * x + y) / y) * Φ i y ≤ ((2 * x + y) / y) * ⨆ j, Φ j y :=
    mul_le_mul_of_nonneg_left (le_ciSup (hbdd y hy) i) hcoef
  linarith [hasPropertyGamma_iff.mp (hΓ i) x hx y hy hy₀ hxy]

/-- Set-indexed pointwise supremum of a nonempty set of error functions on $I$ is an error function
on $I$. -/
theorem isErrorFun_sSup {I : Set ℝ} {S : Set (ℝ → ℝ)} (hne : S.Nonempty)
    (hS : ∀ Φ ∈ S, IsErrorFun I Φ) :
    IsErrorFun I (fun t ↦ sSup ((fun Φ : ℝ → ℝ ↦ Φ t) '' S)) := by
  have hsub : Nonempty S := hne.to_subtype
  have hEq : (fun t ↦ sSup ((fun Φ : ℝ → ℝ ↦ Φ t) '' S)) = fun t ↦ ⨆ Φ : S, Φ.1 t := by
    ext t; rw [Set.image_eq_range]; rfl
  rw [hEq]
  exact isErrorFun_iSup fun Φ ↦ hS Φ.1 Φ.2

/-- Set-indexed pointwise supremum of a nonempty subset of `IsZeroErrorFun I` belongs to
`IsZeroErrorFun I`. -/
theorem isZeroErrorFun_sSup {I : Set ℝ} {S : Set (ℝ → ℝ)} (hne : S.Nonempty)
    (hS : ∀ Φ ∈ S, IsZeroErrorFun I Φ) :
    IsZeroErrorFun I (fun t ↦ sSup ((fun Φ : ℝ → ℝ ↦ Φ t) '' S)) := by
  have hsub : Nonempty S := hne.to_subtype
  have hEq : (fun t ↦ sSup ((fun Φ : ℝ → ℝ ↦ Φ t) '' S)) = fun t ↦ ⨆ Φ : S, Φ.1 t := by
    ext t; rw [Set.image_eq_range]; rfl
  rw [hEq]
  exact isZeroErrorFun_iSup fun Φ ↦ hS Φ.1 Φ.2

/-- Set-indexed pointwise supremum closure of `HasPropertyGamma` on $I$. -/
theorem hasPropertyGamma_sSup {I : Set ℝ} {S : Set (ℝ → ℝ)} (hne : S.Nonempty)
    (hΓ : ∀ Φ ∈ S, HasPropertyGamma Φ I)
    (hbdd : ∀ t ∈ errorDom I, BddAbove ((fun Φ : ℝ → ℝ ↦ Φ t) '' S)) :
    HasPropertyGamma (fun t ↦ sSup ((fun Φ : ℝ → ℝ ↦ Φ t) '' S)) I := by
  rw [hasPropertyGamma_iff]
  intro x hx y hy hy₀ hxy
  have hcoef : 0 ≤ (2 * x + y) / y :=
    div_nonneg (by linarith [(mem_errorDom_iff.mp hx).1]) hy₀.le
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨Φ, hΦ_mem, rfl⟩
  have h1 : Φ x ≤ sSup ((fun Ψ : ℝ → ℝ ↦ Ψ x) '' S) :=
    le_csSup (hbdd x hx) (Set.mem_image_of_mem _ hΦ_mem)
  have h2 : ((2 * x + y) / y) * Φ y ≤ ((2 * x + y) / y) * sSup ((fun Ψ : ℝ → ℝ ↦ Ψ y) '' S) :=
    mul_le_mul_of_nonneg_left (le_csSup (hbdd y hy) (Set.mem_image_of_mem _ hΦ_mem)) hcoef
  linarith [hasPropertyGamma_iff.mp (hΓ Φ hΦ_mem) x hx y hy hy₀ hxy]

/-- The pointwise infimum of any family of error functions on $I$ is an error function on $I$. -/
theorem isErrorFun_iInf {I : Set ℝ} {ι : Type*} {Φ : ι → ℝ → ℝ}
    (hΦ : ∀ i, IsErrorFun I (Φ i)) :
    IsErrorFun I (fun t ↦ ⨅ i, Φ i t) := by
  rw [isErrorFun_iff]
  intro t ht
  by_cases hne : Nonempty ι
  · exact le_ciInf fun i ↦ isErrorFun_iff.mp (hΦ i) t ht
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hne
    simp

/-- The pointwise infimum of a nonempty family in `IsZeroErrorFun I` belongs to
`IsZeroErrorFun I`. -/
theorem isZeroErrorFun_iInf {I : Set ℝ} {ι : Type*} [Nonempty ι] {Φ : ι → ℝ → ℝ}
    (hΦ : ∀ i, IsZeroErrorFun I (Φ i)) :
    IsZeroErrorFun I (fun t ↦ ⨅ i, Φ i t) := by
  rw [isZeroErrorFun_iff]
  refine ⟨isErrorFun_iInf (fun i ↦ (hΦ i).isErrorFun), ?_⟩
  simp only [(hΦ _).map_zero, ciInf_const]

/-- The pointwise infimum of a nonempty chain of error functions on $I$ possessing property
$\Gamma$ possesses property $\Gamma$ on $I$ (with boundedness below on `errorDom I` automatic from
nonnegativity). -/
theorem hasPropertyGamma_iInf_of_chain {I : Set ℝ} {ι : Type*} [Nonempty ι] {Φ : ι → ℝ → ℝ}
    (hΦ : ∀ i, IsErrorFun I (Φ i)) (hΓ : ∀ i, HasPropertyGamma (Φ i) I)
    (hchain : ∀ i j, (∀ t ∈ errorDom I, Φ i t ≤ Φ j t) ∨ (∀ t ∈ errorDom I, Φ j t ≤ Φ i t)) :
    HasPropertyGamma (fun t ↦ ⨅ i, Φ i t) I := by
  have hbdd : ∀ t ∈ errorDom I, BddBelow (Set.range (fun i ↦ Φ i t)) := by
    intro t ht
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact isErrorFun_iff.mp (hΦ i) t ht
  rw [hasPropertyGamma_iff]
  intro x hx y hy hy₀ hxy
  let c : ℝ := (2 * x + y) / y
  have hc_pos : 0 < c := div_pos (by linarith [(mem_errorDom_iff.mp hx).1]) hy₀
  have hpair : ∀ i j : ι, (⨅ m, Φ m (x + y)) ≤ Φ i x + c * Φ j y := by
    intro i j
    obtain ⟨k, hkx, hky⟩ : ∃ k : ι, Φ k x ≤ Φ i x ∧ Φ k y ≤ Φ j y := by
      rcases hchain i j with hij | hji
      · exact ⟨i, le_rfl, hij y hy⟩
      · exact ⟨j, hji x hx, le_rfl⟩
    have hxy_k : (⨅ m, Φ m (x + y)) ≤ Φ k (x + y) := ciInf_le (hbdd (x + y) hxy) k
    have hΓk := hasPropertyGamma_iff.mp (hΓ k) x hx y hy hy₀ hxy
    have hcy : c * Φ k y ≤ c * Φ j y := mul_le_mul_of_nonneg_left hky hc_pos.le
    dsimp only [c] at hcy ⊢
    linarith
  have hleft : ∀ j : ι, (⨅ m, Φ m (x + y)) ≤ (⨅ i, Φ i x) + c * Φ j y := by
    intro j
    have hle : (⨅ m, Φ m (x + y)) - c * Φ j y ≤ ⨅ i, Φ i x :=
      le_ciInf fun i ↦ by linarith [hpair i j]
    linarith
  have hdiv : ((⨅ m, Φ m (x + y)) - (⨅ i, Φ i x)) / c ≤ ⨅ j, Φ j y :=
    le_ciInf fun j ↦ (div_le_iff₀ hc_pos).mpr (by linarith [hleft j])
  have hmul := (div_le_iff₀ hc_pos).mp hdiv
  dsimp only [c] at hmul
  linarith

/-- Set-indexed pointwise infimum of a nonempty set of error functions on $I$ is an error function
on $I$. -/
theorem isErrorFun_sInf {I : Set ℝ} {S : Set (ℝ → ℝ)} (hne : S.Nonempty)
    (hS : ∀ Φ ∈ S, IsErrorFun I Φ) :
    IsErrorFun I (fun t ↦ sInf ((fun Φ : ℝ → ℝ ↦ Φ t) '' S)) := by
  have hsub : Nonempty S := hne.to_subtype
  have hEq : (fun t ↦ sInf ((fun Φ : ℝ → ℝ ↦ Φ t) '' S)) = fun t ↦ ⨅ Φ : S, Φ.1 t := by
    ext t; rw [Set.image_eq_range]; rfl
  rw [hEq]
  exact isErrorFun_iInf fun Φ ↦ hS Φ.1 Φ.2

/-- Set-indexed pointwise infimum of a nonempty subset of `IsZeroErrorFun I` belongs to
`IsZeroErrorFun I`. -/
theorem isZeroErrorFun_sInf {I : Set ℝ} {S : Set (ℝ → ℝ)} (hne : S.Nonempty)
    (hS : ∀ Φ ∈ S, IsZeroErrorFun I Φ) :
    IsZeroErrorFun I (fun t ↦ sInf ((fun Φ : ℝ → ℝ ↦ Φ t) '' S)) := by
  have hsub : Nonempty S := hne.to_subtype
  have hEq : (fun t ↦ sInf ((fun Φ : ℝ → ℝ ↦ Φ t) '' S)) = fun t ↦ ⨅ Φ : S, Φ.1 t := by
    ext t; rw [Set.image_eq_range]; rfl
  rw [hEq]
  exact isZeroErrorFun_iInf fun Φ ↦ hS Φ.1 Φ.2

/-- Set-indexed pointwise chain infimum closure of `HasPropertyGamma` for error functions on $I$. -/
theorem hasPropertyGamma_sInf_of_chain {I : Set ℝ} {S : Set (ℝ → ℝ)} (hne : S.Nonempty)
    (hS : ∀ Φ ∈ S, IsErrorFun I Φ) (hΓ : ∀ Φ ∈ S, HasPropertyGamma Φ I)
    (hchain : ∀ Φ ∈ S, ∀ Ψ ∈ S,
      (∀ t ∈ errorDom I, Φ t ≤ Ψ t) ∨ (∀ t ∈ errorDom I, Ψ t ≤ Φ t)) :
    HasPropertyGamma (fun t ↦ sInf ((fun Φ : ℝ → ℝ ↦ Φ t) '' S)) I := by
  have hsub : Nonempty S := hne.to_subtype
  have hEq : (fun t ↦ sInf ((fun Φ : ℝ → ℝ ↦ Φ t) '' S)) = fun t ↦ ⨅ Φ : S, Φ.1 t := by
    ext t; rw [Set.image_eq_range]; rfl
  rw [hEq]
  exact hasPropertyGamma_iInf_of_chain (fun Φ ↦ hS Φ.1 Φ.2) (fun Φ ↦ hΓ Φ.1 Φ.2)
    (fun Φ Ψ ↦ hchain Φ.1 Φ.2 Ψ.1 Ψ.2)

private lemma bddAbove_shift_nat {u : ℕ → ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u) (n : ℕ) :
    BddAbove (Set.range (fun k : ℕ ↦ u (n + k))) := by
  obtain ⟨M, hM⟩ := hbdd.eventually_le
  rw [Filter.eventually_atTop] at hM
  obtain ⟨N, hN⟩ := hM
  refine ⟨max M ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun k ↦ u (n + k))), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ N
  · exact le_trans (Finset.le_sup' (fun j ↦ u (n + j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (le_max_right _ _)
  · exact (hN (n + k) (by omega)).trans (le_max_left _ _)

private lemma limsup_eq_iInf_iSup_of_nonneg {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u) :
    Filter.limsup u Filter.atTop = ⨅ n : ℕ, ⨆ k : ℕ, u (n + k) := by
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u := by
    refine ⟨0, fun a ha ↦ ?_⟩
    rw [Filter.eventually_map, Filter.eventually_atTop] at ha
    obtain ⟨N, hN⟩ := ha
    exact (h0 N).trans (hN N le_rfl)
  have hev : ∀ n : ℕ, ∀ᶠ m in Filter.atTop, u m ≤ ⨆ k : ℕ, u (n + k) := by
    intro n
    rw [Filter.eventually_atTop]
    refine ⟨n, fun m hm ↦ ?_⟩
    have hm_eq : n + (m - n) = m := Nat.add_sub_of_le hm
    simpa [hm_eq] using le_ciSup (bddAbove_shift_nat hbdd n) (m - n)
  have hbdd_inf : BddBelow (Set.range (fun n : ℕ ↦ ⨆ k : ℕ, u (n + k))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (h0 n).trans (by simpa using le_ciSup (bddAbove_shift_nat hbdd n) 0)
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun n ↦ Filter.limsup_le_of_le hcobdd (hev n)
  · refine Filter.le_limsup_of_le hbdd fun b hb ↦ ?_
    rw [Filter.eventually_atTop] at hb
    obtain ⟨N, hN⟩ := hb
    exact (ciInf_le hbdd_inf N).trans (ciSup_le fun k ↦ hN (N + k) (Nat.le_add_right N k))

/-- The pointwise `Filter.limsup` of a sequence of error functions on $I$ is an error function on
$I$. -/
theorem isErrorFun_limsup {I : Set ℝ} {Φ : ℕ → ℝ → ℝ} (hΦ : ∀ n, IsErrorFun I (Φ n)) :
    IsErrorFun I (fun t ↦ Filter.limsup (fun n ↦ Φ n t) Filter.atTop) := by
  rw [isErrorFun_iff]
  intro t ht
  rw [Filter.limsup_eq]
  let S : Set ℝ := {a : ℝ | ∀ᶠ n in Filter.atTop, Φ n t ≤ a}
  change 0 ≤ sInf S
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sInf_empty]
  · refine le_csInf hS fun a ha ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ha
    exact (isErrorFun_iff.mp (hΦ N) t ht).trans (hN N le_rfl)

/-- The pointwise `Filter.limsup` of a sequence in `IsZeroErrorFun I` belongs to
`IsZeroErrorFun I`. -/
theorem isZeroErrorFun_limsup {I : Set ℝ} {Φ : ℕ → ℝ → ℝ} (hΦ : ∀ n, IsZeroErrorFun I (Φ n)) :
    IsZeroErrorFun I (fun t ↦ Filter.limsup (fun n ↦ Φ n t) Filter.atTop) := by
  rw [isZeroErrorFun_iff]
  refine ⟨isErrorFun_limsup (fun n ↦ (hΦ n).isErrorFun), ?_⟩
  simp only [(hΦ _).map_zero, Filter.limsup_const]

/-- The pointwise `Filter.limsup` of a sequence of error functions on $I$ with property $\Gamma$,
assumed pointwise bounded above on `errorDom I`, possesses property $\Gamma$ on $I$. -/
theorem hasPropertyGamma_limsup {I : Set ℝ} {Φ : ℕ → ℝ → ℝ} (hΦ : ∀ n, IsErrorFun I (Φ n))
    (hΓ : ∀ n, HasPropertyGamma (Φ n) I)
    (hbdd : ∀ t ∈ errorDom I, Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ Φ n t)) :
    HasPropertyGamma (fun t ↦ Filter.limsup (fun n ↦ Φ n t) Filter.atTop) I := by
  let g : ℕ → ℝ → ℝ := fun n t ↦ ⨆ k : ℕ, Φ (n + k) t
  have hg_err : ∀ n : ℕ, IsErrorFun I (g n) :=
    fun n ↦ isErrorFun_iSup (fun k ↦ hΦ (n + k))
  have hg_gamma : ∀ n : ℕ, HasPropertyGamma (g n) I := fun n ↦
    hasPropertyGamma_iSup (fun k ↦ hΓ (n + k))
      (fun t ht ↦ bddAbove_shift_nat (hbdd t ht) n)
  have hg_anti : ∀ {m n : ℕ}, m ≤ n → ∀ t ∈ errorDom I, g n t ≤ g m t := by
    intro m n hmn t ht
    refine ciSup_le fun k ↦ ?_
    have hidx : m + (n - m + k) = n + k := by omega
    simpa [g, hidx] using le_ciSup (bddAbove_shift_nat (hbdd t ht) m) (n - m + k)
  have hg_chain : ∀ m n : ℕ,
      (∀ t ∈ errorDom I, g m t ≤ g n t) ∨ (∀ t ∈ errorDom I, g n t ≤ g m t) := by
    intro m n
    rcases le_total m n with hmn | hnm
    · exact Or.inr (hg_anti hmn)
    · exact Or.inl (hg_anti hnm)
  have hinf := hasPropertyGamma_iInf_of_chain hg_err hg_gamma hg_chain
  refine hinf.congr fun t ht ↦ ?_
  exact (limsup_eq_iInf_iSup_of_nonneg (fun n ↦ isErrorFun_iff.mp (hΦ n) t ht) (hbdd t ht)).symm

/-! ### Iterative construction and vanishing of the $\Gamma$-envelope -/

/-- For $\Phi \in \mathscr{E}_0(I)$ and $u \in \mathrm{errorDom}(I)$, the iterate sequence
$n \mapsto \mathrm{gammaIter}\; \Phi\; I\; n\; u$ is antitone (pointwise decreasing). -/
theorem gammaIter_antitone_of_isZeroErrorFun {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ)
    {u : ℝ} (hu : u ∈ errorDom I) :
    Antitone (fun n ↦ gammaIter Φ I n u) :=
  antitone_nat_of_succ_le fun n ↦ gammaIter_succ_le hΦ n hu

private lemma le_gammaIter_of_hasPropertyGamma {I : Set ℝ} {Φ Ψ : ℝ → ℝ}
    (hΦ : IsZeroErrorFun I Φ) (hΨ_gamma : HasPropertyGamma Ψ I)
    (hΨΦ : ∀ t ∈ errorDom I, Ψ t ≤ Φ t) (n : ℕ) {u : ℝ} (hu : u ∈ errorDom I) :
    Ψ u ≤ gammaIter Φ I n u := by
  induction n generalizing u with
  | zero =>
    simpa only [gammaIter_zero] using hΨΦ u hu
  | succ k ih =>
    rw [gammaIter_succ]
    rcases eq_or_lt_of_le (mem_errorDom_iff.mp hu).1 with rfl | hu₀
    · rw [gammaTransform_zero]
      exact (hΨΦ 0 hu).trans_eq hΦ.map_zero
    · have hu_int : u ∈ interiorErrorDom I :=
        mem_interiorErrorDom_iff_pos_and_mem_errorDom.mpr ⟨hu₀, hu⟩
      refine le_gammaTransform (gammaIter Φ I k) hu_int fun x hx y hy hy₀ hsum ↦ ?_
      have hcoef : 0 ≤ (2 * x + y) / y :=
        div_nonneg (by linarith [(mem_errorDom_iff.mp hx).1]) hy₀.le
      calc
        Ψ u = Ψ (x + y) := by rw [hsum]
        _ ≤ Ψ x + ((2 * x + y) / y) * Ψ y :=
          hasPropertyGamma_iff.mp hΨ_gamma x hx y hy hy₀ (hsum ▸ hu)
        _ ≤ gammaIter Φ I k x + ((2 * x + y) / y) * gammaIter Φ I k y :=
          add_le_add (ih hx) (mul_le_mul_of_nonneg_left (ih hy) hcoef)

/-- For $\Phi \in \mathscr{E}_0(I)$ and $u \in \mathrm{errorDom}(I)$, the pointwise infimum of the
$\gamma$-transform iterates `gammaIter Φ I n u` equals `gammaEnvelope Φ I u`. -/
theorem iInf_gammaIter_eq_gammaEnvelope {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ)
    {u : ℝ} (hu : u ∈ errorDom I) :
    (⨅ n : ℕ, gammaIter Φ I n u) = gammaEnvelope Φ I u := by
  let Φ_inf : ℝ → ℝ := fun t ↦ ⨅ n : ℕ, gammaIter Φ I n t
  have hbdd : ∀ t ∈ errorDom I, BddBelow (Set.range (fun n ↦ gammaIter Φ I n t)) := by
    intro t ht
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact isErrorFun_iff.mp (isZeroErrorFun_gammaIter hΦ n).isErrorFun t ht
  have htend : ∀ t ∈ errorDom I,
      Filter.Tendsto (fun n ↦ gammaIter Φ I n t) Filter.atTop (𝓝 (Φ_inf t)) :=
    fun t ht ↦ tendsto_atTop_ciInf (gammaIter_antitone_of_isZeroErrorFun hΦ ht) (hbdd t ht)
  have hinf_err : IsErrorFun I Φ_inf :=
    isErrorFun_iInf (fun n ↦ (isZeroErrorFun_gammaIter hΦ n).isErrorFun)
  have hinf_le_Φ : ∀ t ∈ errorDom I, Φ_inf t ≤ Φ t :=
    fun t ht ↦ (ciInf_le (hbdd t ht) 0).trans_eq (by simp)
  have hinf_gamma : HasPropertyGamma Φ_inf I := by
    rw [hasPropertyGamma_iff]
    intro x hx y hy hy₀ hxy
    have hstep : ∀ n : ℕ, gammaIter Φ I (n + 1) (x + y) ≤
        gammaIter Φ I n x + ((2 * x + y) / y) * gammaIter Φ I n y := fun n ↦ by
      rw [gammaIter_succ]
      exact gammaTransform_le_add (isZeroErrorFun_gammaIter hΦ n).isErrorFun hx hy hy₀ hxy
    have hlhs : Filter.Tendsto (fun n ↦ gammaIter Φ I (n + 1) (x + y)) Filter.atTop
        (𝓝 (Φ_inf (x + y))) :=
      (htend (x + y) hxy).comp (Filter.tendsto_add_atTop_nat 1)
    have hrhs : Filter.Tendsto
        (fun n ↦ gammaIter Φ I n x + ((2 * x + y) / y) * gammaIter Φ I n y)
        Filter.atTop (𝓝 (Φ_inf x + ((2 * x + y) / y) * Φ_inf y)) :=
      (htend x hx).add ((htend y hy).const_mul ((2 * x + y) / y))
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hstep)
  refine le_antisymm (le_gammaEnvelope hinf_err hinf_gamma hinf_le_Φ hu) ?_
  exact le_ciInf fun n ↦ le_gammaIter_of_hasPropertyGamma hΦ
    (hasPropertyGamma_gammaEnvelope hΦ.isErrorFun) (fun _ ht ↦ gammaEnvelope_le hΦ.isErrorFun ht)
    n hu

/-- For $\Phi \in \mathscr{E}_0(I)$ and $u \in \mathrm{errorDom}(I)$, the iterate sequence
`gammaIter Φ I n u` converges to `gammaEnvelope Φ I u` as $n \to \infty$. -/
theorem tendsto_gammaIter_gammaEnvelope {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ)
    {u : ℝ} (hu : u ∈ errorDom I) :
    Filter.Tendsto (fun n ↦ gammaIter Φ I n u) Filter.atTop (𝓝 (gammaEnvelope Φ I u)) := by
  have hbdd : BddBelow (Set.range (fun n ↦ gammaIter Φ I n u)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact isErrorFun_iff.mp (isZeroErrorFun_gammaIter hΦ n).isErrorFun u hu
  rw [← iInf_gammaIter_eq_gammaEnvelope hΦ hu]
  exact tendsto_atTop_ciInf (gammaIter_antitone_of_isZeroErrorFun hΦ hu) hbdd

private lemma one_add_sum_two_mul_succ_eq_sq (n : ℕ) :
    (1 : ℝ) + ∑ i : Fin n, (2 * ((i.val : ℝ) + 1) + 1) = ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [← add_assoc, ih]
    ring

/-- If $\Phi \in \mathscr{E}(I)$ satisfies $\lim_{t \to 0^+} \Phi(t) / t^2 = 0$, then
`gammaEnvelope Φ I u = 0` for every $u \in \mathrm{interiorErrorDom}(I)$. -/
theorem gammaEnvelope_eq_zero_of_tendsto_div_sq {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ)
    (hlim : Filter.Tendsto (fun t ↦ Φ t / t ^ 2) (𝓝[>] 0) (𝓝 0))
    {u : ℝ} (hu : u ∈ interiorErrorDom I) :
    gammaEnvelope Φ I u = 0 := by
  obtain ⟨hu₀, hu_err⟩ := mem_interiorErrorDom_iff_pos_and_mem_errorDom.mp hu
  refine le_antisymm ?_ (isErrorFun_iff.mp (isErrorFun_gammaEnvelope hΦ) u hu_err)
  have hbound : ∀ n : ℕ, gammaEnvelope Φ I u ≤
      u ^ 2 * (Φ (u / ((n : ℝ) + 1)) / (u / ((n : ℝ) + 1)) ^ 2) := by
    intro n
    have hm_pos : 0 < (n : ℝ) + 1 := by positivity
    let δ : ℝ := u / ((n : ℝ) + 1)
    have hδ_pos : 0 < δ := div_pos hu₀ hm_pos
    have hδ_err : δ ∈ errorDom I :=
      mem_errorDom_of_le hδ_pos.le
        (div_le_self hu₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])) hu_err
    let v : Fin (n + 1) → ℝ := fun _ ↦ δ
    have hv_sum : ∑ i : Fin (n + 1), v i = u := by
      simp only [v, δ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      exact mul_div_cancel₀ u hm_pos.ne'
    have hsum_le := (hasPropertyGamma_gammaEnvelope hΦ).sum_le (u := v)
      hδ_pos.le (fun _ ↦ hδ_pos) (hv_sum ▸ hu_err)
    have hterm : ∀ i : Fin n,
        (2 * (∑ j ∈ Finset.Iio i.succ, v j) + v i.succ) / v i.succ =
          2 * ((i.val : ℝ) + 1) + 1 := by
      intro i
      simp only [v, Finset.sum_const, Fin.card_Iio, Fin.val_succ, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      field_simp [hδ_pos.ne']
    have hrhs_eq : gammaEnvelope Φ I δ +
        (∑ i : Fin n,
          ((2 * (∑ j ∈ Finset.Iio i.succ, v j) + v i.succ) / v i.succ) *
            gammaEnvelope Φ I δ) =
          ((n : ℝ) + 1) ^ 2 * gammaEnvelope Φ I δ := by
      calc
        gammaEnvelope Φ I δ + ∑ i : Fin n,
            ((2 * (∑ j ∈ Finset.Iio i.succ, v j) + v i.succ) / v i.succ) *
              gammaEnvelope Φ I δ
          = (1 + ∑ i : Fin n, (2 * ((i.val : ℝ) + 1) + 1)) * gammaEnvelope Φ I δ := by
              rw [← Finset.sum_mul, one_add_mul]
              exact congrArg (gammaEnvelope Φ I δ + · * gammaEnvelope Φ I δ)
                (Finset.sum_congr rfl fun i _ ↦ hterm i)
        _ = ((n : ℝ) + 1) ^ 2 * gammaEnvelope Φ I δ := by
              rw [one_add_sum_two_mul_succ_eq_sq]
    rw [hv_sum] at hsum_le
    dsimp only [v] at hsum_le
    rw [hrhs_eq] at hsum_le
    calc
      gammaEnvelope Φ I u ≤ ((n : ℝ) + 1) ^ 2 * gammaEnvelope Φ I δ := hsum_le
      _ ≤ ((n : ℝ) + 1) ^ 2 * Φ δ :=
        mul_le_mul_of_nonneg_left (gammaEnvelope_le hΦ hδ_err) (sq_nonneg _)
      _ = u ^ 2 * (Φ δ / δ ^ 2) := by
        dsimp only [δ]
        field_simp [hu₀.ne', hm_pos.ne']
  have htend_δ : Filter.Tendsto (fun n : ℕ ↦ u / ((n : ℝ) + 1)) Filter.atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      Filter.Eventually.of_forall fun n ↦ div_pos hu₀ (by positivity)⟩
    simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := u)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_rhs : Filter.Tendsto
      (fun n : ℕ ↦ u ^ 2 * (Φ (u / ((n : ℝ) + 1)) / (u / ((n : ℝ) + 1)) ^ 2))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hlim.comp htend_δ).const_mul (u ^ 2)
  exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hbound)

/-- If $\Phi \in \mathscr{E}_0(I)$ satisfies $\lim_{t \to 0^+} \Phi(t) / t^2 = 0$, then
`gammaEnvelope Φ I` vanishes identically on $\mathbb{R}$. -/
theorem gammaEnvelope_eq_zero_of_isZeroErrorFun_of_tendsto_div_sq {I : Set ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsZeroErrorFun I Φ)
    (hlim : Filter.Tendsto (fun t ↦ Φ t / t ^ 2) (𝓝[>] 0) (𝓝 0)) (u : ℝ) :
    gammaEnvelope Φ I u = 0 := by
  by_cases hu : u ∈ errorDom I
  · rcases eq_or_lt_of_le (mem_errorDom_iff.mp hu).1 with rfl | hu₀
    · exact (isZeroErrorFun_gammaEnvelope hΦ).map_zero
    · exact gammaEnvelope_eq_zero_of_tendsto_div_sq hΦ.isErrorFun hlim
        (mem_interiorErrorDom_iff_pos_and_mem_errorDom.mpr ⟨hu₀, hu⟩)
  · exact gammaEnvelope_of_notMem_errorDom Φ hu

/-- For $p \le 2$, the $\Gamma$-envelope of `powerErrorFun p` agrees with `powerErrorFun p` on
`errorDom I`. -/
theorem gammaEnvelope_powerErrorFun_of_le {I : Set ℝ} {p : ℝ} (hp : p ≤ 2) {u : ℝ}
    (hu : u ∈ errorDom I) :
    gammaEnvelope (powerErrorFun p) I u = powerErrorFun p u :=
  gammaEnvelope_eq_self_of_hasPropertyGamma (isErrorFun_powerErrorFun I p)
    (hasPropertyGamma_powerErrorFun_of_le hp) hu

/-- For $p > 2$, the $\Gamma$-envelope of `powerErrorFun p` vanishes identically on
$\mathbb{R}$. -/
theorem gammaEnvelope_powerErrorFun_of_two_lt {I : Set ℝ} {p : ℝ} (hp : 2 < p) (u : ℝ) :
    gammaEnvelope (powerErrorFun p) I u = 0 := by
  refine gammaEnvelope_eq_zero_of_isZeroErrorFun_of_tendsto_div_sq
    (isZeroErrorFun_powerErrorFun I p) ?_ u
  have hq : 0 < p - 2 := sub_pos.mpr hp
  have hcont : Filter.Tendsto (fun t : ℝ ↦ t ^ (p - 2)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨ε ^ (p - 2)⁻¹, Real.rpow_pos_of_pos hε _, ?_⟩
    intro t ht_dist ht_mem
    have ht₀ : 0 < t := Set.mem_Ioi.mp ht_mem
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀] at ht_dist
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos ht₀ _)]
    calc
      t ^ (p - 2) < (ε ^ (p - 2)⁻¹) ^ (p - 2) := Real.rpow_lt_rpow ht₀.le ht_dist hq
      _ = ε := by rw [← Real.rpow_mul hε.le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := Set.mem_Ioi.mp ht
  rw [powerErrorFun_of_pos p ht₀, Real.rpow_sub ht₀ p 2, Real.rpow_two]

/-- Classification of the $\Gamma$-envelope of `powerErrorFun p` on `errorDom I`: it equals
`powerErrorFun p u` when $p \le 2$ and $0$ when $p > 2$. -/
theorem gammaEnvelope_powerErrorFun_eq_ite {I : Set ℝ} {p : ℝ} {u : ℝ} (hu : u ∈ errorDom I) :
    gammaEnvelope (powerErrorFun p) I u = if p ≤ 2 then powerErrorFun p u else 0 := by
  split_ifs with hp
  · exact gammaEnvelope_powerErrorFun_of_le hp hu
  · exact gammaEnvelope_powerErrorFun_of_two_lt (lt_of_not_ge hp) u

/-! ### Invariance under $\Phi \mapsto \Phi^\Gamma$ and superquadratic rigidity -/

private lemma gammaTransform_convex_step {I : Set ℝ} {Φ f : ℝ → ℝ} (hI : IsOpen I)
    (hconv : Convex ℝ I) (hf : IsPhiConvexOn Φ I f) {x y t : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x < y) (ht₀ : 0 < t) (ht₁ : t < 1) :
    f (t * x + (1 - t) * y) ≤
      t * f x + (1 - t) * f y +
        t * gammaTransform Φ I ((1 - t) * |x - y|) +
        (1 - t) * gammaTransform Φ I (t * |x - y|) := by
  let u : ℝ := t * x + (1 - t) * y
  have ht₁_pos : 0 < 1 - t := sub_pos.mpr ht₁
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy
  have hu_mem : u ∈ I := hconv hx hy ht₀.le ht₁_pos.le (add_sub_cancel _ _)
  have hux_eq : u - x = (1 - t) * (y - x) := by dsimp only [u]; ring
  have hyu_eq : y - u = t * (y - x) := by dsimp only [u]; ring
  have hux_pos : 0 < u - x := hux_eq ▸ mul_pos ht₁_pos hyx_pos
  have hyu_pos : 0 < y - u := hyu_eq ▸ mul_pos ht₀ hyx_pos
  have habs : |x - y| = y - x := by rw [abs_sub_comm, abs_of_pos hyx_pos]
  have hux_int : u - x ∈ interiorErrorDom I :=
    sub_mem_interiorErrorDom_of_lt hI hx hu_mem (sub_pos.mp hux_pos)
  have hyu_int : y - u ∈ interiorErrorDom I :=
    sub_mem_interiorErrorDom_of_lt hI hu_mem hy (sub_pos.mp hyu_pos)
  rw [habs, ← hux_eq, ← hyu_eq]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨a₁, ha₁, b₁, _, hb₁_pos, hab₁, hbound₁⟩ :=
    exists_lt_gammaTransform_add_of_pos (Φ := Φ) hux_int hε
  obtain ⟨a₂, ha₂, b₂, _, hb₂_pos, hab₂, hbound₂⟩ :=
    exists_lt_gammaTransform_add_of_pos (Φ := Φ) hyu_int hε
  let v : ℝ := x + a₁
  let w : ℝ := y - a₂
  have ha₁₀ : 0 ≤ a₁ := (mem_errorDom_iff.mp ha₁).1
  have ha₂₀ : 0 ≤ a₂ := (mem_errorDom_iff.mp ha₂).1
  have hvx : v - x = a₁ := by dsimp only [v]; ring
  have huv : u - v = b₁ := by dsimp only [v]; linarith
  have hyw : y - w = a₂ := by dsimp only [w]; ring
  have hwu : w - u = b₂ := by dsimp only [w]; linarith
  have hwv_pos : 0 < w - v := by linarith
  have hv_mem : v ∈ I := by
    have hcomb : (b₁ / (u - x)) * x + (a₁ / (u - x)) * u = v := by
      dsimp only [v]
      rw [← hab₁, show u = x + a₁ + b₁ by linarith]
      field_simp [(hab₁.symm ▸ hux_pos).ne']
      ring
    exact hcomb ▸ hconv hx hu_mem (div_nonneg hb₁_pos.le hux_pos.le)
      (div_nonneg ha₁₀ hux_pos.le) (by field_simp [hux_pos.ne']; linarith)
  have hw_mem : w ∈ I := by
    have hcomb : (a₂ / (y - u)) * u + (b₂ / (y - u)) * y = w := by
      dsimp only [w]
      rw [← hab₂, show u = y - a₂ - b₂ by linarith]
      field_simp [(hab₂.symm ▸ hyu_pos).ne']
      ring
    exact hcomb ▸ hconv hu_mem hy (div_nonneg ha₂₀ hyu_pos.le)
      (div_nonneg hb₂_pos.le hyu_pos.le) (by field_simp [hyu_pos.ne']; linarith)
  have hI₁ : (w - v) * f u ≤ (w - u) * (f v + Φ b₁) + (u - v) * (f w + Φ b₂) := by
    let α : ℝ := (w - u) / (w - v)
    have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (hwu ▸ hb₂_pos.le) hwv_pos.le, (div_le_one hwv_pos).mpr (by linarith)⟩
    have h := isPhiConvexOn_iff.mp hf v hv_mem w hw_mem α hα
    have hpt : α * v + (1 - α) * w = u := by dsimp only [α]; field_simp [hwv_pos.ne']; ring
    have hd₁ : (1 - α) * |v - w| = b₁ := by
      rw [abs_sub_comm, abs_of_pos hwv_pos]
      dsimp only [α]; field_simp [hwv_pos.ne']; linarith
    have hd₂ : α * |v - w| = b₂ := by
      rw [abs_sub_comm, abs_of_pos hwv_pos]
      dsimp only [α]; field_simp [hwv_pos.ne']; linarith
    rw [hpt, hd₁, hd₂] at h
    have hmul := mul_le_mul_of_nonneg_left h hwv_pos.le
    have hrhs : (w - v) * (α * f v + (1 - α) * f w + α * Φ b₁ + (1 - α) * Φ b₂) =
        (w - u) * (f v + Φ b₁) + (u - v) * (f w + Φ b₂) := by
      dsimp only [α]; field_simp [hwv_pos.ne']; ring
    linarith
  have hI₂ : (u - x) * f v ≤ (u - v) * (f x + Φ a₁) + (v - x) * (f u + Φ b₁) := by
    let β : ℝ := (u - v) / (u - x)
    have hβ : β ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (huv ▸ hb₁_pos.le) hux_pos.le, (div_le_one hux_pos).mpr (by linarith)⟩
    have h := isPhiConvexOn_iff.mp hf x hx u hu_mem β hβ
    have hpt : β * x + (1 - β) * u = v := by dsimp only [β]; field_simp [hux_pos.ne']; ring
    have hd₁ : (1 - β) * |x - u| = a₁ := by
      rw [abs_sub_comm, abs_of_pos hux_pos]
      dsimp only [β]; field_simp [hux_pos.ne']; linarith
    have hd₂ : β * |x - u| = b₁ := by
      rw [abs_sub_comm, abs_of_pos hux_pos]
      dsimp only [β]; field_simp [hux_pos.ne']; linarith
    rw [hpt, hd₁, hd₂] at h
    have hmul := mul_le_mul_of_nonneg_left h hux_pos.le
    have hrhs : (u - x) * (β * f x + (1 - β) * f u + β * Φ a₁ + (1 - β) * Φ b₁) =
        (u - v) * (f x + Φ a₁) + (v - x) * (f u + Φ b₁) := by
      dsimp only [β]; field_simp [hux_pos.ne']; ring
    linarith
  have hI₃ : (y - u) * f w ≤ (y - w) * (f u + Φ b₂) + (w - u) * (f y + Φ a₂) := by
    let γ : ℝ := (y - w) / (y - u)
    have hγ : γ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (hyw ▸ ha₂₀) hyu_pos.le, (div_le_one hyu_pos).mpr (by linarith)⟩
    have h := isPhiConvexOn_iff.mp hf u hu_mem y hy γ hγ
    have hpt : γ * u + (1 - γ) * y = w := by dsimp only [γ]; field_simp [hyu_pos.ne']; ring
    have hd₁ : (1 - γ) * |u - y| = b₂ := by
      rw [abs_sub_comm, abs_of_pos hyu_pos]
      dsimp only [γ]; field_simp [hyu_pos.ne']; linarith
    have hd₂ : γ * |u - y| = a₂ := by
      rw [abs_sub_comm, abs_of_pos hyu_pos]
      dsimp only [γ]; field_simp [hyu_pos.ne']; linarith
    rw [hpt, hd₁, hd₂] at h
    have hmul := mul_le_mul_of_nonneg_left h hyu_pos.le
    have hrhs : (y - u) * (γ * f u + (1 - γ) * f y + γ * Φ b₂ + (1 - γ) * Φ a₂) =
        (y - w) * (f u + Φ b₂) + (w - u) * (f y + Φ a₂) := by
      dsimp only [γ]; field_simp [hyu_pos.ne']; ring
    linarith
  have hm₁ := mul_le_mul_of_nonneg_left hI₁ (mul_pos hux_pos hyu_pos).le
  have hm₂ := mul_le_mul_of_nonneg_left hI₂ (mul_pos (hwu ▸ hb₂_pos) hyu_pos).le
  have hm₃ := mul_le_mul_of_nonneg_left hI₃ (mul_pos (huv ▸ hb₁_pos) hux_pos).le
  have hpoly : (b₂ * b₁ * (y - x)) * f u ≤
      (b₂ * b₁) * ((y - u) * (f x + Φ a₁ + ((2 * a₁ + b₁) / b₁) * Φ b₁) +
        (u - x) * (f y + Φ a₂ + ((2 * a₂ + b₂) / b₂) * Φ b₂)) := by
    have hc₁ : b₁ * (((2 * a₁ + b₁) / b₁) * Φ b₁) = (2 * a₁ + b₁) * Φ b₁ := by
      field_simp [hb₁_pos.ne']
    have hc₂ : b₂ * (((2 * a₂ + b₂) / b₂) * Φ b₂) = (2 * a₂ + b₂) * Φ b₂ := by
      field_simp [hb₂_pos.ne']
    have hrew : (b₂ * b₁) * ((y - u) * (f x + Φ a₁ + ((2 * a₁ + b₁) / b₁) * Φ b₁) +
        (u - x) * (f y + Φ a₂ + ((2 * a₂ + b₂) / b₂) * Φ b₂)) =
      b₂ * (y - u) * (b₁ * (f x + Φ a₁) + (2 * a₁ + b₁) * Φ b₁) +
        b₁ * (u - x) * (b₂ * (f y + Φ a₂) + (2 * a₂ + b₂) * Φ b₂) := by
      linear_combination (b₂ * (y - u)) * hc₁ + (b₁ * (u - x)) * hc₂
    rw [hrew]
    have hwv_eq : w - v = b₁ + b₂ := by linarith
    have hux_ab : u - x = a₁ + b₁ := by linarith
    have hyu_ab : y - u = a₂ + b₂ := by linarith
    have hyx_ab : y - x = a₁ + b₁ + a₂ + b₂ := by linarith
    simp only [hvx, huv, hyw, hwu, hwv_eq, hux_ab, hyu_ab, hyx_ab] at hm₁ hm₂ hm₃ ⊢
    linarith
  have hdiv : f u ≤ t * (f x + Φ a₁ + ((2 * a₁ + b₁) / b₁) * Φ b₁) +
      (1 - t) * (f y + Φ a₂ + ((2 * a₂ + b₂) / b₂) * Φ b₂) := by
    have hK_pos : 0 < b₂ * b₁ * (y - x) := mul_pos (mul_pos hb₂_pos hb₁_pos) hyx_pos
    have hrhs_eq : (b₂ * b₁ * (y - x)) *
        (t * (f x + Φ a₁ + ((2 * a₁ + b₁) / b₁) * Φ b₁) +
          (1 - t) * (f y + Φ a₂ + ((2 * a₂ + b₂) / b₂) * Φ b₂)) =
        (b₂ * b₁) * ((y - u) * (f x + Φ a₁ + ((2 * a₁ + b₁) / b₁) * Φ b₁) +
          (u - x) * (f y + Φ a₂ + ((2 * a₂ + b₂) / b₂) * Φ b₂)) := by
      rw [hyu_eq, hux_eq]; ring
    exact le_of_mul_le_mul_left (hpoly.trans_eq hrhs_eq.symm) hK_pos
  have ht₁_mul := mul_le_mul_of_nonneg_left hbound₁.le ht₀.le
  have ht₂_mul := mul_le_mul_of_nonneg_left hbound₂.le ht₁_pos.le
  linarith

/-- On a convex open set $I \subseteq \mathbb{R}$, every $\Phi$-convex function on $I$ is also
$(\mathrm{gammaTransform}\; \Phi\; I)$-convex on $I$. -/
theorem isPhiConvexOn_gammaTransform {I : Set ℝ} {Φ f : ℝ → ℝ} (hI : IsOpen I)
    (hconv : Convex ℝ I) (hf : IsPhiConvexOn Φ I f) :
    IsPhiConvexOn (gammaTransform Φ I) I f := by
  rw [isPhiConvexOn_iff]
  intro x hx y hy t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht₀
  · simp [gammaTransform_zero]
  · rcases eq_or_lt_of_le ht.2 with ht₁ | ht₁
    · subst ht₁
      simp [gammaTransform_zero]
    · rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact gammaTransform_convex_step hI hconv hf hx hy hxy ht₀ ht₁
      · simp only [sub_self, abs_zero, mul_zero, gammaTransform_zero, add_zero]
        have hpt : t * x + (1 - t) * x = x := by ring
        have hrhs : t * f x + (1 - t) * f x = f x := by ring
        rw [hpt, hrhs]
      · have hsym := gammaTransform_convex_step hI hconv hf hy hx hyx
          (sub_pos.mpr ht₁) (sub_lt_self 1 ht₀)
        rw [sub_sub_cancel, abs_sub_comm y x,
          show (1 - t) * y + t * x = t * x + (1 - t) * y by ring] at hsym
        linarith

/-- On a convex open set $I \subseteq \mathbb{R}$, for any $\Phi \in \mathscr{E}_0(I)$, a function
$f$ is $\Phi$-convex on $I$ if and only if it is $(\mathrm{gammaEnvelope}\; \Phi\; I)$-convex on
$I$. -/
theorem isPhiConvexOn_iff_gammaEnvelope {I : Set ℝ} {Φ f : ℝ → ℝ} (hI : IsOpen I)
    (hconv : Convex ℝ I) (hΦ : IsZeroErrorFun I Φ) :
    IsPhiConvexOn Φ I f ↔ IsPhiConvexOn (gammaEnvelope Φ I) I f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.mono_error hI fun s hs ↦ gammaEnvelope_le hΦ.isErrorFun hs⟩
  have hiter : ∀ n : ℕ, IsPhiConvexOn (gammaIter Φ I n) I f := by
    intro n
    induction n with
    | zero => simpa only [gammaIter_zero] using hf
    | succ k ih =>
      rw [gammaIter_succ]
      exact isPhiConvexOn_gammaTransform hI hconv ih
  rw [isPhiConvexOn_iff]
  intro x hx y hy t ht
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hs₁ : (1 - t) * |x - y| ∈ errorDom I := mul_abs_sub_mem_errorDom hI hx hy ht'
  have hs₂ : t * |x - y| ∈ errorDom I := mul_abs_sub_mem_errorDom hI hx hy ht
  have htend : Filter.Tendsto
      (fun n ↦ t * f x + (1 - t) * f y +
        t * gammaIter Φ I n ((1 - t) * |x - y|) +
        (1 - t) * gammaIter Φ I n (t * |x - y|))
      Filter.atTop
      (𝓝 (t * f x + (1 - t) * f y +
        t * gammaEnvelope Φ I ((1 - t) * |x - y|) +
        (1 - t) * gammaEnvelope Φ I (t * |x - y|))) :=
    ((tendsto_const_nhds.add ((tendsto_gammaIter_gammaEnvelope hΦ hs₁).const_mul t)).add
      ((tendsto_gammaIter_gammaEnvelope hΦ hs₂).const_mul (1 - t)))
  exact ge_of_tendsto htend
    (Filter.Eventually.of_forall fun n ↦ isPhiConvexOn_iff.mp (hiter n) x hx y hy t ht)

/-- On a convex open set $I \subseteq \mathbb{R}$, for any $\Phi \in \mathscr{E}_0(I)$, a function
$f$ is $\Phi$-affine on $I$ if and only if it is $(\mathrm{gammaEnvelope}\; \Phi\; I)$-affine on
$I$. -/
theorem isPhiAffineOn_iff_gammaEnvelope {I : Set ℝ} {Φ f : ℝ → ℝ} (hI : IsOpen I)
    (hconv : Convex ℝ I) (hΦ : IsZeroErrorFun I Φ) :
    IsPhiAffineOn Φ I f ↔ IsPhiAffineOn (gammaEnvelope Φ I) I f := by
  rw [isPhiAffineOn_iff_isPhiConvexOn_and_neg, isPhiAffineOn_iff_isPhiConvexOn_and_neg,
    isPhiConvexOn_iff_gammaEnvelope hI hconv hΦ, isPhiConvexOn_iff_gammaEnvelope hI hconv hΦ]

/-- Set-equality form of `isPhiConvexOn_iff_gammaEnvelope`:
$\mathscr{C}_\Phi(I) = \mathscr{C}_{\Phi^\Gamma}(I)$ for $\Phi \in \mathscr{E}_0(I)$ on a convex
open set $I$. -/
theorem isPhiConvexOn_set_eq_gammaEnvelope {I : Set ℝ} {Φ : ℝ → ℝ} (hI : IsOpen I)
    (hconv : Convex ℝ I) (hΦ : IsZeroErrorFun I Φ) :
    {f : ℝ → ℝ | IsPhiConvexOn Φ I f} = {f : ℝ → ℝ | IsPhiConvexOn (gammaEnvelope Φ I) I f} := by
  ext f
  exact isPhiConvexOn_iff_gammaEnvelope hI hconv hΦ

/-- Set-equality form of `isPhiAffineOn_iff_gammaEnvelope`:
$\mathscr{A}_\Phi(I) = \mathscr{A}_{\Phi^\Gamma}(I)$ for $\Phi \in \mathscr{E}_0(I)$ on a convex
open set $I$. -/
theorem isPhiAffineOn_set_eq_gammaEnvelope {I : Set ℝ} {Φ : ℝ → ℝ} (hI : IsOpen I)
    (hconv : Convex ℝ I) (hΦ : IsZeroErrorFun I Φ) :
    {f : ℝ → ℝ | IsPhiAffineOn Φ I f} = {f : ℝ → ℝ | IsPhiAffineOn (gammaEnvelope Φ I) I f} := by
  ext f
  exact isPhiAffineOn_iff_gammaEnvelope hI hconv hΦ

/-- For $p > 2$ on a convex open set $I \subseteq \mathbb{R}$, `(powerErrorFun p)`-convexity
coincides with `0`-convexity (`IsPhiConvexOn 0 I f`). -/
theorem isPhiConvexOn_powerErrorFun_iff_zero {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    {p : ℝ} (hp : 2 < p) {f : ℝ → ℝ} :
    IsPhiConvexOn (powerErrorFun p) I f ↔ IsPhiConvexOn 0 I f := by
  rw [isPhiConvexOn_iff_gammaEnvelope hI hconv (isZeroErrorFun_powerErrorFun I p)]
  have hEq : gammaEnvelope (powerErrorFun p) I = 0 :=
    funext (gammaEnvelope_powerErrorFun_of_two_lt hp)
  rw [hEq]

/-- For $p > 2$ on a convex open set $I \subseteq \mathbb{R}$, a function is
`(powerErrorFun p)`-convex on $I$ if and only if it is classically convex on $I$
(`ConvexOn ℝ I f`). -/
theorem isPhiConvexOn_powerErrorFun_iff_convexOn {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    {p : ℝ} (hp : 2 < p) {f : ℝ → ℝ} :
    IsPhiConvexOn (powerErrorFun p) I f ↔ ConvexOn ℝ I f :=
  (isPhiConvexOn_powerErrorFun_iff_zero hI hconv hp).trans (isPhiConvexOn_zero_iff hconv)

/-- For $p > 2$ on a convex open set $I \subseteq \mathbb{R}$, `(powerErrorFun p)`-affinity
coincides with `0`-affinity (`IsPhiAffineOn 0 I f`). -/
theorem isPhiAffineOn_powerErrorFun_iff_zero {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    {p : ℝ} (hp : 2 < p) {f : ℝ → ℝ} :
    IsPhiAffineOn (powerErrorFun p) I f ↔ IsPhiAffineOn 0 I f := by
  rw [isPhiAffineOn_iff_gammaEnvelope hI hconv (isZeroErrorFun_powerErrorFun I p)]
  have hEq : gammaEnvelope (powerErrorFun p) I = 0 :=
    funext (gammaEnvelope_powerErrorFun_of_two_lt hp)
  rw [hEq]

/-- For $p > 2$ on a convex open set $I \subseteq \mathbb{R}$, a function is
`(powerErrorFun p)`-affine on $I$ if and only if it agrees on $I$ with an affine linear function
$x \mapsto ax + b$. -/
theorem isPhiAffineOn_powerErrorFun_iff_exists_affine {I : Set ℝ} (hI : IsOpen I)
    (hconv : Convex ℝ I) {p : ℝ} (hp : 2 < p) {f : ℝ → ℝ} :
    IsPhiAffineOn (powerErrorFun p) I f ↔ ∃ a b : ℝ, ∀ x ∈ I, f x = a * x + b :=
  (isPhiAffineOn_powerErrorFun_iff_zero hI hconv hp).trans
    (isPhiAffineOn_zero_iff_exists_affine hconv)

/-- Set-equality form of `isPhiConvexOn_powerErrorFun_iff_zero`:
$\mathscr{C}_{\Phi_p}(I) = \mathscr{C}_0(I)$ for $p > 2$ on a convex open set $I$. -/
theorem isPhiConvexOn_powerErrorFun_set_eq_zero {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    {p : ℝ} (hp : 2 < p) :
    {f : ℝ → ℝ | IsPhiConvexOn (powerErrorFun p) I f} = {f : ℝ → ℝ | IsPhiConvexOn 0 I f} := by
  ext f
  exact isPhiConvexOn_powerErrorFun_iff_zero hI hconv hp

/-- Set-equality form of `isPhiAffineOn_powerErrorFun_iff_zero`:
$\mathscr{A}_{\Phi_p}(I) = \mathscr{A}_0(I)$ for $p > 2$ on a convex open set $I$. -/
theorem isPhiAffineOn_powerErrorFun_set_eq_zero {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    {p : ℝ} (hp : 2 < p) :
    {f : ℝ → ℝ | IsPhiAffineOn (powerErrorFun p) I f} = {f : ℝ → ℝ | IsPhiAffineOn 0 I f} := by
  ext f
  exact isPhiAffineOn_powerErrorFun_iff_zero hI hconv hp

/-! ### Concrete non-degenerate benchmark witnesses on $(-1, 2)$ -/

/-- The power error function `powerErrorFun (3 / 2)` possesses property $\Gamma$ on $(-1, 2)$. -/
theorem hasPropertyGamma_powerErrorFun_three_halves :
    HasPropertyGamma (powerErrorFun (3 / 2 : ℝ)) (Set.Ioo (-1 : ℝ) 2) :=
  hasPropertyGamma_powerErrorFun_of_le (by norm_num)

/-- The power error function `powerErrorFun (3 / 2)` is not subadditive on
`errorDom (Set.Ioo (-1) 2)`, witnessing that property $\Gamma$ is strictly weaker than
subadditivity even below the critical exponent $p = 2$. -/
theorem not_subadditiveOn_powerErrorFun_three_halves :
    ¬ SubadditiveOn (powerErrorFun (3 / 2 : ℝ)) (errorDom (Set.Ioo (-1 : ℝ) 2)) := by
  intro hsub
  have h1 : (1 : ℝ) ∈ errorDom (Set.Ioo (-1 : ℝ) 2) := by
    rw [errorDom_Ioo]
    norm_num
  have h2 : (1 : ℝ) + 1 ∈ errorDom (Set.Ioo (-1 : ℝ) 2) := by
    rw [errorDom_Ioo]
    norm_num
  have hle := subadditiveOn_iff.mp hsub 1 h1 1 h1 h2
  rw [show (1 : ℝ) + 1 = 2 by norm_num,
    powerErrorFun_of_pos (3 / 2 : ℝ) zero_lt_two,
    powerErrorFun_of_pos (3 / 2 : ℝ) zero_lt_one, Real.one_rpow] at hle
  have hgt : (2 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_lt_rpow_left_iff one_lt_two).mpr (by norm_num : (1 : ℝ) < 3 / 2)
  linarith

/-- On $(-1, 2)$, the concave quadratic $x \mapsto -x^2$ is not `(powerErrorFun 3)`-convex,
illustrating superquadratic rigidity ($p = 3 > 2$) in contrast to its `(powerErrorFun 2)`-convexity.
-/
theorem not_isPhiConvexOn_neg_sq_powerErrorFun_three :
    ¬ IsPhiConvexOn (powerErrorFun 3) (Set.Ioo (-1 : ℝ) 2) (fun x ↦ -x ^ 2) := by
  rw [isPhiConvexOn_powerErrorFun_iff_convexOn isOpen_Ioo (convex_Ioo (-1 : ℝ) 2) (by norm_num)]
  intro hcvx
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := by norm_num
  have hmid := @hcvx.2 0 h0 1 h1 (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  norm_num [smul_eq_mul] at hmid

end Papers.arxiv_2012_12066

end
