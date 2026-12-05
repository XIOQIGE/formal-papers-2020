module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideto Nakashima, Piotr Graczyk, "Analysis
   on Lambert-Tsallis functions", arXiv:2011.06199 (v1), https://arxiv.org/abs/2011.06199. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06199.CoveringEngine
public import Papers.arxiv_2011_06199.OmegaKappaOne
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Complete Bijectivity, Cut-Set, and Two-to-One Analysis at Unit Deformation Parameter

Complete Section 4 and Remark 1.3 analysis for the unit deformation parameter $\kappa = 1$ across
all real values $\gamma \in \mathbb{R}$ for Hideto Nakashima and Piotr Graczyk, *Analysis on
Lambert-Tsallis functions* (`arXiv:2011.06199v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_06199.tsallisExp_one`, `Papers.arxiv_2011_06199.tsallisFun_one_eq`,
  `Papers.arxiv_2011_06199.tsallisFun_one_im_eq`, `Papers.arxiv_2011_06199.omegaDomain_one_eq`,
  `Papers.arxiv_2011_06199.mapsTo_omegaUpper_one`: rational and imaginary-part formulas for
  $f_{1,\gamma}(z) = z(1 + z)/(1 + \gamma z)$ and upper-half-plane mapping on
  $\Omega_{1,\gamma} \cap \mathbb{C}^+$ for all $\gamma \in \mathbb{R}$.
* `Papers.arxiv_2011_06199.cutSetS_one_eq_disc_nonpos`,
  `Papers.arxiv_2011_06199.isClosed_cutSetS_one`, `Papers.arxiv_2011_06199.cutSetS_one_of_neg`,
  `Papers.arxiv_2011_06199.cutSetS_one_zero`,
  `Papers.arxiv_2011_06199.cutSetS_one_of_pos_lt_one`,
  `Papers.arxiv_2011_06199.cutSetS_one_eq_singleton_one`,
  `Papers.arxiv_2011_06199.cutSetS_one_of_gt_one`,
  `Papers.arxiv_2011_06199.lemma_cutSetS_one_endpoint_counterexample`: exact real cut
  $\mathcal{S}$ across all regimes $\gamma < 0$, $\gamma = 0$, $0 < \gamma < 1$, $\gamma = 1$,
  and $\gamma > 1$.
* `Papers.arxiv_2011_06199.bijOn_omegaUpper_one_of_le_one`,
  `Papers.arxiv_2011_06199.bijOn_omegaDomain_one_of_le_one`,
  `Papers.arxiv_2011_06199.hasMainBranch_one_of_le_one`: global bijectivity on
  $\Omega_{1,\gamma} \cap \mathbb{C}^+$ and $\Omega_{1,\gamma}$, and existence of the main branch
  $W_{1,\gamma}$ for $\gamma \le 1$.
* `Papers.arxiv_2011_06199.not_hasMainBranch_one_of_gt_one`,
  `Papers.arxiv_2011_06199.two_to_one_omegaUpper_one_of_gt_one`,
  `Papers.arxiv_2011_06199.not_bijOn_omegaUpper_one_of_gt_one`,
  `Papers.arxiv_2011_06199.hasMainBranch_one_iff`: non-existence of the main branch and explicit
  two-to-one covering structure on $\Omega_{1,\gamma} \cap \mathbb{C}^+$ for $\gamma > 1$,
  concluding `HasMainBranch 1 γ ↔ γ ≤ 1`.

## Source correspondence

* Section 1.2, Theorem 1.2(ii) and Remark 1.3 (`Analysis_of_Lambert_Tsallis_functions.tex`,
  lines 302–323).
* Section 4.1, Lemma 4.3 (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 1800–1866).
* Section 4.2, Lemma 4.4 and cases (2)–(4) (`Analysis_of_Lambert_Tsallis_functions.tex`,
  lines 2030–2242).

## Formalization notes

* In `arXiv:2011.06199v1`, equation (5) (lines 281–284) defines
  $\mathcal{S} := \mathbb{R} \setminus f_{\kappa,\gamma}(\Omega_{\kappa,\gamma} \cap \mathbb{R})$
  where $\Omega_{\kappa,\gamma}$ is open and excludes the real critical roots $\alpha_1, \alpha_2$.
  Consequently, at $\kappa = 1$, the critical values $f_{1,\gamma}(\alpha_i)$ are omitted from
  $f_{1,\gamma}(\Omega_{1,\gamma} \cap \mathbb{R})$ and belong to $\mathcal{S}$, so $\mathcal{S}$
  is closed at its finite endpoints (`Icc` for $\gamma < 0$ and $0 < \gamma < 1$, and `Iic` for
  $\gamma = 0$) rather than open at those endpoints as printed in Lemma 4.3 (line 1809) and
  Lemma 4.4(2)–(3) (lines 2037 and 2040); see `lemma_cutSetS_one_endpoint_counterexample` for
  explicit witnesses at $\gamma = 0$, $\gamma = -1$, and $\gamma = 1/2$. Because Definition 1.1
  formulates the main-branch domain using the closure
  $\mathbb{C} \setminus \overline{\mathcal{S}}$, all main-branch statements in Theorem 1.2 are
  unaffected.
-/

public section

namespace Papers.arxiv_2011_06199

open Filter Function Set
open scoped Topology ComplexConjugate

/-! ### Part 1: Rational and Imaginary-Part Formulas at $\kappa = 1$ -/

private lemma div_im_eq_conj_im {a d : ℂ} (hd : d ≠ 0) :
    (a / d).im = (a * conj d).im / ‖d‖ ^ 2 := by
  have hconj : conj d ≠ 0 := star_ne_zero.mpr hd
  rw [← mul_div_mul_right a d hconj, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.div_ofReal_im]

/-- At $\kappa = 1$, the deformed exponential $\exp_1(z)$ equals $1 + z$ for every
$z \in \mathbb{C}$. -/
@[simp] theorem tsallisExp_one (z : ℂ) : tsallisExp (1 : WithTop ℝ) z = 1 + z := by
  change (1 + z / ((1 : ℝ) : ℂ)) ^ (((1 : ℝ) : ℂ)) = 1 + z; simp

/-- At $\kappa = 1$, the generalized Tsallis function simplifies to the rational map
$f_{1,\gamma}(z) = z(1 + z) / (1 + \gamma z)$. -/
theorem tsallisFun_one_eq (γ : ℝ) (z : ℂ) :
    tsallisFun (1 : WithTop ℝ) γ z = z * (1 + z) / (1 + (γ : ℂ) * z) := by
  rw [tsallisFun_def, tsallisExp_one, div_mul_eq_mul_div]

private lemma tsallisFun_one_ofReal_re (γ x : ℝ) :
    (tsallisFun (1 : WithTop ℝ) γ (x : ℂ)).re = x * (1 + x) / (1 + γ * x) := by
  have hcast : ((x : ℂ) * (1 + (x : ℂ)) / (1 + (γ : ℂ) * (x : ℂ))) =
      ((x * (1 + x) / (1 + γ * x) : ℝ) : ℂ) := by push_cast; rfl
  rw [tsallisFun_one_eq, hcast, Complex.ofReal_re]

/-- At $(\kappa, \gamma) = (1, 1)$, $f_{1,1}(z) = z$ on
$\mathcal{D}(f_{1,1}) = \{z \mid 1 + z \neq 0\}$. -/
theorem tsallisFun_one_one {z : ℂ} (hz : 1 + z ≠ 0) :
    tsallisFun (1 : WithTop ℝ) 1 z = z := by
  rw [tsallisFun_one_eq, Complex.ofReal_one, one_mul, mul_div_cancel_right₀ z hz]

/-- On $\mathcal{D}(f_{1,\gamma}) = \{z \mid 1 + \gamma z \neq 0\}$, the imaginary part of
$f_{1,\gamma}(z)$ factors as
$\mathrm{Im}\,z \cdot (1 + 2\,\mathrm{Re}\,z + \gamma (\mathrm{Re}\,z)^2 +
\gamma (\mathrm{Im}\,z)^2) / \|1 + \gamma z\|^2$. -/
theorem tsallisFun_one_im_eq {γ : ℝ} {z : ℂ} (hz : 1 + (γ : ℂ) * z ≠ 0) :
    (tsallisFun (1 : WithTop ℝ) γ z).im =
      z.im * (1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2) / ‖1 + (γ : ℂ) * z‖ ^ 2 := by
  rw [tsallisFun_one_eq, div_im_eq_conj_im hz]
  congr 1
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Uniform description of $\Omega_{1,\gamma}$ across all $\gamma \in \mathbb{R}$: the connected
component $\Omega_{1,\gamma}$ equals the full positivity locus `omegaPosSet 1 γ`. -/
theorem omegaDomain_one_eq (γ : ℝ) :
    omegaDomain (1 : WithTop ℝ) γ =
      {z ∈ domainF (1 : WithTop ℝ) γ | 0 < 1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2} := by
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · rw [omegaDomain_one_of_neg hneg]; ext z
    have hid : 1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2 =
        (-γ) * ((1 - γ) / γ ^ 2 - ((z.re + 1 / γ) ^ 2 + z.im ^ 2)) := by field_simp [hneg.ne]; ring
    simp only [Set.mem_ofPred_eq, hid]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ mul_pos (by linarith) (sub_pos.mpr h),
      fun h ↦ sub_pos.mp (pos_of_mul_pos_right h (by linarith))⟩
  · rw [omegaDomain_one_zero]; ext z; simp
  · rcases le_or_gt γ 1 with hle | hgt
    · rw [omegaDomain_one_of_pos_le_one hpos hle]; ext z
      have hid : 1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2 =
          γ * ((z.re + 1 / γ) ^ 2 + z.im ^ 2 - (1 - γ) / γ ^ 2) := by field_simp [hpos.ne']; ring
      simp only [Set.mem_ofPred_eq, hid]
      exact and_congr_right fun _ ↦ ⟨fun h ↦ mul_pos hpos (sub_pos.mpr h),
        fun h ↦ sub_pos.mp (pos_of_mul_pos_right h hpos.le)⟩
    · rw [omegaDomain_one_of_gt_one hgt]; ext z
      simp only [Set.mem_ofPred_eq, mem_domainF_iff_ne_pole (Or.inl rfl) hpos.ne']
      have hposF : 0 < 1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2 := by
        have : γ * (1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2) =
            (γ - 1) + (γ * z.re + 1) ^ 2 + γ ^ 2 * z.im ^ 2 := by ring
        nlinarith [sq_nonneg (γ * z.re + 1), sq_nonneg z.im, sq_nonneg γ]
      exact iff_self_and.mpr fun _ ↦ hposF

/-- For every $\gamma \in \mathbb{R}$, $f_{1,\gamma}$ maps the upper-half-plane slice
$\Omega_{1,\gamma} \cap \mathbb{C}^+$ into $\mathbb{C}^+$. -/
theorem mapsTo_omegaUpper_one (γ : ℝ) :
    Set.MapsTo (tsallisFun (1 : WithTop ℝ) γ) (omegaUpper (1 : WithTop ℝ) γ)
      {w : ℂ | 0 < w.im} := by
  rintro z ⟨hz_dom, hz_im⟩
  rw [omegaDomain_one_eq] at hz_dom
  obtain ⟨hzF, hz_pos⟩ := hz_dom
  rw [domainF_one] at hzF
  rw [Set.mem_ofPred_eq, tsallisFun_one_im_eq hzF]
  exact div_pos (mul_pos hz_im hz_pos) (sq_pos_of_pos (norm_pos_iff.mpr hzF))

private lemma mem_omegaUpper_one_of_im_pos {γ : ℝ} {z : ℂ} (hz : 1 + (γ : ℂ) * z ≠ 0)
    (hz_im : 0 < z.im) (hf_im : 0 < (tsallisFun (1 : WithTop ℝ) γ z).im) :
    z ∈ omegaUpper (1 : WithTop ℝ) γ := by
  rw [mem_omegaUpper_iff, omegaDomain_one_eq, domainF_one]
  refine ⟨⟨hz, ?_⟩, hz_im⟩
  rw [tsallisFun_one_im_eq hz] at hf_im
  have hnorm : 0 < ‖1 + (γ : ℂ) * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hnorm).mp hf_im) hz_im.le

/-! ### Part 2: Quadratic Fiber Algebra and Root Values -/

private lemma quadDisc_one (γ : ℝ) : quadDisc (1 : WithTop ℝ) γ = 4 * (1 - γ) := by
  change quadDisc ((1 : ℝ) : WithTop ℝ) γ = 4 * (1 - γ); rw [quadDisc_coe]; ring

private lemma quadPoly_one (γ : ℝ) (z : ℂ) :
    quadPoly (1 : WithTop ℝ) γ z = (γ : ℂ) * z ^ 2 + 2 * z + 1 := by
  change quadPoly ((1 : ℝ) : WithTop ℝ) γ z = (γ : ℂ) * z ^ 2 + 2 * z + 1
  rw [quadPoly_coe]; norm_num

private lemma tsallisFun_one_eq_iff_quad {γ : ℝ} (hγ1 : γ ≠ 1) {z w : ℂ} :
    1 + (γ : ℂ) * z ≠ 0 ∧ tsallisFun (1 : WithTop ℝ) γ z = w ↔
      z ^ 2 + (1 - (γ : ℂ) * w) * z - w = 0 := by
  constructor
  · rintro ⟨hz, hfw⟩
    rw [tsallisFun_one_eq, div_eq_iff hz] at hfw
    linear_combination hfw
  · intro hq
    have hz : 1 + (γ : ℂ) * z ≠ 0 := by
      intro h0
      have hzz : z * (1 + z) = 0 := by linear_combination hq + w * h0
      rcases mul_eq_zero.mp hzz with rfl | hz1
      · simp at h0
      · have hz_eq : z = -1 := by linear_combination hz1
        rw [hz_eq] at h0
        exact hγ1 (Complex.ofReal_injective (by linear_combination -h0 : (γ : ℂ) = 1))
    exact ⟨hz, by rw [tsallisFun_one_eq, div_eq_iff hz]; linear_combination hq⟩

private lemma tsallisFun_one_of_quadPoly_eq_zero {γ : ℝ} (hγ1 : γ ≠ 1) {z : ℂ}
    (hq : quadPoly (1 : WithTop ℝ) γ z = 0) :
    1 + (γ : ℂ) * z ≠ 0 ∧ tsallisFun (1 : WithTop ℝ) γ z = -z ^ 2 := by
  rw [quadPoly_one] at hq
  rw [tsallisFun_one_eq_iff_quad hγ1]
  linear_combination z * hq

/-! ### Part 3: Real Slice and Exact Cut Set $\mathcal{S}$ Across All $\gamma \in \mathbb{R}$ -/

/-- Exact quadratic-discriminant characterization of the real branch cut at $\kappa = 1$ for every
$\gamma \in \mathbb{R}$: $y \in \mathcal{S}$ if and only if $(1 - \gamma y)^2 + 4y \le 0$. -/
theorem cutSetS_one_eq_disc_nonpos (γ : ℝ) :
    cutSetS (1 : WithTop ℝ) γ = {y : ℝ | (1 - γ * y) ^ 2 + 4 * y ≤ 0} := by
  ext y
  rw [mem_cutSetS_iff, Set.mem_ofPred_eq, ← not_lt]
  apply not_congr
  constructor
  · rintro ⟨x, hx_mem, hfx⟩
    rw [omegaDomain_one_eq, domainF_one] at hx_mem
    obtain ⟨hx_ne, hx_pos⟩ := hx_mem
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hx_pos
    have hx_ne_R : 1 + γ * x ≠ 0 := fun h0 ↦ hx_ne (by exact_mod_cast h0)
    have hfx_re : x * (1 + x) / (1 + γ * x) = y := by
      have h := congr_arg Complex.re hfx
      rwa [tsallisFun_one_ofReal_re, Complex.ofReal_re] at h
    have hq : x ^ 2 + (1 - γ * y) * x - y = 0 := by
      linear_combination (div_eq_iff hx_ne_R).mp hfx_re
    have hprod : (2 * x + 1 - γ * y) * (1 + γ * x) = 1 + 2 * x + γ * x ^ 2 := by
      linear_combination γ * hq
    have hu_ne : 2 * x + 1 - γ * y ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod; linarith
    have hdisc : (1 - γ * y) ^ 2 + 4 * y = (2 * x + 1 - γ * y) ^ 2 := by
      linear_combination -4 * hq
    rw [hdisc]
    exact sq_pos_of_ne_zero hu_ne
  · intro hΔ
    rcases eq_or_ne γ 1 with rfl | hγ1
    · have hy1 : 1 + y ≠ 0 := fun h0 ↦ by
        have : (1 - 1 * y) ^ 2 + 4 * y = (1 + y) ^ 2 := by ring
        rw [this, h0] at hΔ; norm_num at hΔ
      have hyC : 1 + (1 : ℂ) * (y : ℂ) ≠ 0 := by rw [one_mul]; exact_mod_cast hy1
      refine ⟨y, ?_, by simpa using tsallisFun_one_one (by simpa using hyC)⟩
      rw [omegaDomain_one_eq, domainF_one]
      refine ⟨hyC, ?_⟩
      simp only [Complex.ofReal_re, Complex.ofReal_im]
      have : 1 + 2 * y + 1 * y ^ 2 + 1 * (0 : ℝ) ^ 2 = (1 + y) ^ 2 := by ring
      rw [this]; exact sq_pos_of_ne_zero hy1
    · let s : ℝ := Real.sqrt ((1 - γ * y) ^ 2 + 4 * y)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
      have hs_sq : s ^ 2 = (1 - γ * y) ^ 2 + 4 * y := Real.sq_sqrt hΔ.le
      let x₁ : ℝ := (γ * y - 1 + s) / 2
      let x₂ : ℝ := (γ * y - 1 - s) / 2
      have hq₁ : x₁ ^ 2 + (1 - γ * y) * x₁ - y = 0 := by dsimp [x₁]; linear_combination hs_sq / 4
      have hq₂ : x₂ ^ 2 + (1 - γ * y) * x₂ - y = 0 := by dsimp [x₂]; linear_combination hs_sq / 4
      obtain ⟨hne₁, hfx₁⟩ := (tsallisFun_one_eq_iff_quad hγ1).mpr
        (show (x₁ : ℂ) ^ 2 + (1 - (γ : ℂ) * (y : ℂ)) * (x₁ : ℂ) - (y : ℂ) = 0 by
          exact_mod_cast hq₁)
      obtain ⟨hne₂, hfx₂⟩ := (tsallisFun_one_eq_iff_quad hγ1).mpr
        (show (x₂ : ℂ) ^ 2 + (1 - (γ : ℂ) * (y : ℂ)) * (x₂ : ℂ) - (y : ℂ) = 0 by
          exact_mod_cast hq₂)
      have hne₁_R : 1 + γ * x₁ ≠ 0 := fun h0 ↦ hne₁ (by exact_mod_cast h0)
      have hne₂_R : 1 + γ * x₂ ≠ 0 := fun h0 ↦ hne₂ (by exact_mod_cast h0)
      have hF₁ : 1 + 2 * x₁ + γ * x₁ ^ 2 = s * (1 + γ * x₁) := by
        dsimp [x₁]; linear_combination -γ * hq₁
      have hF₂ : 1 + 2 * x₂ + γ * x₂ ^ 2 = (-s) * (1 + γ * x₂) := by
        dsimp [x₂]; linear_combination -γ * hq₂
      by_cases hpos₁ : 0 < 1 + 2 * x₁ + γ * x₁ ^ 2
      · refine ⟨x₁, ?_, hfx₁⟩
        rw [omegaDomain_one_eq, domainF_one]; exact ⟨hne₁, by simpa using hpos₁⟩
      · have hpos₂ : 0 < 1 + 2 * x₂ + γ * x₂ ^ 2 := by
          by_contra hnp₂
          have hle₁ : s * (1 + γ * x₁) ≤ 0 := hF₁ ▸ not_lt.mp hpos₁
          have hle₂ : (-s) * (1 + γ * x₂) ≤ 0 := hF₂ ▸ not_lt.mp hnp₂
          have hneg₁ : 1 + γ * x₁ < 0 := lt_of_le_of_ne (by nlinarith) hne₁_R
          have hgt₂ : 0 < 1 + γ * x₂ := lt_of_le_of_ne (by nlinarith) hne₂_R.symm
          have hp_id : (1 + γ * x₁) * (1 + γ * x₂) = 1 - γ := by
            dsimp [x₁, x₂]; linear_combination -γ ^ 2 * hs_sq / 4
          have hγ_gt : 1 < γ := by nlinarith [mul_neg_of_neg_of_pos hneg₁ hgt₂]
          have hdiff : (1 + γ * x₁) - (1 + γ * x₂) = γ * s := by dsimp [x₁, x₂]; ring
          linarith [mul_pos (by linarith : 0 < γ) hs_pos]
        refine ⟨x₂, ?_, hfx₂⟩
        rw [omegaDomain_one_eq, domainF_one]; exact ⟨hne₂, by simpa using hpos₂⟩

/-- For every $\gamma \in \mathbb{R}$, the real branch-cut set $\mathcal{S}$ at $\kappa = 1$ is
closed in $\mathbb{R}$. -/
theorem isClosed_cutSetS_one (γ : ℝ) : IsClosed (cutSetS (1 : WithTop ℝ) γ) := by
  rw [cutSetS_one_eq_disc_nonpos]
  exact isClosed_le (by fun_prop) continuous_const

private lemma disc_factor_of_ne_zero_lt_one {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ < 1) :
    let r₁ := (tsallisFun (1 : WithTop ℝ) γ (quadAlpha1 (1 : WithTop ℝ) γ)).re
    let r₂ := (tsallisFun (1 : WithTop ℝ) γ (quadAlpha2 (1 : WithTop ℝ) γ)).re
    r₁ = -(quadAlpha1 (1 : WithTop ℝ) γ).re ^ 2 ∧
      r₂ = -(quadAlpha2 (1 : WithTop ℝ) γ).re ^ 2 ∧
      γ * ((quadAlpha1 (1 : WithTop ℝ) γ).re + (quadAlpha2 (1 : WithTop ℝ) γ).re) = -2 ∧
      (quadAlpha1 (1 : WithTop ℝ) γ).re < (quadAlpha2 (1 : WithTop ℝ) γ).re ∧
      ∀ y : ℝ, (1 - γ * y) ^ 2 + 4 * y = γ ^ 2 * (y - r₁) * (y - r₂) := by
  intro r₁ r₂
  have hΔ : 0 < quadDisc (1 : WithTop ℝ) γ := by rw [quadDisc_one]; linarith
  obtain ⟨him1, him2⟩ := quadAlpha_im_eq_zero_of_disc_nonneg hΔ.le
  let a₁ : ℝ := (quadAlpha1 (1 : WithTop ℝ) γ).re
  let a₂ : ℝ := (quadAlpha2 (1 : WithTop ℝ) γ).re
  have hα1 : quadAlpha1 (1 : WithTop ℝ) γ = (a₁ : ℂ) := Complex.ext rfl (by simpa using him1)
  have hα2 : quadAlpha2 (1 : WithTop ℝ) γ = (a₂ : ℂ) := Complex.ext rfl (by simpa using him2)
  have hval1 := (tsallisFun_one_of_quadPoly_eq_zero hγ1.ne
    (quadPoly_quadAlpha1_of_ne_zero (1 : WithTop ℝ) hγ0)).2
  have hval2 := (tsallisFun_one_of_quadPoly_eq_zero hγ1.ne
    (quadPoly_quadAlpha2_of_ne_zero (1 : WithTop ℝ) hγ0)).2
  have hr1 : r₁ = -a₁ ^ 2 := by
    dsimp [r₁]; rw [hval1, hα1, show -((a₁ : ℂ) ^ 2) = ((-a₁ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hr2 : r₂ = -a₂ ^ 2 := by
    dsimp [r₂]; rw [hval2, hα2, show -((a₂ : ℂ) ^ 2) = ((-a₂ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hfac0 := congr_arg Complex.re (quadPoly_eq_mul_roots (1 : WithTop ℝ) hγ0 0)
  rw [quadPoly_one, hα1, hα2] at hfac0
  have hprod : γ * a₁ * a₂ = 1 := by
    have h0 : ((1 : ℝ) : ℂ).re = (((γ * (0 - a₁) * (0 - a₂) : ℝ) : ℂ)).re := by simpa using hfac0
    rw [Complex.ofReal_re, Complex.ofReal_re] at h0; linarith
  have hfac1 := congr_arg Complex.re (quadPoly_eq_mul_roots (1 : WithTop ℝ) hγ0 1)
  rw [quadPoly_one, hα1, hα2] at hfac1
  have hsum : γ * (a₁ + a₂) = -2 := by
    have h1 : (((γ + 2 + 1 : ℝ) : ℂ)).re = (((γ * (1 - a₁) * (1 - a₂) : ℝ) : ℂ)).re := by
      push_cast; simpa using hfac1
    rw [Complex.ofReal_re, Complex.ofReal_re] at h1
    linear_combination h1 + hprod
  have hlt : a₁ < a₂ := quadAlpha1_re_lt_quadAlpha2_re_of_disc_pos hγ0 hΔ
  refine ⟨hr1, hr2, hsum, hlt, fun y ↦ ?_⟩
  have hsq : γ ^ 2 * (a₁ ^ 2 + a₂ ^ 2) = 4 - 2 * γ := by
    linear_combination (γ * (a₁ + a₂) - 2) * hsum - 2 * γ * hprod
  have hp2 : γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 = 1 := by linear_combination (γ * a₁ * a₂ + 1) * hprod
  rw [hr1, hr2]
  linear_combination -y * hsq - hp2

private lemma set_mul_nonpos_eq_Icc {a b : ℝ} (hab : a ≤ b) :
    {y : ℝ | (y - a) * (y - b) ≤ 0} = Icc a b := by
  ext y; simp only [Set.mem_ofPred_eq, mem_Icc]
  exact ⟨fun h ↦ ⟨by by_contra hlt; nlinarith, by by_contra hgt; nlinarith⟩,
    fun ⟨h1, h2⟩ ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)⟩

/-- When $\kappa = 1$ and $\gamma < 0$, the critical values satisfy
$f_{1,\gamma}(\alpha_2) < f_{1,\gamma}(\alpha_1) < 0$. -/
theorem tsallisFun_one_quadAlpha_lt_of_neg {γ : ℝ} (hγ : γ < 0) :
    (tsallisFun (1 : WithTop ℝ) γ (quadAlpha2 (1 : WithTop ℝ) γ)).re <
        (tsallisFun (1 : WithTop ℝ) γ (quadAlpha1 (1 : WithTop ℝ) γ)).re ∧
      (tsallisFun (1 : WithTop ℝ) γ (quadAlpha1 (1 : WithTop ℝ) γ)).re < 0 := by
  obtain ⟨hr1, hr2, hsum, hlt, -⟩ := disc_factor_of_ne_zero_lt_one hγ.ne (by linarith)
  obtain ⟨-, -, -, ha1_neg, -⟩ := quadAlpha_signs_of_neg (1 : WithTop ℝ) hγ
  have hsum_pos : 0 < (quadAlpha1 (1 : WithTop ℝ) γ).re + (quadAlpha2 (1 : WithTop ℝ) γ).re := by
    nlinarith
  exact ⟨by rw [hr1, hr2]; nlinarith [mul_pos (sub_pos.mpr hlt) hsum_pos],
    by rw [hr1]; nlinarith [sq_pos_of_ne_zero ha1_neg.ne]⟩

/-- When $\kappa = 1$ and $\gamma < 0$, the real cut is the compact interval
$\mathcal{S} = [f_{1,\gamma}(\alpha_2), f_{1,\gamma}(\alpha_1)]$. -/
theorem cutSetS_one_of_neg {γ : ℝ} (hγ : γ < 0) :
    cutSetS (1 : WithTop ℝ) γ =
      Icc (tsallisFun (1 : WithTop ℝ) γ (quadAlpha2 (1 : WithTop ℝ) γ)).re
        (tsallisFun (1 : WithTop ℝ) γ (quadAlpha1 (1 : WithTop ℝ) γ)).re := by
  obtain ⟨-, -, -, -, hfac⟩ := disc_factor_of_ne_zero_lt_one hγ.ne (by linarith)
  have hlt := (tsallisFun_one_quadAlpha_lt_of_neg hγ).1
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ.ne
  rw [cutSetS_one_eq_disc_nonpos, ← set_mul_nonpos_eq_Icc hlt.le]
  ext y
  simp only [Set.mem_ofPred_eq, hfac y, mul_comm (y - _) (y - _)]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right (by linarith) hγ2, fun h ↦ by nlinarith⟩

/-- At $(\kappa, \gamma) = (1, 0)$, the critical root is $\alpha_2 = -1/2$ with critical value
$f_{1,0}(\alpha_2) = -1/4$. -/
theorem tsallisFun_one_quadAlpha2_zero :
    (tsallisFun (1 : WithTop ℝ) 0 (quadAlpha2 (1 : WithTop ℝ) 0)).re = -1 / 4 := by
  have hα : quadAlpha2 (1 : WithTop ℝ) 0 = (-1 / 2 : ℂ) := by
    change quadAlpha2 ((1 : ℝ) : WithTop ℝ) 0 = (-1 / 2 : ℂ); rw [quadAlpha2_coe_zero]; norm_num
  rw [hα, tsallisFun_one_eq]; norm_num

/-- When $\kappa = 1$ and $\gamma = 0$, the real cut is the closed ray
$\mathcal{S} = (-\infty, -1/4]$. -/
theorem cutSetS_one_zero :
    cutSetS (1 : WithTop ℝ) 0 = Iic (-1 / 4 : ℝ) := by
  rw [cutSetS_one_eq_disc_nonpos]; ext y
  simp only [Set.mem_ofPred_eq, mem_Iic, zero_mul, sub_zero, one_pow]
  constructor <;> intro h <;> linarith

/-- When $\kappa = 1$ and $0 < \gamma < 1$, the critical values satisfy
$f_{1,\gamma}(\alpha_1) < f_{1,\gamma}(\alpha_2) < 0$. -/
theorem tsallisFun_one_quadAlpha_lt_of_pos_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (tsallisFun (1 : WithTop ℝ) γ (quadAlpha1 (1 : WithTop ℝ) γ)).re <
        (tsallisFun (1 : WithTop ℝ) γ (quadAlpha2 (1 : WithTop ℝ) γ)).re ∧
      (tsallisFun (1 : WithTop ℝ) γ (quadAlpha2 (1 : WithTop ℝ) γ)).re < 0 := by
  obtain ⟨hr1, hr2, hsum, hlt, -⟩ := disc_factor_of_ne_zero_lt_one hγ0.ne' hγ1
  have hsum_neg : (quadAlpha1 (1 : WithTop ℝ) γ).re + (quadAlpha2 (1 : WithTop ℝ) γ).re < 0 :=
    neg_of_mul_neg_right (by linarith) hγ0.le
  have ha2_ne : (quadAlpha2 (1 : WithTop ℝ) γ).re ≠ 0 := by
    intro h0
    have hfac0 := congr_arg Complex.re (quadPoly_eq_mul_roots (1 : WithTop ℝ) hγ0.ne' 0)
    have hΔ : 0 < quadDisc (1 : WithTop ℝ) γ := by rw [quadDisc_one]; linarith
    obtain ⟨-, him2⟩ := quadAlpha_im_eq_zero_of_disc_nonneg hΔ.le
    have hα2 : quadAlpha2 (1 : WithTop ℝ) γ = 0 :=
      Complex.ext (by simpa using h0) (by simpa using him2)
    rw [quadPoly_one, hα2] at hfac0
    norm_num at hfac0
  exact ⟨by rw [hr1, hr2]; nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hsum_neg],
    by rw [hr2]; nlinarith [sq_pos_of_ne_zero ha2_ne]⟩

/-- When $\kappa = 1$ and $0 < \gamma < 1$, the real cut is the compact interval
$\mathcal{S} = [f_{1,\gamma}(\alpha_1), f_{1,\gamma}(\alpha_2)]$. -/
theorem cutSetS_one_of_pos_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    cutSetS (1 : WithTop ℝ) γ =
      Icc (tsallisFun (1 : WithTop ℝ) γ (quadAlpha1 (1 : WithTop ℝ) γ)).re
        (tsallisFun (1 : WithTop ℝ) γ (quadAlpha2 (1 : WithTop ℝ) γ)).re := by
  obtain ⟨-, -, -, -, hfac⟩ := disc_factor_of_ne_zero_lt_one hγ0.ne' hγ1
  have hlt := (tsallisFun_one_quadAlpha_lt_of_pos_lt_one hγ0 hγ1).1
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  rw [cutSetS_one_eq_disc_nonpos, ← set_mul_nonpos_eq_Icc hlt.le]
  ext y
  simp only [Set.mem_ofPred_eq, hfac y]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right (by linarith) hγ2, fun h ↦ by nlinarith⟩

/-- Concrete endpoint witnesses showing that at $\kappa = 1$, the finite critical-value endpoints
belong to $\mathcal{S}$, distinguishing $\mathcal{S}$ from the corresponding open intervals at
$\gamma = 0$, $\gamma = -1$, and $\gamma = 1/2$. -/
theorem lemma_cutSetS_one_endpoint_counterexample :
    (-1 / 4 : ℝ) ∈ cutSetS (1 : WithTop ℝ) 0 ∧
      cutSetS (1 : WithTop ℝ) 0 ≠ Iio (-1 / 4 : ℝ) ∧
      cutSetS (1 : WithTop ℝ) (-1) ≠
        Ioo (tsallisFun (1 : WithTop ℝ) (-1) (quadAlpha2 (1 : WithTop ℝ) (-1))).re
          (tsallisFun (1 : WithTop ℝ) (-1) (quadAlpha1 (1 : WithTop ℝ) (-1))).re ∧
      cutSetS (1 : WithTop ℝ) (1 / 2) ≠
        Ioo (tsallisFun (1 : WithTop ℝ) (1 / 2) (quadAlpha1 (1 : WithTop ℝ) (1 / 2))).re
          (tsallisFun (1 : WithTop ℝ) (1 / 2) (quadAlpha2 (1 : WithTop ℝ) (1 / 2))).re := by
  have h0_mem : (-1 / 4 : ℝ) ∈ cutSetS (1 : WithTop ℝ) 0 := by rw [cutSetS_one_zero]; simp
  refine ⟨h0_mem, fun heq ↦ by have := heq ▸ h0_mem; simp at this, ?_, ?_⟩
  · intro heq
    have hlt := (tsallisFun_one_quadAlpha_lt_of_neg (by norm_num : (-1 : ℝ) < 0)).1
    have hmem : (tsallisFun (1 : WithTop ℝ) (-1) (quadAlpha2 (1 : WithTop ℝ) (-1))).re ∈
        cutSetS (1 : WithTop ℝ) (-1) := by
      rw [cutSetS_one_of_neg (by norm_num : (-1 : ℝ) < 0)]; exact left_mem_Icc.mpr hlt.le
    rw [heq] at hmem; exact hmem.1.ne rfl
  · intro heq
    have hlt := (tsallisFun_one_quadAlpha_lt_of_pos_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).1
    have hmem : (tsallisFun (1 : WithTop ℝ) (1 / 2) (quadAlpha1 (1 : WithTop ℝ) (1 / 2))).re ∈
        cutSetS (1 : WithTop ℝ) (1 / 2) := by
      rw [cutSetS_one_of_pos_lt_one (by norm_num) (by norm_num)]; exact left_mem_Icc.mpr hlt.le
    rw [heq] at hmem; exact hmem.1.ne rfl

/-- At $(\kappa, \gamma) = (1, 1)$, where $f_{1,1}(z) = z$ on $\mathbb{C} \setminus \{-1\}$, the
real cut is the singleton $\mathcal{S} = \{-1\}$. -/
theorem cutSetS_one_eq_singleton_one :
    cutSetS (1 : WithTop ℝ) 1 = {-1} := by
  rw [cutSetS_one_eq_disc_nonpos]; ext y
  simp only [Set.mem_ofPred_eq, mem_singleton_iff]
  have hid : (1 - 1 * y) ^ 2 + 4 * y = (y + 1) ^ 2 := by ring
  rw [hid]
  exact ⟨fun h ↦ by nlinarith [sq_nonneg (y + 1)], fun h ↦ by rw [h]; norm_num⟩

/-- When $\kappa = 1$ and $\gamma > 1$, the real cut is empty ($\mathcal{S} = \emptyset$). -/
theorem cutSetS_one_of_gt_one {γ : ℝ} (hγ : 1 < γ) :
    cutSetS (1 : WithTop ℝ) γ = ∅ := by
  rw [cutSetS_one_eq_disc_nonpos]; ext y
  simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
  have hid : γ ^ 2 * ((1 - γ * y) ^ 2 + 4 * y) =
      (γ ^ 2 * y + 2 - γ) ^ 2 + 4 * (γ - 1) := by ring
  have hpos : 0 < γ ^ 2 * ((1 - γ * y) ^ 2 + 4 * y) := by
    rw [hid]; nlinarith [sq_nonneg (γ ^ 2 * y + 2 - γ)]
  exact pos_of_mul_pos_right hpos (sq_nonneg γ)

/-! ### Part 4: Complex Quadratic Fibers, Bijectivity, and `HasMainBranch` for $\gamma \le 1$ -/

private lemma exists_sq_eq_complex (Δ : ℂ) : ∃ u : ℂ, u ^ 2 = Δ := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · exact ⟨0, by simp⟩
  · exact ⟨Complex.exp (Complex.log Δ / 2),
      by rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hΔ]⟩

private lemma inv_moebius_im {γ : ℝ} {z : ℂ} (hz : 1 + (γ : ℂ) * z ≠ 0) :
    (-(1 + z) / (1 + (γ : ℂ) * z)).im = (γ - 1) * z.im / ‖1 + (γ : ℂ) * z‖ ^ 2 := by
  rw [div_im_eq_conj_im hz]
  congr 1
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma quad_roots_of_im_pos {γ : ℝ} (hγ1 : γ ≠ 1) {w : ℂ} (hw : 0 < w.im) :
    ∃ z₁ z₂ : ℂ,
      (∀ z : ℂ, (1 + (γ : ℂ) * z ≠ 0 ∧ tsallisFun (1 : WithTop ℝ) γ z = w) ↔
        z = z₁ ∨ z = z₂) ∧
      1 + (γ : ℂ) * z₁ ≠ 0 ∧ 1 + (γ : ℂ) * z₂ ≠ 0 ∧
      z₁.im ≠ 0 ∧ z₂.im ≠ 0 ∧
      z₁ + z₂ = (γ : ℂ) * w - 1 ∧
      z₂.im = (γ - 1) * z₁.im / ‖1 + (γ : ℂ) * z₁‖ ^ 2 := by
  obtain ⟨u, hu⟩ := exists_sq_eq_complex ((1 - (γ : ℂ) * w) ^ 2 + 4 * w)
  let z₁ : ℂ := ((γ : ℂ) * w - 1 + u) / 2
  let z₂ : ℂ := ((γ : ℂ) * w - 1 - u) / 2
  have hfac (z : ℂ) : z ^ 2 + (1 - (γ : ℂ) * w) * z - w = (z - z₁) * (z - z₂) := by
    dsimp [z₁, z₂]; linear_combination hu / 4
  have hiff (z : ℂ) :
      (1 + (γ : ℂ) * z ≠ 0 ∧ tsallisFun (1 : WithTop ℝ) γ z = w) ↔ z = z₁ ∨ z = z₂ := by
    rw [tsallisFun_one_eq_iff_quad hγ1, hfac z, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  obtain ⟨hz₁, hfz₁⟩ := (hiff z₁).mpr (Or.inl rfl)
  obtain ⟨hz₂, hfz₂⟩ := (hiff z₂).mpr (Or.inr rfl)
  have him_ne : ∀ z : ℂ, 1 + (γ : ℂ) * z ≠ 0 → tsallisFun (1 : WithTop ℝ) γ z = w → z.im ≠ 0 := by
    intro z hz hfz h0
    have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
    have hzF : (z.re : ℂ) ∈ domainF (1 : WithTop ℝ) γ := by
      rw [domainF_one]; simpa [← hzeq] using hz
    have hzim := tsallisFun_ofReal_im_eq_zero hzF
    rw [← hzeq, hfz] at hzim; exact hw.ne' hzim
  have hz₂_eq : z₂ = -(1 + z₁) / (1 + (γ : ℂ) * z₁) := by
    rw [eq_div_iff hz₁]
    have hq₁ : z₁ ^ 2 + (1 - (γ : ℂ) * w) * z₁ - w = 0 := by rw [hfac z₁]; simp
    have hsum : z₁ + z₂ = (γ : ℂ) * w - 1 := by dsimp [z₁, z₂]; ring
    linear_combination (1 + (γ : ℂ) * z₁) * hsum - (γ : ℂ) * hq₁
  refine ⟨z₁, z₂, hiff, hz₁, hz₂, him_ne z₁ hz₁ hfz₁, him_ne z₂ hz₂ hfz₂,
    by dsimp [z₁, z₂]; ring, ?_⟩
  rw [hz₂_eq, inv_moebius_im hz₁]

/-- For every $\gamma \le 1$, $f_{1,\gamma}$ maps $\Omega_{1,\gamma} \cap \mathbb{C}^+$ bijectively
onto $\mathbb{C}^+$. -/
theorem bijOn_omegaUpper_one_of_le_one {γ : ℝ} (hγ : γ ≤ 1) :
    Set.BijOn (tsallisFun (1 : WithTop ℝ) γ) (omegaUpper (1 : WithTop ℝ) γ)
      {w : ℂ | 0 < w.im} := by
  rcases eq_or_lt_of_le hγ with rfl | hlt
  · refine ⟨mapsTo_omegaUpper_one 1, fun z₁ hz₁ z₂ hz₂ h12 ↦ ?_, fun w hw ↦ ?_⟩
    · have h1 : 1 + z₁ ≠ 0 := by
        simpa [domainF_one] using omegaUpper_subset_domainF (1 : WithTop ℝ) 1 hz₁
      have h2 : 1 + z₂ ≠ 0 := by
        simpa [domainF_one] using omegaUpper_subset_domainF (1 : WithTop ℝ) 1 hz₂
      rwa [tsallisFun_one_one h1, tsallisFun_one_one h2] at h12
    · have hw_im : 0 < w.im := hw
      have hw1 : 1 + (1 : ℂ) * w ≠ 0 := fun h0 ↦ by
        have := congr_arg Complex.im h0; simp at this; linarith
      have hfw : tsallisFun (1 : WithTop ℝ) 1 w = w := tsallisFun_one_one (by simpa using hw1)
      exact ⟨w, mem_omegaUpper_one_of_im_pos hw1 hw_im (by simpa [hfw] using hw_im), hfw⟩
  · refine ⟨mapsTo_omegaUpper_one γ, fun z₁ hz₁ z₂ hz₂ h12 ↦ ?_, fun w hw ↦ ?_⟩
    · have hw : 0 < (tsallisFun (1 : WithTop ℝ) γ z₁).im := mapsTo_omegaUpper_one γ hz₁
      obtain ⟨r₁, r₂, hiff, hr₁, -, -, -, -, hrel⟩ := quad_roots_of_im_pos hlt.ne hw
      have hnorm : 0 < ‖1 + (γ : ℂ) * r₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr₁)
      have hz₁F : 1 + (γ : ℂ) * z₁ ≠ 0 := by
        simpa [domainF_one] using omegaUpper_subset_domainF (1 : WithTop ℝ) γ hz₁
      have hz₂F : 1 + (γ : ℂ) * z₂ ≠ 0 := by
        simpa [domainF_one] using omegaUpper_subset_domainF (1 : WithTop ℝ) γ hz₂
      have hc₁ := (hiff z₁).mp ⟨hz₁F, rfl⟩
      have hc₂ := (hiff z₂).mp ⟨hz₂F, h12.symm⟩
      rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
      · exact h1.trans h2.symm
      · exfalso
        have hr₁_pos : 0 < r₁.im := h1 ▸ hz₁.2
        have hr₂_neg : r₂.im < 0 := by
          rw [hrel]
          exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hr₁_pos) hnorm
        linarith [h2 ▸ hz₂.2]
      · exfalso
        have hr₁_pos : 0 < r₁.im := h2 ▸ hz₂.2
        have hr₂_neg : r₂.im < 0 := by
          rw [hrel]
          exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hr₁_pos) hnorm
        linarith [h1 ▸ hz₁.2]
      · exact h1.trans h2.symm
    · obtain ⟨r₁, r₂, hiff, hr₁, hr₂, him₁, -, -, hrel⟩ := quad_roots_of_im_pos hlt.ne hw
      have hnorm : 0 < ‖1 + (γ : ℂ) * r₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr₁)
      have hfw₁ := ((hiff r₁).mpr (Or.inl rfl)).2
      have hfw₂ := ((hiff r₂).mpr (Or.inr rfl)).2
      rcases lt_or_gt_of_ne him₁ with hneg₁ | hpos₁
      · have hpos₂ : 0 < r₂.im := by
          rw [hrel]; exact div_pos (mul_pos_of_neg_of_neg (by linarith) hneg₁) hnorm
        exact ⟨r₂, mem_omegaUpper_one_of_im_pos hr₂ hpos₂ (by simpa [hfw₂] using hw), hfw₂⟩
      · exact ⟨r₁, mem_omegaUpper_one_of_im_pos hr₁ hpos₁ (by simpa [hfw₁] using hw), hfw₁⟩

private lemma injOn_omegaDomain_one_real_of_le_one {γ : ℝ} (hγ : γ ≤ 1) :
    Set.InjOn (tsallisFun (1 : WithTop ℝ) γ) {z ∈ omegaDomain (1 : WithTop ℝ) γ | z.im = 0} := by
  rintro z₁ ⟨hz₁, him₁⟩ z₂ ⟨hz₂, him₂⟩ h12
  have hz₁_eq : z₁ = (z₁.re : ℂ) := Complex.ext rfl (by simpa using him₁)
  have hz₂_eq : z₂ = (z₂.re : ℂ) := Complex.ext rfl (by simpa using him₂)
  rw [hz₁_eq, hz₂_eq]; congr 1
  let x₁ : ℝ := z₁.re
  let x₂ : ℝ := z₂.re
  let y : ℝ := (tsallisFun (1 : WithTop ℝ) γ z₁).re
  rw [omegaDomain_one_eq, domainF_one] at hz₁ hz₂
  obtain ⟨hne₁C, hpos₁⟩ := hz₁
  obtain ⟨hne₂C, hpos₂⟩ := hz₂
  simp only [him₁, him₂, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at hpos₁ hpos₂
  have hne₁ : 1 + γ * x₁ ≠ 0 := fun h0 ↦ hne₁C (by rw [hz₁_eq]; exact_mod_cast h0)
  have hne₂ : 1 + γ * x₂ ≠ 0 := fun h0 ↦ hne₂C (by rw [hz₂_eq]; exact_mod_cast h0)
  have hfx₁ : x₁ * (1 + x₁) / (1 + γ * x₁) = y := by
    dsimp [y]; rw [hz₁_eq, tsallisFun_one_ofReal_re]
  have hfx₂ : x₂ * (1 + x₂) / (1 + γ * x₂) = y := by
    dsimp [y]; rw [h12, hz₂_eq, tsallisFun_one_ofReal_re]
  have hq₁ : x₁ ^ 2 + (1 - γ * y) * x₁ - y = 0 := by linear_combination (div_eq_iff hne₁).mp hfx₁
  have hq₂ : x₂ ^ 2 + (1 - γ * y) * x₂ - y = 0 := by linear_combination (div_eq_iff hne₂).mp hfx₂
  by_contra hne
  have hsum : x₁ + x₂ + 1 - γ * y = 0 :=
    (mul_eq_zero.mp (show (x₁ - x₂) * (x₁ + x₂ + 1 - γ * y) = 0 by
      linear_combination hq₁ - hq₂)).resolve_left (sub_ne_zero.mpr hne)
  have hF₁ : 1 + 2 * x₁ + γ * x₁ ^ 2 = (2 * x₁ + 1 - γ * y) * (1 + γ * x₁) := by
    linear_combination -γ * hq₁
  have hF₂ : 1 + 2 * x₂ + γ * x₂ ^ 2 = -(2 * x₁ + 1 - γ * y) * (1 + γ * x₂) := by
    linear_combination -γ * hq₂ + 2 * (1 + γ * x₂) * hsum
  have hp_id : (1 + γ * x₁) * (1 + γ * x₂) = 1 - γ := by
    linear_combination γ * (1 + γ * x₁) * hsum - γ ^ 2 * hq₁
  have hprod_pos : 0 < (1 + 2 * x₁ + γ * x₁ ^ 2) * (1 + 2 * x₂ + γ * x₂ ^ 2) := mul_pos hpos₁ hpos₂
  have hprod_nonpos : (1 + 2 * x₁ + γ * x₁ ^ 2) * (1 + 2 * x₂ + γ * x₂ ^ 2) ≤ 0 := by
    have : (1 + 2 * x₁ + γ * x₁ ^ 2) * (1 + 2 * x₂ + γ * x₂ ^ 2) =
        -(2 * x₁ + 1 - γ * y) ^ 2 * (1 - γ) := by
      rw [hF₁, hF₂]; linear_combination -(2 * x₁ + 1 - γ * y) ^ 2 * hp_id
    rw [this]; nlinarith [sq_nonneg (2 * x₁ + 1 - γ * y)]
  linarith

/-- For every $\gamma \le 1$, $f_{1,\gamma}$ maps the principal domain $\Omega_{1,\gamma}$
bijectively onto $\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem bijOn_omegaDomain_one_of_le_one {γ : ℝ} (hγ : γ ≤ 1) :
    Set.BijOn (tsallisFun (1 : WithTop ℝ) γ) (omegaDomain (1 : WithTop ℝ) γ)
      (slitComplement (1 : WithTop ℝ) γ) :=
  (bijOn_omegaDomain_and_hasMainBranch one_ne_zero (isClosed_cutSetS_one γ)
    (injOn_omegaDomain_one_real_of_le_one hγ) (bijOn_omegaUpper_one_of_le_one hγ)).1

/-- For every $\gamma \le 1$, the main branch $W_{1,\gamma}$ exists on
$\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem hasMainBranch_one_of_le_one {γ : ℝ} (hγ : γ ≤ 1) :
    HasMainBranch (1 : WithTop ℝ) γ :=
  (bijOn_omegaDomain_and_hasMainBranch one_ne_zero (isClosed_cutSetS_one γ)
    (injOn_omegaDomain_one_real_of_le_one hγ) (bijOn_omegaUpper_one_of_le_one hγ)).2.1

/-! ### Part 5: Non-Existence and Two-to-One Covering for $\gamma > 1$ -/

/-- When $\gamma > 1$, no main branch $W_{1,\gamma}$ exists. -/
theorem not_hasMainBranch_one_of_gt_one {γ : ℝ} (hγ : 1 < γ) :
    ¬ HasMainBranch (1 : WithTop ℝ) γ :=
  not_hasMainBranch_of_cutSetS_empty one_ne_zero (cutSetS_one_of_gt_one hγ)
    ⟨-1 / (γ : ℂ), neg_inv_gamma_notMem_domainF (1 : WithTop ℝ) (by linarith)⟩

private lemma omegaUpper_one_of_gt_one {γ : ℝ} (hγ : 1 < γ) :
    omegaUpper (1 : WithTop ℝ) γ = {z : ℂ | 0 < z.im} := by
  ext z
  rw [mem_omegaUpper_iff, omegaDomain_one_of_gt_one hγ, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine ⟨And.right, fun hz ↦ ⟨fun heq ↦ ?_, hz⟩⟩
  have him := congr_arg Complex.im heq
  rw [show -1 / (γ : ℂ) = ((-1 / γ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im] at him
  linarith

/-- When $\gamma > 1$, the upper critical root $\alpha_1$ lies in
$\Omega_{1,\gamma} \cap \mathbb{C}^+$ with $f_{1,\gamma}'(\alpha_1) = 0$. -/
theorem quadAlpha1_mem_omegaUpper_one_of_gt_one {γ : ℝ} (hγ : 1 < γ) :
    quadAlpha1 (1 : WithTop ℝ) γ ∈ omegaUpper (1 : WithTop ℝ) γ ∧
      deriv (tsallisFun (1 : WithTop ℝ) γ) (quadAlpha1 (1 : WithTop ℝ) γ) = 0 := by
  have hΔ : quadDisc (1 : WithTop ℝ) γ < 0 := by rw [quadDisc_one]; linarith
  obtain ⟨-, him1, -, -⟩ := quadAlpha_conj_of_disc_neg hΔ
  have hmem : quadAlpha1 (1 : WithTop ℝ) γ ∈ omegaUpper (1 : WithTop ℝ) γ := by
    rw [omegaUpper_one_of_gt_one hγ]; exact him1
  refine ⟨hmem, ?_⟩
  rw [deriv_tsallisFun_eq_zero_iff (omegaUpper_subset_domainF (1 : WithTop ℝ) γ hmem) him1.ne']
  exact quadPoly_quadAlpha1_of_ne_zero (1 : WithTop ℝ) (by linarith)

/-- When $\gamma > 1$, $f_{1,\gamma}$ maps $\Omega_{1,\gamma} \cap \mathbb{C}^+ = \mathbb{C}^+$
onto $\mathbb{C}^+$ as a branched two-to-one cover, with a single simple branch point at
$\alpha_1 \in \Omega_{1,\gamma} \cap \mathbb{C}^+$ over $f_{1,\gamma}(\alpha_1) \in \mathbb{C}^+$
and exactly two distinct preimages in $\Omega_{1,\gamma} \cap \mathbb{C}^+$ over every
$w \in \mathbb{C}^+ \setminus \{f_{1,\gamma}(\alpha_1)\}$. -/
theorem two_to_one_omegaUpper_one_of_gt_one {γ : ℝ} (hγ : 1 < γ) :
    quadAlpha1 (1 : WithTop ℝ) γ ∈ omegaUpper (1 : WithTop ℝ) γ ∧
      ¬ Set.InjOn (tsallisFun (1 : WithTop ℝ) γ) (omegaUpper (1 : WithTop ℝ) γ) ∧
      {z ∈ omegaUpper (1 : WithTop ℝ) γ |
        tsallisFun (1 : WithTop ℝ) γ z =
          tsallisFun (1 : WithTop ℝ) γ (quadAlpha1 (1 : WithTop ℝ) γ)} =
        {quadAlpha1 (1 : WithTop ℝ) γ} ∧
      ∀ w : ℂ, 0 < w.im →
        w ≠ tsallisFun (1 : WithTop ℝ) γ (quadAlpha1 (1 : WithTop ℝ) γ) →
        ∃ z₁ z₂ : ℂ, z₁ ∈ omegaUpper (1 : WithTop ℝ) γ ∧ z₂ ∈ omegaUpper (1 : WithTop ℝ) γ ∧
          z₁ ≠ z₂ ∧
          {z ∈ omegaUpper (1 : WithTop ℝ) γ | tsallisFun (1 : WithTop ℝ) γ z = w} = {z₁, z₂} := by
  obtain ⟨hα_mem, hα_deriv⟩ := quadAlpha1_mem_omegaUpper_one_of_gt_one hγ
  have hnot_inj : ¬ Set.InjOn (tsallisFun (1 : WithTop ℝ) γ) (omegaUpper (1 : WithTop ℝ) γ) :=
    not_injOn_tsallisFun_of_deriv_eq_zero
      (omegaUpper_subset_domainF (1 : WithTop ℝ) γ hα_mem) hα_deriv
      ((isOpen_omegaUpper (1 : WithTop ℝ) γ).mem_nhds hα_mem)
  have hqα : quadPoly (1 : WithTop ℝ) γ (quadAlpha1 (1 : WithTop ℝ) γ) = 0 :=
    quadPoly_quadAlpha1_of_ne_zero (1 : WithTop ℝ) (by linarith)
  have hfα : tsallisFun (1 : WithTop ℝ) γ (quadAlpha1 (1 : WithTop ℝ) γ) =
      -(quadAlpha1 (1 : WithTop ℝ) γ) ^ 2 :=
    (tsallisFun_one_of_quadPoly_eq_zero hγ.ne' hqα).2
  refine ⟨hα_mem, hnot_inj, ?_, ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hz_up, hfz⟩ ↦ ?_, fun h ↦ by rw [h]; exact ⟨hα_mem, rfl⟩⟩
    have hzF : 1 + (γ : ℂ) * z ≠ 0 := by
      simpa [domainF_one] using omegaUpper_subset_domainF (1 : WithTop ℝ) γ hz_up
    have hq := (tsallisFun_one_eq_iff_quad hγ.ne').mp ⟨hzF, hfz⟩
    rw [hfα] at hq
    rw [quadPoly_one] at hqα
    have hsq : (z - quadAlpha1 (1 : WithTop ℝ) γ) ^ 2 = 0 := by linear_combination hq - z * hqα
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro w hw hw_ne
    obtain ⟨z₁, z₂, hiff, hz₁F, -, him₁, -, hsum, hrel⟩ := quad_roots_of_im_pos hγ.ne' hw
    have hnorm : 0 < ‖1 + (γ : ℂ) * z₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz₁F)
    have hsum_im : z₁.im + z₂.im = γ * w.im := by simpa using congr_arg Complex.im hsum
    have hsum_pos : 0 < z₁.im + z₂.im := by rw [hsum_im]; exact mul_pos (by linarith) hw
    have hpos₁ : 0 < z₁.im := by
      rcases lt_or_gt_of_ne him₁ with hneg₁ | hpos₁
      · exfalso
        have hneg₂ : z₂.im < 0 := by
          rw [hrel]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hneg₁) hnorm
        linarith
      · exact hpos₁
    have hpos₂ : 0 < z₂.im := by rw [hrel]; exact div_pos (mul_pos (by linarith) hpos₁) hnorm
    have hz₁_up : z₁ ∈ omegaUpper (1 : WithTop ℝ) γ := by
      rw [omegaUpper_one_of_gt_one hγ]; exact hpos₁
    have hz₂_up : z₂ ∈ omegaUpper (1 : WithTop ℝ) γ := by
      rw [omegaUpper_one_of_gt_one hγ]; exact hpos₂
    have hne12 : z₁ ≠ z₂ := by
      intro heq
      rw [← heq] at hsum
      have hfw₁ := ((hiff z₁).mpr (Or.inl rfl)).2
      have hq₁ := (tsallisFun_one_eq_iff_quad hγ.ne').mp ⟨hz₁F, hfw₁⟩
      have hqp : quadPoly (1 : WithTop ℝ) γ z₁ = 0 := by
        rw [quadPoly_one]; linear_combination (1 + (γ : ℂ) * z₁) * hsum - (γ : ℂ) * hq₁
      rw [quadPoly_eq_mul_roots (1 : WithTop ℝ) (by linarith : γ ≠ 0), mul_eq_zero,
        mul_eq_zero] at hqp
      have hΔ : quadDisc (1 : WithTop ℝ) γ < 0 := by rw [quadDisc_one]; linarith
      obtain ⟨-, -, him_α2, -⟩ := quadAlpha_conj_of_disc_neg hΔ
      rcases hqp with (hγC | h1) | h2
      · exact absurd (Complex.ofReal_eq_zero.mp hγC) (by linarith)
      · exact hw_ne (by rw [← hfw₁, sub_eq_zero.mp h1])
      · rw [sub_eq_zero.mp h2] at hpos₁; linarith
    refine ⟨z₁, z₂, hz₁_up, hz₂_up, hne12, ?_⟩
    ext z
    simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hz_up, hfz⟩
      have hzF : 1 + (γ : ℂ) * z ≠ 0 := by
        simpa [domainF_one] using omegaUpper_subset_domainF (1 : WithTop ℝ) γ hz_up
      exact (hiff z).mp ⟨hzF, hfz⟩
    · rintro (h | h) <;> rw [h]
      · exact ⟨hz₁_up, ((hiff z₁).mpr (Or.inl rfl)).2⟩
      · exact ⟨hz₂_up, ((hiff z₂).mpr (Or.inr rfl)).2⟩

/-- When $\gamma > 1$, $f_{1,\gamma}$ fails to map $\Omega_{1,\gamma} \cap \mathbb{C}^+$
bijectively onto $\mathbb{C}^+$. -/
theorem not_bijOn_omegaUpper_one_of_gt_one {γ : ℝ} (hγ : 1 < γ) :
    ¬ Set.BijOn (tsallisFun (1 : WithTop ℝ) γ) (omegaUpper (1 : WithTop ℝ) γ)
      {w : ℂ | 0 < w.im} :=
  fun hbij ↦ (two_to_one_omegaUpper_one_of_gt_one hγ).2.1 hbij.injOn

/-- Necessary and sufficient criterion for the existence of the main branch at $\kappa = 1$:
`HasMainBranch 1 γ` holds if and only if $\gamma \le 1$. -/
theorem hasMainBranch_one_iff (γ : ℝ) :
    HasMainBranch (1 : WithTop ℝ) γ ↔ γ ≤ 1 :=
  ⟨fun h ↦ le_of_not_gt fun hgt ↦ not_hasMainBranch_one_of_gt_one hgt h,
    hasMainBranch_one_of_le_one⟩

end Papers.arxiv_2011_06199
