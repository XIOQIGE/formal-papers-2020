module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angshuman R. Goswami and Zsolt Páles, "On approximately convex and affine functions",
arXiv:2012.12066v1 (2020-12-22), https://arxiv.org/abs/2012.12066v1.
Original paper copyright (c) 2020 Angshuman R. Goswami and Zsolt Páles, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Approximate Convexity and Affinity Definitions

Core definitions, error-domain geometry, envelope constructions, and concrete benchmark witnesses
for approximately monotone, approximately Hölder, approximately convex, and approximately affine
real functions on open intervals, formalizing the foundational objects of Angshuman R. Goswami and
Zsolt Páles, *On approximately convex and affine functions* (`arXiv:2012.12066v1`, 2020-12-22).

## Main declarations

- **Error domains and interval geometry**:
  - `Papers.arxiv_2012_12066.errorDom`, `Papers.arxiv_2012_12066.interiorErrorDom`,
    `Papers.arxiv_2012_12066.mem_errorDom_iff_exists_sub`,
    `Papers.arxiv_2012_12066.convex_errorDom`, `Papers.arxiv_2012_12066.ordConnected_errorDom`.
  - `Papers.arxiv_2012_12066.exists_lt_and_gt_of_mem`, `Papers.arxiv_2012_12066.isOpen_sub_self`,
    `Papers.arxiv_2012_12066.nonempty_sub_self`, `Papers.arxiv_2012_12066.convex_sub_self`,
    `Papers.arxiv_2012_12066.ediam_sub_self`, `Papers.arxiv_2012_12066.ediam_Ioi`,
    `Papers.arxiv_2012_12066.ediam_Iio`, `Papers.arxiv_2012_12066.ediam_real_univ`.
  - `Papers.arxiv_2012_12066.errorDom_Ioo`, `Papers.arxiv_2012_12066.errorDom_Ioi`,
    `Papers.arxiv_2012_12066.errorDom_Iio`, `Papers.arxiv_2012_12066.errorDom_univ`,
    `Papers.arxiv_2012_12066.interiorErrorDom_Ioo`, `Papers.arxiv_2012_12066.interiorErrorDom_Ioi`,
    `Papers.arxiv_2012_12066.interiorErrorDom_Iio`, `Papers.arxiv_2012_12066.interiorErrorDom_univ`.
- **Error function cones, sublinearity, and power error functions**:
  - `Papers.arxiv_2012_12066.IsErrorFun`, `Papers.arxiv_2012_12066.IsZeroErrorFun`,
    `Papers.arxiv_2012_12066.SubadditiveOn`, `Papers.arxiv_2012_12066.IsSublinear`,
    `Papers.arxiv_2012_12066.powerErrorFun`,
    `Papers.arxiv_2012_12066.monotoneOn_powerErrorFun_of_nonneg`,
    `Papers.arxiv_2012_12066.antitoneOn_powerErrorFun_of_nonpos`,
    `Papers.arxiv_2012_12066.subadditiveOn_powerErrorFun_of_mem_Icc`.
- **Approximate function classes**:
  - `Papers.arxiv_2012_12066.IsPhiMonotoneOn`, `Papers.arxiv_2012_12066.IsPhiHolderOn`,
    `Papers.arxiv_2012_12066.IsPhiConvexOn`, `Papers.arxiv_2012_12066.IsPhiAffineOn`,
    `Papers.arxiv_2012_12066.isPhiMonotoneOn_zero_iff`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_zero_iff`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_zero_iff`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_zero_iff_exists_affine`.
- **Slope functions and transformed error**:
  - `Papers.arxiv_2012_12066.IsPhiSlopeOn`, `Papers.arxiv_2012_12066.IsAbsPhiSlopeOn`,
    `Papers.arxiv_2012_12066.phiStar`.
- **Property $\Gamma$, $\gamma$-transforms, and $\Gamma$-envelopes**:
  - `Papers.arxiv_2012_12066.HasPropertyGamma`, `Papers.arxiv_2012_12066.gammaTransform`,
    `Papers.arxiv_2012_12066.gammaIter`, `Papers.arxiv_2012_12066.gammaEnvelope`,
    `Papers.arxiv_2012_12066.hasPropertyGamma_gammaEnvelope`,
    `Papers.arxiv_2012_12066.gammaEnvelope_eq_self_of_hasPropertyGamma`.
- **Lower $\Phi$-convex envelopes and local-difference $\Phi$-convexity**:
  - `Papers.arxiv_2012_12066.lowerPhiConvexEnvelope`,
    `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal`,
    `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeIter`,
    `Papers.arxiv_2012_12066.IsLocalPhiConvexOn`,
    `Papers.arxiv_2012_12066.lowerPhiConvexEnvelope_eq_coe_real_of_minorant`.
- **Concrete non-degenerate witnesses**:
  - `Papers.arxiv_2012_12066.isPhiConvexOn_sq_Ioo`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_sq_Ioo`,
    `Papers.arxiv_2012_12066.not_concaveOn_sq_Ioo`,
    `Papers.arxiv_2012_12066.isPhiHolderOn_abs_univ`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_abs_univ`,
    `Papers.arxiv_2012_12066.not_convexOn_neg_abs_univ`.

## Source correspondence

- Section 2 (Equations (2)–(5), Theorem 2.8): `Papers.arxiv_2012_12066.errorDom`,
  `Papers.arxiv_2012_12066.IsErrorFun`, `Papers.arxiv_2012_12066.IsZeroErrorFun`,
  `Papers.arxiv_2012_12066.IsSublinear`, `Papers.arxiv_2012_12066.IsPhiMonotoneOn`,
  `Papers.arxiv_2012_12066.IsPhiHolderOn`, `Papers.arxiv_2012_12066.IsPhiConvexOn`,
  `Papers.arxiv_2012_12066.IsPhiAffineOn`.
- Section 3 (Equations (10), (14), (21)): `Papers.arxiv_2012_12066.IsPhiSlopeOn`,
  `Papers.arxiv_2012_12066.IsAbsPhiSlopeOn`, `Papers.arxiv_2012_12066.phiStar`.
- Section 4 (Equations (22), (25), Corollary 4.2): `Papers.arxiv_2012_12066.HasPropertyGamma`,
  `Papers.arxiv_2012_12066.powerErrorFun`, `Papers.arxiv_2012_12066.gammaTransform`,
  `Papers.arxiv_2012_12066.gammaIter`, `Papers.arxiv_2012_12066.gammaEnvelope`.
- Section 5 (Equation (28), Lemma 5.2, Theorem 5.3, Theorem 5.7):
  `Papers.arxiv_2012_12066.lowerPhiConvexEnvelope`,
  `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal`,
  `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeIter`,
  `Papers.arxiv_2012_12066.IsLocalPhiConvexOn`.

## Formalization Notes

- In Section 5 (Lemma 5.2, Theorem 5.3, Theorem 5.5), for a bounded open interval $I$, the
  difference set $J = I - I$ has diameter $2\,\mathrm{diam}(I)$, so arbitrary $x, y \in J$ can have
  $(1 - t)|x - y| \notin [0, \ell(I))$. `Papers.arxiv_2012_12066.IsLocalPhiConvexOn` records the
  exact difference-bounded $\Phi$-convexity condition $|x - y| \in [0, \ell(I))$ on $J$ used in
  those arguments, while `isLocalPhiConvexOn_iff_isPhiConvexOn_of_ediam_eq_top`
  shows it coincides with `Papers.arxiv_2012_12066.IsPhiConvexOn` whenever $\ell(I) = \infty$.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2012_12066

/-! ### Error domain on open real intervals -/

/-- The error domain $[0, \ell(I))$ associated with a subset $I \subseteq \mathbb{R}$, where
$\ell(I) \in [0, \infty]$ is the extended metric diameter `Metric.ediam I`. -/
@[expose]
def errorDom (I : Set ℝ) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Metric.ediam I}

/-- The open positive error domain $(0, \ell(I))$ associated with $I \subseteq \mathbb{R}$. -/
@[expose]
def interiorErrorDom (I : Set ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ENNReal.ofReal t < Metric.ediam I}

theorem errorDom_def (I : Set ℝ) :
    errorDom I = {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Metric.ediam I} := rfl

theorem interiorErrorDom_def (I : Set ℝ) :
    interiorErrorDom I = {t : ℝ | 0 < t ∧ ENNReal.ofReal t < Metric.ediam I} := rfl

@[simp, grind =]
theorem mem_errorDom_iff {I : Set ℝ} {t : ℝ} :
    t ∈ errorDom I ↔ 0 ≤ t ∧ ENNReal.ofReal t < Metric.ediam I := Iff.rfl

@[simp, grind =]
theorem mem_interiorErrorDom_iff {I : Set ℝ} {t : ℝ} :
    t ∈ interiorErrorDom I ↔ 0 < t ∧ ENNReal.ofReal t < Metric.ediam I := Iff.rfl

theorem mem_interiorErrorDom_iff_pos_and_mem_errorDom {I : Set ℝ} {t : ℝ} :
    t ∈ interiorErrorDom I ↔ 0 < t ∧ t ∈ errorDom I :=
  ⟨fun h ↦ ⟨h.1, h.1.le, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

theorem interiorErrorDom_subset_errorDom (I : Set ℝ) : interiorErrorDom I ⊆ errorDom I :=
  fun _ ht ↦ ⟨ht.1.le, ht.2⟩

theorem mem_errorDom_of_le {I : Set ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ∈ errorDom I) : s ∈ errorDom I :=
  ⟨hs, (ENNReal.ofReal_le_ofReal hst).trans_lt ht.2⟩

theorem errorDom_mono {I J : Set ℝ} (hIJ : I ⊆ J) : errorDom I ⊆ errorDom J :=
  fun _ ht ↦ ⟨ht.1, ht.2.trans_le (Metric.ediam_mono hIJ)⟩

/-- Every point of an open set in $\mathbb{R}$ admits strictly smaller and strictly larger points
in the set. -/
theorem exists_lt_and_gt_of_mem {I : Set ℝ} (hI : IsOpen I) {u : ℝ} (hu : u ∈ I) :
    (∃ x ∈ I, x < u) ∧ (∃ y ∈ I, u < y) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI u hu
  refine ⟨⟨u - ε / 2, hball ?_, by linarith⟩, ⟨u + ε / 2, hball ?_, by linarith⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, show u - ε / 2 - u = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]
    linarith
  · rw [Metric.mem_ball, Real.dist_eq, show u + ε / 2 - u = ε / 2 by ring,
      abs_of_pos (half_pos hε)]
    linarith

/-- Zero belongs to `errorDom I` for every nonempty open set $I \subseteq \mathbb{R}$. -/
theorem zero_mem_errorDom {I : Set ℝ} (hne : I.Nonempty) (hI : IsOpen I) :
    (0 : ℝ) ∈ errorDom I := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨y, hy, huy⟩ := (exists_lt_and_gt_of_mem hI hu).2
  refine ⟨le_rfl, ?_⟩
  rw [ENNReal.ofReal_zero]
  have hpos : 0 < ENNReal.ofReal (y - u) := ENNReal.ofReal_pos.mpr (sub_pos.mpr huy)
  refine hpos.trans_le ?_
  have hed : ENNReal.ofReal (y - u) = edist y u := by
    rw [edist_dist, Real.dist_eq, abs_of_pos (sub_pos.mpr huy)]
  exact hed ▸ Metric.edist_le_ediam_of_mem hy hu

/-- For $x \le y$ in an open set $I \subseteq \mathbb{R}$, $y - x$ lies in `errorDom I`. -/
theorem sub_mem_errorDom_of_mem {I : Set ℝ} (hI : IsOpen I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x ≤ y) : y - x ∈ errorDom I := by
  obtain ⟨z, hz, hyz⟩ := (exists_lt_and_gt_of_mem hI hy).2
  have hxz : 0 < z - x := sub_pos.mpr (hxy.trans_lt hyz)
  refine ⟨sub_nonneg.mpr hxy, ?_⟩
  have hlt : ENNReal.ofReal (y - x) < ENNReal.ofReal (z - x) :=
    (ENNReal.ofReal_lt_ofReal_iff hxz).mpr (by linarith)
  have hed : ENNReal.ofReal (z - x) = edist z x := by
    rw [edist_dist, Real.dist_eq, abs_of_pos hxz]
  exact hlt.trans_le (hed ▸ Metric.edist_le_ediam_of_mem hz hx)

theorem sub_mem_interiorErrorDom_of_lt {I : Set ℝ} (hI : IsOpen I) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) (hxy : x < y) : y - x ∈ interiorErrorDom I :=
  ⟨sub_pos.mpr hxy, (sub_mem_errorDom_of_mem hI hx hy hxy.le).2⟩

theorem abs_sub_mem_errorDom_of_mem {I : Set ℝ} (hI : IsOpen I) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) : |x - y| ∈ errorDom I := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact sub_mem_errorDom_of_mem hI hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact sub_mem_errorDom_of_mem hI hy hx hyx

theorem abs_sub_mem_interiorErrorDom_of_ne {I : Set ℝ} (hI : IsOpen I) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) (hxy : x ≠ y) : |x - y| ∈ interiorErrorDom I :=
  ⟨abs_sub_pos.mpr hxy, (abs_sub_mem_errorDom_of_mem hI hx hy).2⟩

theorem mul_abs_sub_mem_errorDom {I : Set ℝ} (hI : IsOpen I) {x y t : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) (ht : t ∈ Set.Icc (0 : ℝ) 1) : t * |x - y| ∈ errorDom I :=
  mem_errorDom_of_le (mul_nonneg ht.1 (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) ht.2) (abs_sub_mem_errorDom_of_mem hI hx hy)

/-- On an open convex subset $I \subseteq \mathbb{R}$, `errorDom I` consists precisely of the
nonnegative differences $y - x$ of elements $x, y \in I$ with $x \le y$. -/
theorem mem_errorDom_iff_exists_sub {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I) {t : ℝ} :
    t ∈ errorDom I ↔ ∃ x ∈ I, ∃ y ∈ I, x ≤ y ∧ y - x = t := by
  refine ⟨fun ⟨ht₀, ht_lt⟩ ↦ ?_, ?_⟩
  · simp only [Metric.ediam, lt_iSup_iff] at ht_lt
    obtain ⟨a, ha, b, hb, hab_lt⟩ := ht_lt
    have hab_abs : t < |a - b| := by
      rw [edist_dist, Real.dist_eq] at hab_lt
      have hpos : 0 < |a - b| := by
        by_contra! hle
        simp [ENNReal.ofReal_of_nonpos hle] at hab_lt
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hab_lt
    obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ I, ∃ v ∈ I, t < v - u := by
      rcases le_total a b with hab | hba
      · refine ⟨a, ha, b, hb, ?_⟩
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hab_abs
      · refine ⟨b, hb, a, ha, ?_⟩
        rwa [abs_of_nonneg (sub_nonneg.mpr hba)] at hab_abs
    have hvu : 0 < v - u := ht₀.trans_lt huv
    let s : ℝ := t / (v - u)
    have hs₀ : 0 ≤ s := div_nonneg ht₀ hvu.le
    have hs₁ : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one hvu).mpr huv.le)
    have hmem : (1 - s) * u + s * v ∈ I := hconv hu hv hs₁ hs₀ (by ring)
    have heq : (1 - s) * u + s * v = u + t := by
      dsimp only [s]
      field_simp [hvu.ne']
      ring
    exact ⟨u, hu, u + t, heq ▸ hmem, by linarith, by ring⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact sub_mem_errorDom_of_mem hI hx hy hxy

/-- For any $I \subseteq \mathbb{R}$, `errorDom I` is convex. -/
theorem convex_errorDom (I : Set ℝ) : Convex ℝ (errorDom I) := by
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
  have hle : a * x + b * y ≤ max x y := calc
    a * x + b * y ≤ a * max x y + b * max x y :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) ha)
        (mul_le_mul_of_nonneg_left (le_max_right x y) hb)
    _ = (a + b) * max x y := by ring
    _ = max x y := by rw [hab, one_mul]
  refine (ENNReal.ofReal_le_ofReal hle).trans_lt ?_
  rcases le_total x y with hxy | hyx
  · simpa [max_eq_right hxy] using hy.2
  · simpa [max_eq_left hyx] using hx.2

/-- For any $I \subseteq \mathbb{R}$, `errorDom I` is order-connected. -/
theorem ordConnected_errorDom (I : Set ℝ) : Set.OrdConnected (errorDom I) :=
  ⟨fun _ hx _ hy _ hz ↦ mem_errorDom_of_le (hx.1.trans hz.1) hz.2 hy⟩

/-- If $I \subseteq \mathbb{R}$ is open, then $I - I$ is open. -/
theorem isOpen_sub_self {I : Set ℝ} (hI : IsOpen I) : IsOpen (I - I) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI x hx
  refine ⟨ε, hε, fun w hw ↦ ?_⟩
  have hwy : w + y ∈ I := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq] at hw ⊢
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hw
  simpa using Set.sub_mem_sub hwy hy

/-- If $I \subseteq \mathbb{R}$ is nonempty, then $I - I$ is nonempty. -/
theorem nonempty_sub_self {I : Set ℝ} (hne : I.Nonempty) : (I - I).Nonempty := hne.sub hne

/-- If $I \subseteq \mathbb{R}$ is convex, then $I - I$ is convex. -/
theorem convex_sub_self {I : Set ℝ} (hconv : Convex ℝ I) : Convex ℝ (I - I) := hconv.sub hconv

/-- The extended metric diameter of $I - I$ in $\mathbb{R}$ equals $2\,\mathrm{ediam}(I)$. -/
theorem ediam_sub_self (I : Set ℝ) : Metric.ediam (I - I) = 2 * Metric.ediam I := by
  refine le_antisymm ?_ ?_
  · refine Metric.ediam_le ?_
    rintro _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ _ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    have htri : |(x₁ - y₁) - (x₂ - y₂)| ≤ |x₁ - x₂| + |y₂ - y₁| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        abs_add_le (x₁ - x₂) (y₂ - y₁)
    calc
      edist (x₁ - y₁) (x₂ - y₂) = ENNReal.ofReal |(x₁ - y₁) - (x₂ - y₂)| := by
        rw [edist_dist, Real.dist_eq]
      _ ≤ ENNReal.ofReal (|x₁ - x₂| + |y₂ - y₁|) := ENNReal.ofReal_le_ofReal htri
      _ = ENNReal.ofReal |x₁ - x₂| + ENNReal.ofReal |y₂ - y₁| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ = edist x₁ x₂ + edist y₂ y₁ := by simp [edist_dist, Real.dist_eq]
      _ ≤ Metric.ediam I + Metric.ediam I :=
        add_le_add (Metric.edist_le_ediam_of_mem hx₁ hx₂) (Metric.edist_le_ediam_of_mem hy₂ hy₁)
      _ = 2 * Metric.ediam I := (two_mul _).symm
  · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    refine Metric.ediam_le fun x hx y hy ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    have hed : edist x y * 2 = edist (x - y) (y - x) := by
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        show (x - y) - (y - x) = (x - y) * 2 by ring, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_ofNat]
    exact hed ▸ Metric.edist_le_ediam_of_mem (Set.sub_mem_sub hx hy) (Set.sub_mem_sub hy hx)

/-- The extended metric diameter of $(a, \infty)$ is $\infty$. -/
@[simp]
theorem ediam_Ioi (a : ℝ) : Metric.ediam (Set.Ioi a) = ⊤ := by
  rw [Metric.ediam_eq_top_iff_unbounded, Metric.isBounded_iff]
  rintro ⟨C, hC⟩
  have h1 : a + 1 ∈ Set.Ioi a := by simp
  have h2 : a + 2 + max C 0 ∈ Set.Ioi a := by
    simp only [Set.mem_Ioi]
    linarith [le_max_right C 0]
  have hd := hC h1 h2
  rw [Real.dist_eq, show a + 1 - (a + 2 + max C 0) = -(1 + max C 0) by ring, abs_neg,
    abs_of_pos (by linarith [le_max_right C 0])] at hd
  linarith [le_max_left C 0]

/-- The extended metric diameter of $(-\infty, b)$ is $\infty$. -/
@[simp]
theorem ediam_Iio (b : ℝ) : Metric.ediam (Set.Iio b) = ⊤ := by
  rw [Metric.ediam_eq_top_iff_unbounded, Metric.isBounded_iff]
  rintro ⟨C, hC⟩
  have h1 : b - 1 ∈ Set.Iio b := by simp
  have h2 : b - 2 - max C 0 ∈ Set.Iio b := by
    simp only [Set.mem_Iio]
    linarith [le_max_right C 0]
  have hd := hC h1 h2
  rw [Real.dist_eq, show b - 1 - (b - 2 - max C 0) = 1 + max C 0 by ring,
    abs_of_pos (by linarith [le_max_right C 0])] at hd
  linarith [le_max_left C 0]

/-- The extended metric diameter of $\mathbb{R}$ is $\infty$. -/
theorem ediam_real_univ : Metric.ediam (Set.univ : Set ℝ) = ⊤ :=
  top_unique (ediam_Ioi 0 ▸ Metric.ediam_mono (Set.subset_univ _))

theorem errorDom_of_ediam_eq_top {I : Set ℝ} (hI : Metric.ediam I = ⊤) :
    errorDom I = Set.Ici 0 := by ext t; simp [hI, ENNReal.ofReal_lt_top]

theorem interiorErrorDom_of_ediam_eq_top {I : Set ℝ} (hI : Metric.ediam I = ⊤) :
    interiorErrorDom I = Set.Ioi 0 := by ext t; simp [hI, ENNReal.ofReal_lt_top]

@[simp]
theorem errorDom_Ioo (a b : ℝ) : errorDom (Set.Ioo a b) = Set.Ico 0 (b - a) := by
  ext t
  simp only [mem_errorDom_iff, Real.ediam_Ioo, Set.mem_Ico, and_congr_right_iff]
  intro ht
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt hlt)).mpr hlt⟩
  have hpos : 0 < b - a := by
    by_contra! hle
    simp [ENNReal.ofReal_of_nonpos hle] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlt

@[simp]
theorem interiorErrorDom_Ioo (a b : ℝ) : interiorErrorDom (Set.Ioo a b) = Set.Ioo 0 (b - a) := by
  ext t
  simp only [mem_interiorErrorDom_iff, Real.ediam_Ioo, Set.mem_Ioo, and_congr_right_iff]
  intro ht
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ (ENNReal.ofReal_lt_ofReal_iff (ht.trans hlt)).mpr hlt⟩
  have hpos : 0 < b - a := by
    by_contra! hle
    simp [ENNReal.ofReal_of_nonpos hle] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlt

@[simp]
theorem errorDom_Ioi (a : ℝ) : errorDom (Set.Ioi a) = Set.Ici 0 :=
  errorDom_of_ediam_eq_top (ediam_Ioi a)

@[simp]
theorem errorDom_Iio (b : ℝ) : errorDom (Set.Iio b) = Set.Ici 0 :=
  errorDom_of_ediam_eq_top (ediam_Iio b)

@[simp]
theorem errorDom_univ : errorDom (Set.univ : Set ℝ) = Set.Ici 0 :=
  errorDom_of_ediam_eq_top ediam_real_univ

@[simp]
theorem interiorErrorDom_Ioi (a : ℝ) : interiorErrorDom (Set.Ioi a) = Set.Ioi 0 :=
  interiorErrorDom_of_ediam_eq_top (ediam_Ioi a)

@[simp]
theorem interiorErrorDom_Iio (b : ℝ) : interiorErrorDom (Set.Iio b) = Set.Ioi 0 :=
  interiorErrorDom_of_ediam_eq_top (ediam_Iio b)

@[simp]
theorem interiorErrorDom_univ : interiorErrorDom (Set.univ : Set ℝ) = Set.Ioi 0 :=
  interiorErrorDom_of_ediam_eq_top ediam_real_univ

/-! ### Error function classes and power error functions -/

/-- A function $\Phi : \mathbb{R} \to \mathbb{R}$ is an error function on $I$ (`\mathscr{E}(I)`) if
it is nonnegative throughout `errorDom I`. -/
@[expose]
def IsErrorFun (I : Set ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ errorDom I, 0 ≤ Φ t

/-- An error function $\Phi$ on $I$ belongs to `\mathscr{E}_0(I)` if additionally $\Phi(0) = 0$. -/
@[expose]
def IsZeroErrorFun (I : Set ℝ) (Φ : ℝ → ℝ) : Prop :=
  IsErrorFun I Φ ∧ Φ 0 = 0

/-- Subadditivity of $\Phi : \mathbb{R} \to \mathbb{R}$ on a subset $S \subseteq \mathbb{R}$: for
all $x, y \in S$ with $x + y \in S$, $\Phi(x + y) \le \Phi(x) + \Phi(y)$. -/
@[expose]
def SubadditiveOn (Φ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → Φ (x + y) ≤ Φ x + Φ y

/-- A real function $g : \mathbb{R} \to \mathbb{R}$ is sublinear if it is subadditive and
positively homogeneous. -/
@[expose]
def IsSublinear (g : ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, g (x + y) ≤ g x + g y) ∧ (∀ c x : ℝ, 0 ≤ c → g (c * x) = c * g x)

/-- The $p$-th power error function $\Phi_p(t) = t^p$ for $t > 0$ and $\Phi_p(0) = 0$ (extended by
$0$ for $t \le 0$). -/
@[expose]
noncomputable def powerErrorFun (p t : ℝ) : ℝ :=
  if 0 < t then t ^ p else 0

theorem isErrorFun_def (I : Set ℝ) (Φ : ℝ → ℝ) :
    IsErrorFun I Φ = (∀ t ∈ errorDom I, 0 ≤ Φ t) := rfl

theorem isZeroErrorFun_def (I : Set ℝ) (Φ : ℝ → ℝ) :
    IsZeroErrorFun I Φ = (IsErrorFun I Φ ∧ Φ 0 = 0) := rfl

theorem subadditiveOn_def (Φ : ℝ → ℝ) (S : Set ℝ) :
    SubadditiveOn Φ S = (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → Φ (x + y) ≤ Φ x + Φ y) := rfl

theorem isSublinear_def (g : ℝ → ℝ) :
    IsSublinear g =
      ((∀ x y : ℝ, g (x + y) ≤ g x + g y) ∧ (∀ c x : ℝ, 0 ≤ c → g (c * x) = c * g x)) := rfl

theorem isSublinear_iff {g : ℝ → ℝ} :
    IsSublinear g ↔
      (∀ x y : ℝ, g (x + y) ≤ g x + g y) ∧ (∀ c x : ℝ, 0 ≤ c → g (c * x) = c * g x) := Iff.rfl

theorem IsSublinear.subadditive {g : ℝ → ℝ} (hg : IsSublinear g) (x y : ℝ) :
    g (x + y) ≤ g x + g y := hg.1 x y

theorem IsSublinear.map_mul_of_nonneg {g : ℝ → ℝ} (hg : IsSublinear g) {c : ℝ} (hc : 0 ≤ c)
    (x : ℝ) : g (c * x) = c * g x := hg.2 c x hc

theorem IsSublinear.map_zero {g : ℝ → ℝ} (hg : IsSublinear g) : g 0 = 0 := by
  simpa only [zero_mul] using hg.map_mul_of_nonneg le_rfl 0

theorem powerErrorFun_def (p t : ℝ) :
    powerErrorFun p t = if 0 < t then t ^ p else 0 := rfl

theorem isErrorFun_iff {I : Set ℝ} {Φ : ℝ → ℝ} :
    IsErrorFun I Φ ↔ ∀ t ∈ errorDom I, 0 ≤ Φ t := Iff.rfl

@[simp, grind =]
theorem isZeroErrorFun_iff {I : Set ℝ} {Φ : ℝ → ℝ} :
    IsZeroErrorFun I Φ ↔ IsErrorFun I Φ ∧ Φ 0 = 0 := Iff.rfl

theorem subadditiveOn_iff {Φ : ℝ → ℝ} {S : Set ℝ} :
    SubadditiveOn Φ S ↔ ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → Φ (x + y) ≤ Φ x + Φ y := Iff.rfl

theorem IsErrorFun.zero (I : Set ℝ) : IsErrorFun I 0 := fun _ _ ↦ le_rfl

theorem IsErrorFun.add {I : Set ℝ} {Φ Ψ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) (hΨ : IsErrorFun I Ψ) :
    IsErrorFun I (Φ + Ψ) := fun t ht ↦ add_nonneg (hΦ t ht) (hΨ t ht)

theorem IsErrorFun.smul {I : Set ℝ} {Φ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hΦ : IsErrorFun I Φ) :
    IsErrorFun I (c • Φ) := fun t ht ↦ mul_nonneg hc (hΦ t ht)

theorem IsErrorFun.max {I : Set ℝ} {Φ Ψ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) (hΨ : IsErrorFun I Ψ) :
    IsErrorFun I (fun t ↦ max (Φ t) (Ψ t)) :=
  fun t ht ↦ (le_min (hΦ t ht) (hΨ t ht)).trans min_le_max

theorem IsErrorFun.congr {I : Set ℝ} {Φ Ψ : ℝ → ℝ} (hΦ : IsErrorFun I Φ)
    (h : Set.EqOn Φ Ψ (errorDom I)) : IsErrorFun I Ψ := fun t ht ↦ h ht ▸ hΦ t ht

theorem IsZeroErrorFun.isErrorFun {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ) :
    IsErrorFun I Φ := hΦ.1

theorem IsZeroErrorFun.map_zero {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ) : Φ 0 = 0 :=
  hΦ.2

theorem IsZeroErrorFun.zero (I : Set ℝ) : IsZeroErrorFun I 0 := ⟨IsErrorFun.zero I, rfl⟩

theorem IsZeroErrorFun.add {I : Set ℝ} {Φ Ψ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ)
    (hΨ : IsZeroErrorFun I Ψ) : IsZeroErrorFun I (Φ + Ψ) :=
  ⟨hΦ.1.add hΨ.1, by simp [hΦ.2, hΨ.2]⟩

theorem IsZeroErrorFun.smul {I : Set ℝ} {Φ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hΦ : IsZeroErrorFun I Φ) : IsZeroErrorFun I (c • Φ) := ⟨hΦ.1.smul hc, by simp [hΦ.2]⟩

theorem IsZeroErrorFun.max {I : Set ℝ} {Φ Ψ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ)
    (hΨ : IsZeroErrorFun I Ψ) : IsZeroErrorFun I (fun t ↦ max (Φ t) (Ψ t)) :=
  ⟨hΦ.1.max hΨ.1, by simp [hΦ.2, hΨ.2]⟩

theorem IsZeroErrorFun.congr {I : Set ℝ} (hne : I.Nonempty) (hI : IsOpen I) {Φ Ψ : ℝ → ℝ}
    (hΦ : IsZeroErrorFun I Φ) (h : Set.EqOn Φ Ψ (errorDom I)) : IsZeroErrorFun I Ψ :=
  ⟨hΦ.1.congr h, (h (zero_mem_errorDom hne hI)).symm.trans hΦ.2⟩

theorem SubadditiveOn.mono {Φ : ℝ → ℝ} {S T : Set ℝ} (h : SubadditiveOn Φ T) (hST : S ⊆ T) :
    SubadditiveOn Φ S := fun x hx y hy hxy ↦ h x (hST hx) y (hST hy) (hST hxy)

theorem SubadditiveOn.congr {Φ Ψ : ℝ → ℝ} {S : Set ℝ} (h : SubadditiveOn Φ S)
    (hEq : Set.EqOn Φ Ψ S) : SubadditiveOn Ψ S := fun x hx y hy hxy ↦ by
  rw [← hEq hx, ← hEq hy, ← hEq hxy]; exact h x hx y hy hxy

@[simp]
theorem powerErrorFun_zero (p : ℝ) : powerErrorFun p 0 = 0 := by simp [powerErrorFun]

theorem powerErrorFun_of_nonpos (p : ℝ) {t : ℝ} (ht : t ≤ 0) : powerErrorFun p t = 0 :=
  ite_eq_right (not_lt_of_ge ht)

theorem powerErrorFun_of_pos (p : ℝ) {t : ℝ} (ht : 0 < t) : powerErrorFun p t = t ^ p :=
  ite_eq_left ht

theorem powerErrorFun_nonneg (p t : ℝ) : 0 ≤ powerErrorFun p t := by
  rw [powerErrorFun]
  split_ifs with ht
  · exact Real.rpow_nonneg ht.le p
  · exact le_rfl

theorem isErrorFun_powerErrorFun (I : Set ℝ) (p : ℝ) : IsErrorFun I (powerErrorFun p) :=
  fun t _ ↦ powerErrorFun_nonneg p t

theorem isZeroErrorFun_powerErrorFun (I : Set ℝ) (p : ℝ) : IsZeroErrorFun I (powerErrorFun p) :=
  ⟨isErrorFun_powerErrorFun I p, powerErrorFun_zero p⟩

/-- For $p \ge 0$, `powerErrorFun p` is monotone increasing on $[0, \infty)$. -/
theorem monotoneOn_powerErrorFun_of_nonneg {p : ℝ} (hp : 0 ≤ p) :
    MonotoneOn (powerErrorFun p) (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · rw [powerErrorFun_zero]
    exact powerErrorFun_nonneg p y
  · rw [powerErrorFun_of_pos p hx_pos, powerErrorFun_of_pos p (hx_pos.trans_le hxy)]
    exact Real.rpow_le_rpow hx_pos.le hxy hp

/-- For $p \le 0$, `powerErrorFun p` is antitone (decreasing) on $(0, \infty)$. -/
theorem antitoneOn_powerErrorFun_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    AntitoneOn (powerErrorFun p) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [powerErrorFun_of_pos p hx, powerErrorFun_of_pos p hy]
  exact Real.rpow_le_rpow_of_nonpos hx hxy hp

/-- For $p \in [0, 1]$, `powerErrorFun p` is subadditive on $[0, \infty)$. -/
theorem subadditiveOn_powerErrorFun_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    SubadditiveOn (powerErrorFun p) (Set.Ici 0) := by
  intro x hx y hy _
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · simp [powerErrorFun_zero]
  · rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hy_pos
    · simp [powerErrorFun_zero]
    · rw [powerErrorFun_of_pos p hx_pos, powerErrorFun_of_pos p hy_pos,
        powerErrorFun_of_pos p (add_pos hx_pos hy_pos)]
      exact Real.rpow_add_le_add_rpow hx_pos.le hy_pos.le hp.1 hp.2

/-! ### Approximate monotonicity, Hölder continuity, convexity, and affinity -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is $\Phi$-monotone on $I$ (`\mathscr{M}_\Phi(I)`) if
$f(x) \le f(y) + \Phi(y - x)$ for all $x, y \in I$ with $x \le y$. -/
@[expose]
def IsPhiMonotoneOn (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≤ y → f x ≤ f y + Φ (y - x)

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is $\Phi$-Hölder on $I$ (`\mathscr{H}_\Phi(I)`) if
$|f(x) - f(y)| \le \Phi(|x - y|)$ for all $x, y \in I$. -/
@[expose]
def IsPhiHolderOn (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ Φ |x - y|

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is $\Phi$-convex on $I$ (`\mathscr{C}_\Phi(I)`) if
for all $x, y \in I$ and $t \in [0, 1]$,
$f(tx + (1 - t)y) \le tf(x) + (1 - t)f(y) + t\Phi((1 - t)|x - y|) + (1 - t)\Phi(t|x - y|)$. -/
@[expose]
def IsPhiConvexOn (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    f (t * x + (1 - t) * y) ≤
      t * f x + (1 - t) * f y + t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|)

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is $\Phi$-affine on $I$ (`\mathscr{A}_\Phi(I)`) if
for all $x, y \in I$ and $t \in [0, 1]$,
$|f(tx + (1 - t)y) - tf(x) - (1 - t)f(y)| \le t\Phi((1 - t)|x - y|) + (1 - t)\Phi(t|x - y|)$. -/
@[expose]
def IsPhiAffineOn (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y| ≤
      t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|)

theorem isPhiMonotoneOn_def (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsPhiMonotoneOn Φ I f = (∀ x ∈ I, ∀ y ∈ I, x ≤ y → f x ≤ f y + Φ (y - x)) := rfl

theorem isPhiHolderOn_def (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsPhiHolderOn Φ I f = (∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ Φ |x - y|) := rfl

theorem isPhiConvexOn_def (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsPhiConvexOn Φ I f =
      (∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f (t * x + (1 - t) * y) ≤
          t * f x + (1 - t) * f y + t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|)) := rfl

theorem isPhiAffineOn_def (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsPhiAffineOn Φ I f =
      (∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y| ≤
          t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|)) := rfl

theorem isPhiMonotoneOn_iff {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsPhiMonotoneOn Φ I f ↔ ∀ x ∈ I, ∀ y ∈ I, x ≤ y → f x ≤ f y + Φ (y - x) := Iff.rfl

theorem isPhiHolderOn_iff {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsPhiHolderOn Φ I f ↔ ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ Φ |x - y| := Iff.rfl

theorem isPhiConvexOn_iff {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsPhiConvexOn Φ I f ↔
      ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f (t * x + (1 - t) * y) ≤
          t * f x + (1 - t) * f y + t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|) :=
  Iff.rfl

theorem isPhiAffineOn_iff {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsPhiAffineOn Φ I f ↔
      ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y| ≤
          t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|) :=
  Iff.rfl

theorem IsPhiMonotoneOn.congr {Φ Ψ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ} (hI : IsOpen I)
    (hf : IsPhiMonotoneOn Φ I f) (hΦ : Set.EqOn Φ Ψ (errorDom I)) (hfg : Set.EqOn f g I) :
    IsPhiMonotoneOn Ψ I g := by
  intro x hx y hy hxy
  rw [← hfg hx, ← hfg hy, ← hΦ (sub_mem_errorDom_of_mem hI hx hy hxy)]
  exact hf x hx y hy hxy

theorem IsPhiMonotoneOn.mono_error {Φ Ψ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} (hI : IsOpen I)
    (hf : IsPhiMonotoneOn Φ I f) (hΦΨ : ∀ s ∈ errorDom I, Φ s ≤ Ψ s) :
    IsPhiMonotoneOn Ψ I f :=
  fun x hx y hy hxy ↦
    (hf x hx y hy hxy).trans (by linarith [hΦΨ (y - x) (sub_mem_errorDom_of_mem hI hx hy hxy)])

theorem IsPhiHolderOn.congr {Φ Ψ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ} (hI : IsOpen I)
    (hf : IsPhiHolderOn Φ I f) (hΦ : Set.EqOn Φ Ψ (errorDom I)) (hfg : Set.EqOn f g I) :
    IsPhiHolderOn Ψ I g := by
  intro x hx y hy
  rw [← hfg hx, ← hfg hy, ← hΦ (abs_sub_mem_errorDom_of_mem hI hx hy)]
  exact hf x hx y hy

theorem IsPhiHolderOn.mono_error {Φ Ψ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} (hI : IsOpen I)
    (hf : IsPhiHolderOn Φ I f) (hΦΨ : ∀ s ∈ errorDom I, Φ s ≤ Ψ s) :
    IsPhiHolderOn Ψ I f :=
  fun x hx y hy ↦ (hf x hx y hy).trans (hΦΨ |x - y| (abs_sub_mem_errorDom_of_mem hI hx hy))

theorem IsPhiConvexOn.congr {Φ Ψ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ} (hI : IsOpen I)
    (hconv : Convex ℝ I) (hf : IsPhiConvexOn Φ I f) (hΦ : Set.EqOn Φ Ψ (errorDom I))
    (hfg : Set.EqOn f g I) : IsPhiConvexOn Ψ I g := by
  intro x hx y hy t ht
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hmem : t * x + (1 - t) * y ∈ I := hconv hx hy ht.1 ht'.1 (add_sub_cancel _ _)
  rw [← hfg hmem, ← hfg hx, ← hfg hy,
    ← hΦ (mul_abs_sub_mem_errorDom hI hx hy ht'), ← hΦ (mul_abs_sub_mem_errorDom hI hx hy ht)]
  exact hf x hx y hy t ht

theorem IsPhiConvexOn.mono_error {Φ Ψ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} (hI : IsOpen I)
    (hf : IsPhiConvexOn Φ I f) (hΦΨ : ∀ s ∈ errorDom I, Φ s ≤ Ψ s) :
    IsPhiConvexOn Ψ I f := by
  intro x hx y hy t ht
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have h1 := mul_le_mul_of_nonneg_left
    (hΦΨ _ (mul_abs_sub_mem_errorDom hI hx hy ht')) ht.1
  have h2 := mul_le_mul_of_nonneg_left
    (hΦΨ _ (mul_abs_sub_mem_errorDom hI hx hy ht)) ht'.1
  linarith [hf x hx y hy t ht]

theorem IsPhiAffineOn.congr {Φ Ψ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ} (hI : IsOpen I)
    (hconv : Convex ℝ I) (hf : IsPhiAffineOn Φ I f) (hΦ : Set.EqOn Φ Ψ (errorDom I))
    (hfg : Set.EqOn f g I) : IsPhiAffineOn Ψ I g := by
  intro x hx y hy t ht
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hmem : t * x + (1 - t) * y ∈ I := hconv hx hy ht.1 ht'.1 (add_sub_cancel _ _)
  rw [← hfg hmem, ← hfg hx, ← hfg hy,
    ← hΦ (mul_abs_sub_mem_errorDom hI hx hy ht'), ← hΦ (mul_abs_sub_mem_errorDom hI hx hy ht)]
  exact hf x hx y hy t ht

theorem IsPhiAffineOn.mono_error {Φ Ψ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} (hI : IsOpen I)
    (hf : IsPhiAffineOn Φ I f) (hΦΨ : ∀ s ∈ errorDom I, Φ s ≤ Ψ s) :
    IsPhiAffineOn Ψ I f := by
  intro x hx y hy t ht
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have h1 := mul_le_mul_of_nonneg_left
    (hΦΨ _ (mul_abs_sub_mem_errorDom hI hx hy ht')) ht.1
  have h2 := mul_le_mul_of_nonneg_left
    (hΦΨ _ (mul_abs_sub_mem_errorDom hI hx hy ht)) ht'.1
  linarith [hf x hx y hy t ht]

/-- With zero error function, `IsPhiMonotoneOn 0 I f` is equivalent to `MonotoneOn f I`. -/
theorem isPhiMonotoneOn_zero_iff {I : Set ℝ} {f : ℝ → ℝ} :
    IsPhiMonotoneOn 0 I f ↔ MonotoneOn f I := by
  simp [IsPhiMonotoneOn, MonotoneOn]

/-- On a convex set $I \subseteq \mathbb{R}$, `IsPhiConvexOn 0 I f` is equivalent to
`ConvexOn ℝ I f`. -/
theorem isPhiConvexOn_zero_iff {I : Set ℝ} {f : ℝ → ℝ} (hconv : Convex ℝ I) :
    IsPhiConvexOn 0 I f ↔ ConvexOn ℝ I f := by
  refine ⟨fun hf ↦ ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun hf x hx y hy t ht ↦ ?_⟩
  · have hb_eq : b = 1 - a := by linarith
    have h := hf x hx y hy a ⟨ha, by linarith⟩
    simpa [hb_eq, smul_eq_mul] using h
  · have h := hf.2 hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
    simpa [smul_eq_mul] using h

/-- On a convex set $I \subseteq \mathbb{R}$, `IsPhiAffineOn 0 I f` is equivalent to simultaneous
convexity and concavity (`ConvexOn ℝ I f ∧ ConcaveOn ℝ I f`). -/
theorem isPhiAffineOn_zero_iff {I : Set ℝ} {f : ℝ → ℝ} (hconv : Convex ℝ I) :
    IsPhiAffineOn 0 I f ↔ ConvexOn ℝ I f ∧ ConcaveOn ℝ I f := by
  refine ⟨fun hf ↦ ⟨⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩,
      ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩, fun ⟨hcvx, hccv⟩ x hx y hy t ht ↦ ?_⟩
  · have hb_eq : b = 1 - a := by linarith
    have h := hf x hx y hy a ⟨ha, by linarith⟩
    simp only [Pi.zero_apply, mul_zero, add_zero, abs_nonpos_iff] at h
    simp only [hb_eq, smul_eq_mul]
    linarith
  · have hb_eq : b = 1 - a := by linarith
    have h := hf x hx y hy a ⟨ha, by linarith⟩
    simp only [Pi.zero_apply, mul_zero, add_zero, abs_nonpos_iff] at h
    simp only [hb_eq, smul_eq_mul]
    linarith
  · have h1 := hcvx.2 hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
    have h2 := hccv.2 hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
    simp only [smul_eq_mul] at h1 h2
    simp only [Pi.zero_apply, mul_zero, add_zero, abs_nonpos_iff]
    linarith

/-- On a convex set $I \subseteq \mathbb{R}$, `IsPhiAffineOn 0 I f` holds if and only if $f$ agrees
on $I$ with an affine linear function $x \mapsto ax + b$. -/
theorem isPhiAffineOn_zero_iff_exists_affine {I : Set ℝ} {f : ℝ → ℝ} (hconv : Convex ℝ I) :
    IsPhiAffineOn 0 I f ↔ ∃ a b : ℝ, ∀ x ∈ I, f x = a * x + b := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hlin : ∀ u ∈ I, ∀ v ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f (t * u + (1 - t) * v) = t * f u + (1 - t) * f v := by
      intro u hu v hv t ht
      have h := hf u hu v hv t ht
      simp only [Pi.zero_apply, mul_zero, add_zero, abs_nonpos_iff] at h
      linarith
    have hord : ∀ p ∈ I, ∀ q ∈ I, ∀ r ∈ I, p < q → q < r →
        (r - p) * f q = (r - q) * f p + (q - p) * f r := by
      intro p hp q hq r hr hpq hqr
      have hpr : 0 < r - p := by linarith
      let t : ℝ := (r - q) / (r - p)
      have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hpr.le, (div_le_one hpr).mpr (by linarith)⟩
      have hcomb : t * p + (1 - t) * r = q := by
        dsimp only [t]; field_simp [hpr.ne']; ring
      have heq := hlin p hp r hr t ht
      rw [hcomb] at heq
      dsimp only [t] at heq
      calc
        (r - p) * f q = (r - p) * ((r - q) / (r - p) * f p + (1 - (r - q) / (r - p)) * f r) := by
          rw [heq]
        _ = (r - q) * f p + (q - p) * f r := by field_simp [hpr.ne']; ring
    rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨0, 0, fun _ hx ↦ hx.elim⟩
    · by_cases hsub : ∃ x₁ ∈ I, x₁ ≠ x₀
      · obtain ⟨x₁, hx₁, hx₁₀⟩ := hsub
        let p : ℝ := min x₀ x₁
        let r : ℝ := max x₀ x₁
        have hp : p ∈ I := by rcases min_choice x₀ x₁ with h | h <;> simpa [p, h]
        have hr : r ∈ I := by rcases max_choice x₀ x₁ with h | h <;> simpa [r, h]
        have hpr : p < r := min_lt_max.mpr hx₁₀.symm
        have hpr_ne : r - p ≠ 0 := sub_ne_zero.mpr hpr.ne'
        let a : ℝ := (f r - f p) / (r - p)
        let b : ℝ := f p - a * p
        have hfp : f p = a * p + b := by simp [b]
        have hfr : f r = a * r + b := by dsimp only [a, b]; field_simp [hpr_ne]; ring
        refine ⟨a, b, fun x hx ↦ ?_⟩
        rcases lt_trichotomy x p with hxp | rfl | hpx
        · have h := hord x hx p hp r hr hxp hpr
          rw [hfp, hfr] at h; apply mul_left_cancel₀ hpr_ne; linarith
        · exact hfp
        · rcases lt_trichotomy x r with hxr | rfl | hrx
          · have h := hord p hp x hx r hr hpx hxr
            rw [hfp, hfr] at h; apply mul_left_cancel₀ hpr_ne; linarith
          · exact hfr
          · have h := hord p hp r hr x hx hpr hrx
            rw [hfp, hfr] at h; apply mul_left_cancel₀ hpr_ne; linarith
      · push Not at hsub
        refine ⟨0, f x₀, fun x hx ↦ ?_⟩
        rw [hsub x hx]; ring
  · rintro ⟨a, b, hab⟩ x hx y hy t ht
    have hmem : t * x + (1 - t) * y ∈ I :=
      hconv hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
    rw [hab _ hmem, hab x hx, hab y hy]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    rw [show a * (t * x + (1 - t) * y) + b - t * (a * x + b) - (1 - t) * (a * y + b) = 0 by ring,
      abs_zero]

/-! ### Slope functions and the `Φ*` transformation -/

/-- A function $\varphi : \mathbb{R} \to \mathbb{R}$ is a $\Phi$-slope function for $f$ on $I$ if
$f(u) + (x - u)\varphi(u) \le f(x) + \Phi(|u - x|)$ for all $x, u \in I$. -/
@[expose]
def IsPhiSlopeOn (Φ : ℝ → ℝ) (I : Set ℝ) (f φ : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ u ∈ I, f u + (x - u) * φ u ≤ f x + Φ |u - x|

/-- A function $\varphi : \mathbb{R} \to \mathbb{R}$ is an absolute $\Phi$-slope function for $f$
on $I$ if $|f(u) - f(x) - (u - x)\varphi(u)| \le \Phi(|u - x|)$ for all $x, u \in I$. -/
@[expose]
def IsAbsPhiSlopeOn (Φ : ℝ → ℝ) (I : Set ℝ) (f φ : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ u ∈ I, |f u - f x - (u - x) * φ u| ≤ Φ |u - x|

/-- The transformed error function $\Phi^*(t) = 2\Phi(t)/t$ for $0 < t < \ell(I)$ and
$\Phi^*(0) = 0$ (extended by $0$ outside `interiorErrorDom I`). -/
@[expose]
noncomputable def phiStar (Φ : ℝ → ℝ) (I : Set ℝ) (t : ℝ) : ℝ :=
  @ite ℝ (0 < t ∧ t ∈ errorDom I) (Classical.propDecidable _) (2 * Φ t / t) 0

theorem isPhiSlopeOn_def (Φ : ℝ → ℝ) (I : Set ℝ) (f φ : ℝ → ℝ) :
    IsPhiSlopeOn Φ I f φ = (∀ x ∈ I, ∀ u ∈ I, f u + (x - u) * φ u ≤ f x + Φ |u - x|) := rfl

theorem isAbsPhiSlopeOn_def (Φ : ℝ → ℝ) (I : Set ℝ) (f φ : ℝ → ℝ) :
    IsAbsPhiSlopeOn Φ I f φ = (∀ x ∈ I, ∀ u ∈ I, |f u - f x - (u - x) * φ u| ≤ Φ |u - x|) := rfl

theorem phiStar_def (Φ : ℝ → ℝ) (I : Set ℝ) (t : ℝ) :
    phiStar Φ I t =
      @ite ℝ (0 < t ∧ t ∈ errorDom I) (Classical.propDecidable _) (2 * Φ t / t) 0 := rfl

theorem isPhiSlopeOn_iff {Φ : ℝ → ℝ} {I : Set ℝ} {f φ : ℝ → ℝ} :
    IsPhiSlopeOn Φ I f φ ↔ ∀ x ∈ I, ∀ u ∈ I, f u + (x - u) * φ u ≤ f x + Φ |u - x| := Iff.rfl

theorem isAbsPhiSlopeOn_iff {Φ : ℝ → ℝ} {I : Set ℝ} {f φ : ℝ → ℝ} :
    IsAbsPhiSlopeOn Φ I f φ ↔ ∀ x ∈ I, ∀ u ∈ I, |f u - f x - (u - x) * φ u| ≤ Φ |u - x| :=
  Iff.rfl

/-- Every absolute $\Phi$-slope function for $f$ on $I$ is a $\Phi$-slope function for $f$ on
$I$. -/
theorem IsAbsPhiSlopeOn.isPhiSlopeOn {Φ : ℝ → ℝ} {I : Set ℝ} {f φ : ℝ → ℝ}
    (h : IsAbsPhiSlopeOn Φ I f φ) : IsPhiSlopeOn Φ I f φ := by
  intro x hx u hu
  have habs := (le_abs_self _).trans (h x hx u hu)
  linarith

/-- Negating both $f$ and $\varphi$ preserves `IsAbsPhiSlopeOn`. -/
theorem IsAbsPhiSlopeOn.neg {Φ : ℝ → ℝ} {I : Set ℝ} {f φ : ℝ → ℝ}
    (h : IsAbsPhiSlopeOn Φ I f φ) : IsAbsPhiSlopeOn Φ I (-f) (-φ) := by
  intro x hx u hu
  simpa only [Pi.neg_apply, show -f u - -f x - (u - x) * -φ u = -(f u - f x - (u - x) * φ u) by
    ring, abs_neg] using h x hx u hu

theorem isAbsPhiSlopeOn_iff_isPhiSlopeOn_and_neg {Φ : ℝ → ℝ} {I : Set ℝ} {f φ : ℝ → ℝ} :
    IsAbsPhiSlopeOn Φ I f φ ↔ IsPhiSlopeOn Φ I f φ ∧ IsPhiSlopeOn Φ I (-f) (-φ) := by
  refine ⟨fun h ↦ ⟨h.isPhiSlopeOn, h.neg.isPhiSlopeOn⟩, fun ⟨h1, h2⟩ x hx u hu ↦ ?_⟩
  rw [abs_le]
  have hp := h1 x hx u hu
  have hn := h2 x hx u hu
  simp only [Pi.neg_apply] at hn
  constructor <;> linarith

@[simp]
theorem phiStar_zero (Φ : ℝ → ℝ) (I : Set ℝ) : phiStar Φ I 0 = 0 := by
  rw [phiStar]
  exact ite_eq_right (fun h ↦ lt_irrefl 0 h.1)

theorem phiStar_of_nonpos (Φ : ℝ → ℝ) (I : Set ℝ) {t : ℝ} (ht : t ≤ 0) : phiStar Φ I t = 0 := by
  rw [phiStar]
  exact ite_eq_right (fun h ↦ not_lt_of_ge ht h.1)

theorem phiStar_of_notMem_errorDom (Φ : ℝ → ℝ) {I : Set ℝ} {t : ℝ} (ht : t ∉ errorDom I) :
    phiStar Φ I t = 0 := by
  rw [phiStar]
  exact ite_eq_right (fun h ↦ ht h.2)

theorem phiStar_of_pos {Φ : ℝ → ℝ} {I : Set ℝ} {t : ℝ} (ht₀ : 0 < t) (ht : t ∈ errorDom I) :
    phiStar Φ I t = 2 * Φ t / t := by
  rw [phiStar]
  exact ite_eq_left ⟨ht₀, ht⟩

theorem phiStar_of_mem_interiorErrorDom {Φ : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ interiorErrorDom I) : phiStar Φ I t = 2 * Φ t / t :=
  phiStar_of_pos ht.1 (interiorErrorDom_subset_errorDom I ht)

/-- If $\Phi$ is an error function on $I$, then `phiStar Φ I` belongs to `IsZeroErrorFun I`. -/
theorem isZeroErrorFun_phiStar {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) :
    IsZeroErrorFun I (phiStar Φ I) := by
  refine ⟨fun t _ ↦ ?_, phiStar_zero Φ I⟩
  rw [phiStar]
  split_ifs with h
  · exact div_nonneg (mul_nonneg zero_le_two (hΦ t h.2)) h.1.le
  · exact le_rfl

/-! ### Property $\Gamma$, $\gamma$-transforms, and $\Gamma$-envelopes -/

/-- An error function $\Phi$ possesses property $\Gamma$ on $I$ (`\mathscr{E}^\Gamma(I)`) if
$\Phi(x + y) \le \Phi(x) + \frac{2x + y}{y}\Phi(y)$ for all $x, y \in \mathrm{errorDom}(I)$ with
$y > 0$ and $x + y \in \mathrm{errorDom}(I)$. -/
@[expose]
def HasPropertyGamma (Φ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ errorDom I, ∀ y ∈ errorDom I, 0 < y → x + y ∈ errorDom I →
    Φ (x + y) ≤ Φ x + ((2 * x + y) / y) * Φ y

/-- The $\gamma$-transform $\Phi^\gamma$ of $\Phi$ on $I$, equal to $0$ outside
`interiorErrorDom I` and to $\inf_{x \ge 0,\, y > 0,\, x + y = u} (\Phi(x) + \frac{2x+y}{y}\Phi(y))$
for $u \in \mathrm{interiorErrorDom}(I)$. -/
@[expose]
noncomputable def gammaTransform (Φ : ℝ → ℝ) (I : Set ℝ) (u : ℝ) : ℝ :=
  @ite ℝ (u ∈ interiorErrorDom I) (Classical.propDecidable _)
    (sInf {z : ℝ | ∃ x ∈ errorDom I, ∃ y ∈ errorDom I, 0 < y ∧ x + y = u ∧
      z = Φ x + ((2 * x + y) / y) * Φ y}) 0

/-- Iterates of `gammaTransform` starting from `gammaIter Φ I 0 = Φ`. -/
@[expose]
noncomputable def gammaIter (Φ : ℝ → ℝ) (I : Set ℝ) : ℕ → ℝ → ℝ
  | 0 => Φ
  | n + 1 => gammaTransform (gammaIter Φ I n) I

/-- The $\Gamma$-envelope $\Phi^\Gamma$ of $\Phi$ on $I$, defined on `errorDom I` as the pointwise
supremum of all error functions $\Psi \le \Phi$ on `errorDom I` satisfying `HasPropertyGamma Ψ I`
(and $0$ outside `errorDom I`). -/
@[expose]
noncomputable def gammaEnvelope (Φ : ℝ → ℝ) (I : Set ℝ) (u : ℝ) : ℝ :=
  @ite ℝ (u ∈ errorDom I) (Classical.propDecidable _)
    (sSup {z : ℝ | ∃ Ψ : ℝ → ℝ, IsErrorFun I Ψ ∧ HasPropertyGamma Ψ I ∧
      (∀ t ∈ errorDom I, Ψ t ≤ Φ t) ∧ Ψ u = z}) 0

theorem hasPropertyGamma_def (Φ : ℝ → ℝ) (I : Set ℝ) :
    HasPropertyGamma Φ I =
      (∀ x ∈ errorDom I, ∀ y ∈ errorDom I, 0 < y → x + y ∈ errorDom I →
        Φ (x + y) ≤ Φ x + ((2 * x + y) / y) * Φ y) := rfl

theorem gammaTransform_def (Φ : ℝ → ℝ) (I : Set ℝ) (u : ℝ) :
    gammaTransform Φ I u =
      @ite ℝ (u ∈ interiorErrorDom I) (Classical.propDecidable _)
        (sInf {z : ℝ | ∃ x ∈ errorDom I, ∃ y ∈ errorDom I, 0 < y ∧ x + y = u ∧
          z = Φ x + ((2 * x + y) / y) * Φ y}) 0 := rfl

theorem gammaEnvelope_def (Φ : ℝ → ℝ) (I : Set ℝ) (u : ℝ) :
    gammaEnvelope Φ I u =
      @ite ℝ (u ∈ errorDom I) (Classical.propDecidable _)
        (sSup {z : ℝ | ∃ Ψ : ℝ → ℝ, IsErrorFun I Ψ ∧ HasPropertyGamma Ψ I ∧
          (∀ t ∈ errorDom I, Ψ t ≤ Φ t) ∧ Ψ u = z}) 0 := rfl

theorem hasPropertyGamma_iff {Φ : ℝ → ℝ} {I : Set ℝ} :
    HasPropertyGamma Φ I ↔
      ∀ x ∈ errorDom I, ∀ y ∈ errorDom I, 0 < y → x + y ∈ errorDom I →
        Φ (x + y) ≤ Φ x + ((2 * x + y) / y) * Φ y := Iff.rfl

theorem hasPropertyGamma_iff_of_nonneg_pos {Φ : ℝ → ℝ} {I : Set ℝ} :
    HasPropertyGamma Φ I ↔
      ∀ x y : ℝ, 0 ≤ x → 0 < y → x + y ∈ errorDom I →
        Φ (x + y) ≤ Φ x + ((2 * x + y) / y) * Φ y := by
  refine ⟨fun h x y hx hy hxy ↦ h x (mem_errorDom_of_le hx (by linarith) hxy)
    y (mem_errorDom_of_le hy.le (by linarith) hxy) hy hxy,
    fun h x hx y _ hy hxy ↦ h x y hx.1 hy hxy⟩

theorem HasPropertyGamma.zero (I : Set ℝ) : HasPropertyGamma 0 I := by
  intro _ _ _ _ _ _; simp

theorem HasPropertyGamma.congr {Φ Ψ : ℝ → ℝ} {I : Set ℝ} (hΦ : HasPropertyGamma Φ I)
    (hEq : Set.EqOn Φ Ψ (errorDom I)) : HasPropertyGamma Ψ I := by
  intro x hx y hy hy₀ hxy
  rw [← hEq hxy, ← hEq hx, ← hEq hy]
  exact hΦ x hx y hy hy₀ hxy

private lemma gammaTransformSet_nonempty (Φ : ℝ → ℝ) {I : Set ℝ} {u : ℝ}
    (hu : u ∈ interiorErrorDom I) :
    {z : ℝ | ∃ x ∈ errorDom I, ∃ y ∈ errorDom I, 0 < y ∧ x + y = u ∧
      z = Φ x + ((2 * x + y) / y) * Φ y}.Nonempty := by
  have hu_err : u ∈ errorDom I := interiorErrorDom_subset_errorDom I hu
  have h0_err : (0 : ℝ) ∈ errorDom I := mem_errorDom_of_le le_rfl hu.1.le hu_err
  exact ⟨Φ 0 + ((2 * 0 + u) / u) * Φ u, 0, h0_err, u, hu_err, hu.1, zero_add u, rfl⟩

private lemma gammaTransformSet_bddBelow {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) (u : ℝ) :
    BddBelow {z : ℝ | ∃ x ∈ errorDom I, ∃ y ∈ errorDom I, 0 < y ∧ x + y = u ∧
      z = Φ x + ((2 * x + y) / y) * Φ y} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, y, hy, hy₀, _, rfl⟩
  have hcoef : 0 ≤ (2 * x + y) / y := div_nonneg (by linarith [hx.1]) hy₀.le
  exact add_nonneg (hΦ x hx) (mul_nonneg hcoef (hΦ y hy))

@[simp]
theorem gammaTransform_zero (Φ : ℝ → ℝ) (I : Set ℝ) : gammaTransform Φ I 0 = 0 := by
  rw [gammaTransform]; exact ite_eq_right (fun h ↦ lt_irrefl 0 h.1)

theorem gammaTransform_of_notMem_interiorErrorDom (Φ : ℝ → ℝ) {I : Set ℝ} {u : ℝ}
    (hu : u ∉ interiorErrorDom I) : gammaTransform Φ I u = 0 := by
  rw [gammaTransform]; exact ite_eq_right hu

theorem gammaTransform_of_mem_interiorErrorDom (Φ : ℝ → ℝ) {I : Set ℝ} {u : ℝ}
    (hu : u ∈ interiorErrorDom I) :
    gammaTransform Φ I u =
      sInf {z : ℝ | ∃ x ∈ errorDom I, ∃ y ∈ errorDom I, 0 < y ∧ x + y = u ∧
        z = Φ x + ((2 * x + y) / y) * Φ y} := by
  rw [gammaTransform]; exact ite_eq_left hu

theorem gammaTransform_le_add {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ)
    {x y : ℝ} (hx : x ∈ errorDom I) (hy : y ∈ errorDom I) (hy₀ : 0 < y)
    (hxy : x + y ∈ errorDom I) :
    gammaTransform Φ I (x + y) ≤ Φ x + ((2 * x + y) / y) * Φ y := by
  have hxy_int : x + y ∈ interiorErrorDom I := ⟨by linarith [hx.1], hxy.2⟩
  rw [gammaTransform_of_mem_interiorErrorDom Φ hxy_int]
  exact csInf_le (gammaTransformSet_bddBelow hΦ (x + y)) ⟨x, hx, y, hy, hy₀, rfl, rfl⟩

theorem le_gammaTransform {I : Set ℝ} (Φ : ℝ → ℝ) {u c : ℝ} (hu : u ∈ interiorErrorDom I)
    (hc : ∀ x ∈ errorDom I, ∀ y ∈ errorDom I, 0 < y → x + y = u →
      c ≤ Φ x + ((2 * x + y) / y) * Φ y) :
    c ≤ gammaTransform Φ I u := by
  rw [gammaTransform_of_mem_interiorErrorDom Φ hu]
  refine le_csInf (gammaTransformSet_nonempty Φ hu) ?_
  rintro _ ⟨x, hx, y, hy, hy₀, rfl, rfl⟩
  exact hc x hx y hy hy₀ rfl

theorem exists_lt_gammaTransform_add_of_pos {I : Set ℝ} {Φ : ℝ → ℝ} {u ε : ℝ}
    (hu : u ∈ interiorErrorDom I) (hε : 0 < ε) :
    ∃ x ∈ errorDom I, ∃ y ∈ errorDom I, 0 < y ∧ x + y = u ∧
      Φ x + ((2 * x + y) / y) * Φ y < gammaTransform Φ I u + ε := by
  have hlt : gammaTransform Φ I u < gammaTransform Φ I u + ε := lt_add_of_pos_right _ hε
  rw [gammaTransform_of_mem_interiorErrorDom Φ hu] at hlt
  obtain ⟨z, ⟨x, hx, y, hy, hy₀, hsum, rfl⟩, hz⟩ :=
    exists_lt_of_csInf_lt (gammaTransformSet_nonempty Φ hu) hlt
  exact ⟨x, hx, y, hy, hy₀, hsum, by simpa [gammaTransform_of_mem_interiorErrorDom Φ hu] using hz⟩

/-- For $\Phi \in \mathscr{E}_0(I)$, $\Phi^\gamma(u) \le \Phi(u)$ for all
$u \in \mathrm{errorDom}(I)$. -/
theorem gammaTransform_le_self {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ) {u : ℝ}
    (hu : u ∈ errorDom I) : gammaTransform Φ I u ≤ Φ u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp [hΦ.2]
  · have h0 : (0 : ℝ) ∈ errorDom I := mem_errorDom_of_le le_rfl hu.1 hu
    have h := gammaTransform_le_add hΦ.1 h0 hu hu_pos (by simpa using hu)
    simpa [hΦ.2, ne_of_gt hu_pos] using h

/-- If $\Phi$ is an error function on $I$, then `gammaTransform Φ I` belongs to
`IsZeroErrorFun I`. -/
theorem isZeroErrorFun_gammaTransform {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) :
    IsZeroErrorFun I (gammaTransform Φ I) := by
  refine ⟨fun u _ ↦ ?_, gammaTransform_zero Φ I⟩
  by_cases hu : u ∈ interiorErrorDom I
  · refine le_gammaTransform Φ hu fun x hx y hy hy₀ _ ↦ ?_
    exact add_nonneg (hΦ x hx)
      (mul_nonneg (div_nonneg (by linarith [hx.1]) hy₀.le) (hΦ y hy))
  · simp [gammaTransform_of_notMem_interiorErrorDom Φ hu]

/-- Monotonicity of `gammaTransform` with respect to pointwise dominance on `errorDom I`. -/
theorem gammaTransform_mono {I : Set ℝ} {Φ Ψ : ℝ → ℝ} (hΦ : IsErrorFun I Φ)
    (hΦΨ : ∀ t ∈ errorDom I, Φ t ≤ Ψ t) (u : ℝ) :
    gammaTransform Φ I u ≤ gammaTransform Ψ I u := by
  by_cases hu : u ∈ interiorErrorDom I
  · refine le_gammaTransform Ψ hu fun x hx y hy hy₀ hsum ↦ ?_
    have hxy : x + y ∈ errorDom I := hsum ▸ interiorErrorDom_subset_errorDom I hu
    have hcoef : 0 ≤ (2 * x + y) / y := div_nonneg (by linarith [hx.1]) hy₀.le
    calc
      gammaTransform Φ I u = gammaTransform Φ I (x + y) := by rw [hsum]
      _ ≤ Φ x + ((2 * x + y) / y) * Φ y := gammaTransform_le_add hΦ hx hy hy₀ hxy
      _ ≤ Ψ x + ((2 * x + y) / y) * Ψ y :=
        add_le_add (hΦΨ x hx) (mul_le_mul_of_nonneg_left (hΦΨ y hy) hcoef)
  · simp [gammaTransform_of_notMem_interiorErrorDom _ hu]

@[simp]
theorem gammaIter_zero (Φ : ℝ → ℝ) (I : Set ℝ) : gammaIter Φ I 0 = Φ := rfl

@[simp]
theorem gammaIter_succ (Φ : ℝ → ℝ) (I : Set ℝ) (n : ℕ) :
    gammaIter Φ I (n + 1) = gammaTransform (gammaIter Φ I n) I := rfl

theorem isZeroErrorFun_gammaIter {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ) (n : ℕ) :
    IsZeroErrorFun I (gammaIter Φ I n) := by
  induction n with
  | zero => exact hΦ
  | succ k ih => exact isZeroErrorFun_gammaTransform ih.1

theorem gammaIter_succ_le {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ) (n : ℕ) {u : ℝ}
    (hu : u ∈ errorDom I) : gammaIter Φ I (n + 1) u ≤ gammaIter Φ I n u :=
  gammaTransform_le_self (isZeroErrorFun_gammaIter hΦ n) hu

private lemma gammaEnvelopeSet_nonempty {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) (u : ℝ) :
    {z : ℝ | ∃ Ψ : ℝ → ℝ, IsErrorFun I Ψ ∧ HasPropertyGamma Ψ I ∧
      (∀ t ∈ errorDom I, Ψ t ≤ Φ t) ∧ Ψ u = z}.Nonempty :=
  ⟨0, 0, IsErrorFun.zero I, HasPropertyGamma.zero I, hΦ, rfl⟩

private lemma gammaEnvelopeSet_bddAbove {I : Set ℝ} (Φ : ℝ → ℝ) {u : ℝ} (hu : u ∈ errorDom I) :
    BddAbove {z : ℝ | ∃ Ψ : ℝ → ℝ, IsErrorFun I Ψ ∧ HasPropertyGamma Ψ I ∧
      (∀ t ∈ errorDom I, Ψ t ≤ Φ t) ∧ Ψ u = z} := by
  refine ⟨Φ u, ?_⟩
  rintro _ ⟨Ψ, _, _, hΨΦ, rfl⟩
  exact hΨΦ u hu

theorem gammaEnvelope_of_notMem_errorDom (Φ : ℝ → ℝ) {I : Set ℝ} {u : ℝ} (hu : u ∉ errorDom I) :
    gammaEnvelope Φ I u = 0 := by
  rw [gammaEnvelope]; exact ite_eq_right hu

theorem gammaEnvelope_of_mem_errorDom (Φ : ℝ → ℝ) {I : Set ℝ} {u : ℝ} (hu : u ∈ errorDom I) :
    gammaEnvelope Φ I u =
      sSup {z : ℝ | ∃ Ψ : ℝ → ℝ, IsErrorFun I Ψ ∧ HasPropertyGamma Ψ I ∧
        (∀ t ∈ errorDom I, Ψ t ≤ Φ t) ∧ Ψ u = z} := by
  rw [gammaEnvelope]; exact ite_eq_left hu

/-- For an error function $\Phi$ on $I$, `gammaEnvelope Φ I u ≤ Φ u` on `errorDom I`. -/
theorem gammaEnvelope_le {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) {u : ℝ}
    (hu : u ∈ errorDom I) : gammaEnvelope Φ I u ≤ Φ u := by
  rw [gammaEnvelope_of_mem_errorDom Φ hu]
  refine csSup_le (gammaEnvelopeSet_nonempty hΦ u) ?_
  rintro _ ⟨Ψ, _, _, hΨΦ, rfl⟩
  exact hΨΦ u hu

/-- Every error function $\Psi \le \Phi$ on `errorDom I` with property $\Gamma$ is bounded above by
`gammaEnvelope Φ I` on `errorDom I`. -/
theorem le_gammaEnvelope {I : Set ℝ} {Φ Ψ : ℝ → ℝ} (hΨ_err : IsErrorFun I Ψ)
    (hΨ_gamma : HasPropertyGamma Ψ I) (hΨΦ : ∀ t ∈ errorDom I, Ψ t ≤ Φ t) {u : ℝ}
    (hu : u ∈ errorDom I) : Ψ u ≤ gammaEnvelope Φ I u := by
  rw [gammaEnvelope_of_mem_errorDom Φ hu]
  exact le_csSup (gammaEnvelopeSet_bddAbove Φ hu) ⟨Ψ, hΨ_err, hΨ_gamma, hΨΦ, rfl⟩

theorem gammaEnvelope_le_iff {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) {u c : ℝ}
    (hu : u ∈ errorDom I) :
    gammaEnvelope Φ I u ≤ c ↔
      ∀ Ψ : ℝ → ℝ, IsErrorFun I Ψ → HasPropertyGamma Ψ I →
        (∀ t ∈ errorDom I, Ψ t ≤ Φ t) → Ψ u ≤ c := by
  refine ⟨fun hle Ψ hΨ_err hΨ_gamma hΨΦ ↦
      (le_gammaEnvelope hΨ_err hΨ_gamma hΨΦ hu).trans hle, fun hc ↦ ?_⟩
  rw [gammaEnvelope_of_mem_errorDom Φ hu]
  refine csSup_le (gammaEnvelopeSet_nonempty hΦ u) ?_
  rintro _ ⟨Ψ, hΨ_err, hΨ_gamma, hΨΦ, rfl⟩
  exact hc Ψ hΨ_err hΨ_gamma hΨΦ

theorem isErrorFun_gammaEnvelope {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) :
    IsErrorFun I (gammaEnvelope Φ I) :=
  fun _ hu ↦ le_gammaEnvelope (IsErrorFun.zero I) (HasPropertyGamma.zero I) hΦ hu

theorem isZeroErrorFun_gammaEnvelope {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ) :
    IsZeroErrorFun I (gammaEnvelope Φ I) := by
  refine ⟨isErrorFun_gammaEnvelope hΦ.1, ?_⟩
  by_cases h0 : (0 : ℝ) ∈ errorDom I
  · exact le_antisymm ((gammaEnvelope_le hΦ.1 h0).trans_eq hΦ.2)
      (isErrorFun_gammaEnvelope hΦ.1 0 h0)
  · exact gammaEnvelope_of_notMem_errorDom Φ h0

/-- For every error function $\Phi$ on $I$, `gammaEnvelope Φ I` possesses property $\Gamma$ on
$I$. -/
theorem hasPropertyGamma_gammaEnvelope {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) :
    HasPropertyGamma (gammaEnvelope Φ I) I := by
  intro x hx y hy hy₀ hxy
  rw [gammaEnvelope_le_iff hΦ hxy]
  intro Ψ hΨ_err hΨ_gamma hΨΦ
  have hcoef : 0 ≤ (2 * x + y) / y := div_nonneg (by linarith [hx.1]) hy₀.le
  calc
    Ψ (x + y) ≤ Ψ x + ((2 * x + y) / y) * Ψ y := hΨ_gamma x hx y hy hy₀ hxy
    _ ≤ gammaEnvelope Φ I x + ((2 * x + y) / y) * gammaEnvelope Φ I y :=
      add_le_add (le_gammaEnvelope hΨ_err hΨ_gamma hΨΦ hx)
        (mul_le_mul_of_nonneg_left (le_gammaEnvelope hΨ_err hΨ_gamma hΨΦ hy) hcoef)

/-- If $\Phi \in \mathscr{E}(I)$ already possesses property $\Gamma$, then `gammaEnvelope Φ I`
agrees with $\Phi$ on `errorDom I`. -/
theorem gammaEnvelope_eq_self_of_hasPropertyGamma {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ)
    (hΓ : HasPropertyGamma Φ I) {u : ℝ} (hu : u ∈ errorDom I) :
    gammaEnvelope Φ I u = Φ u :=
  le_antisymm (gammaEnvelope_le hΦ hu) (le_gammaEnvelope hΦ hΓ (fun _ _ ↦ le_rfl) hu)

/-! ### Lower $\Phi$-convex envelopes and local-difference $\Phi$-convexity -/

/-- The `EReal`-valued lower $\Phi$-convex envelope operator $\underline{C}_\Phi(f)(u)$ on $I$. -/
@[expose]
noncomputable def lowerPhiConvexEnvelope (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) (u : ℝ) : EReal :=
  sInf {z : EReal | ∃ x ∈ I, ∃ y ∈ I, ∃ t ∈ Set.Icc (0 : ℝ) 1, t * x + (1 - t) * y = u ∧
    z = ((t * (f x + Φ ((1 - t) * |y - x|)) + (1 - t) * (f y + Φ (t * |y - x|)) : ℝ) : EReal)}

/-- Real-valued projection `(lowerPhiConvexEnvelope Φ I f u).toReal` of the lower $\Phi$-convex
envelope, agreeing with $\underline{C}_\Phi(f)(u)$ whenever $f$ admits a $\Phi$-convex minorant on
$I$. -/
@[expose]
noncomputable def lowerPhiConvexEnvelopeReal (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (lowerPhiConvexEnvelope Φ I f u).toReal

/-- Iterates of `lowerPhiConvexEnvelopeReal Φ I` starting from `0 ↦ f`. -/
@[expose]
noncomputable def lowerPhiConvexEnvelopeIter (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => lowerPhiConvexEnvelopeReal Φ I (lowerPhiConvexEnvelopeIter Φ I f n)

/-- Local-difference $\Phi$-convexity of $f$ on $J$ relative to `errorDom I`: the $\Phi$-convexity
inequality holds for all $x, y \in J$ whose distance $|x - y|$ lies in `errorDom I`. -/
@[expose]
def IsLocalPhiConvexOn (Φ : ℝ → ℝ) (I J : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, |x - y| ∈ errorDom I → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    f (t * x + (1 - t) * y) ≤
      t * f x + (1 - t) * f y + t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|)

theorem lowerPhiConvexEnvelope_def (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) (u : ℝ) :
    lowerPhiConvexEnvelope Φ I f u =
      sInf {z : EReal | ∃ x ∈ I, ∃ y ∈ I, ∃ t ∈ Set.Icc (0 : ℝ) 1, t * x + (1 - t) * y = u ∧
        z = ((t * (f x + Φ ((1 - t) * |y - x|)) +
          (1 - t) * (f y + Φ (t * |y - x|)) : ℝ) : EReal)} := rfl

theorem lowerPhiConvexEnvelopeReal_def (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) (u : ℝ) :
    lowerPhiConvexEnvelopeReal Φ I f u = (lowerPhiConvexEnvelope Φ I f u).toReal := rfl

@[simp]
theorem lowerPhiConvexEnvelopeIter_zero (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    lowerPhiConvexEnvelopeIter Φ I f 0 = f := rfl

@[simp]
theorem lowerPhiConvexEnvelopeIter_succ (Φ : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) (n : ℕ) :
    lowerPhiConvexEnvelopeIter Φ I f (n + 1) =
      lowerPhiConvexEnvelopeReal Φ I (lowerPhiConvexEnvelopeIter Φ I f n) := rfl

theorem isLocalPhiConvexOn_def (Φ : ℝ → ℝ) (I J : Set ℝ) (f : ℝ → ℝ) :
    IsLocalPhiConvexOn Φ I J f =
      (∀ x ∈ J, ∀ y ∈ J, |x - y| ∈ errorDom I → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f (t * x + (1 - t) * y) ≤
          t * f x + (1 - t) * f y + t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|)) :=
  rfl

theorem isLocalPhiConvexOn_iff {Φ : ℝ → ℝ} {I J : Set ℝ} {f : ℝ → ℝ} :
    IsLocalPhiConvexOn Φ I J f ↔
      ∀ x ∈ J, ∀ y ∈ J, |x - y| ∈ errorDom I → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f (t * x + (1 - t) * y) ≤
          t * f x + (1 - t) * f y + t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|) :=
  Iff.rfl

theorem IsPhiConvexOn.isLocalPhiConvexOn {Φ : ℝ → ℝ} {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ J f) : IsLocalPhiConvexOn Φ I J f :=
  fun x hx y hy _ t ht ↦ hf x hx y hy t ht

/-- When `Metric.ediam I = ⊤`, `IsLocalPhiConvexOn Φ I J f` coincides with `IsPhiConvexOn Φ J f`. -/
theorem isLocalPhiConvexOn_iff_isPhiConvexOn_of_ediam_eq_top {Φ : ℝ → ℝ} {I J : Set ℝ}
    {f : ℝ → ℝ} (hI : Metric.ediam I = ⊤) :
    IsLocalPhiConvexOn Φ I J f ↔ IsPhiConvexOn Φ J f := by
  refine ⟨fun hf x hx y hy t ht ↦ hf x hx y hy ?_ t ht, fun hf ↦ hf.isLocalPhiConvexOn⟩
  rw [errorDom_of_ediam_eq_top hI]
  exact abs_nonneg _

theorem lowerPhiConvexEnvelope_le (Φ : ℝ → ℝ) {I : Set ℝ} (f : ℝ → ℝ) {x y t u : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : t * x + (1 - t) * y = u) :
    lowerPhiConvexEnvelope Φ I f u ≤
      ((t * (f x + Φ ((1 - t) * |y - x|)) + (1 - t) * (f y + Φ (t * |y - x|)) : ℝ) : EReal) :=
  sInf_le ⟨x, hx, y, hy, t, ht, hu, rfl⟩

theorem le_lowerPhiConvexEnvelope_iff (Φ : ℝ → ℝ) {I : Set ℝ} (f : ℝ → ℝ) {u : ℝ} {c : EReal} :
    c ≤ lowerPhiConvexEnvelope Φ I f u ↔
      ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1, t * x + (1 - t) * y = u →
        c ≤ ((t * (f x + Φ ((1 - t) * |y - x|)) +
          (1 - t) * (f y + Φ (t * |y - x|)) : ℝ) : EReal) := by
  rw [lowerPhiConvexEnvelope, le_sInf_iff]
  refine ⟨fun h x hx y hy t ht hu ↦ h _ ⟨x, hx, y, hy, t, ht, hu, rfl⟩, ?_⟩
  rintro h _ ⟨x, hx, y, hy, t, ht, rfl, rfl⟩
  exact h x hx y hy t ht rfl

theorem lowerPhiConvexEnvelope_le_add_zero (Φ : ℝ → ℝ) {I : Set ℝ} (f : ℝ → ℝ) {u : ℝ}
    (hu : u ∈ I) :
    lowerPhiConvexEnvelope Φ I f u ≤ ((f u + Φ 0 : ℝ) : EReal) := by
  have h := lowerPhiConvexEnvelope_le Φ f hu hu (Set.right_mem_Icc.mpr zero_le_one) (by ring)
  simpa using h

theorem lowerPhiConvexEnvelope_le_coe {Φ : ℝ → ℝ} {I : Set ℝ} (hΦ0 : Φ 0 = 0) (f : ℝ → ℝ)
    {u : ℝ} (hu : u ∈ I) :
    lowerPhiConvexEnvelope Φ I f u ≤ (f u : EReal) := by
  simpa [hΦ0] using lowerPhiConvexEnvelope_le_add_zero Φ f hu

theorem lowerPhiConvexEnvelope_lt_top (Φ : ℝ → ℝ) {I : Set ℝ} (f : ℝ → ℝ) {u : ℝ} (hu : u ∈ I) :
    lowerPhiConvexEnvelope Φ I f u < ⊤ :=
  (lowerPhiConvexEnvelope_le_add_zero Φ f hu).trans_lt (EReal.coe_lt_top _)

/-- Any $\Phi$-convex minorant $g \le f$ on $I$ lies below `lowerPhiConvexEnvelope Φ I f`
everywhere. -/
theorem coe_le_lowerPhiConvexEnvelope_of_minorant {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hg : IsPhiConvexOn Φ I g) (hgf : ∀ x ∈ I, g x ≤ f x) (u : ℝ) :
    ((g u : ℝ) : EReal) ≤ lowerPhiConvexEnvelope Φ I f u := by
  rw [le_lowerPhiConvexEnvelope_iff]
  rintro x hx y hy t ht rfl
  rw [EReal.coe_le_coe_iff]
  have h1 : t * g x ≤ t * f x := mul_le_mul_of_nonneg_left (hgf x hx) ht.1
  have h2 : (1 - t) * g y ≤ (1 - t) * f y :=
    mul_le_mul_of_nonneg_left (hgf y hy) (sub_nonneg.mpr ht.2)
  have hconv := hg x hx y hy t ht
  rw [abs_sub_comm x y] at hconv
  linarith

theorem lowerPhiConvexEnvelope_ne_bot_of_minorant {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hg : IsPhiConvexOn Φ I g) (hgf : ∀ x ∈ I, g x ≤ f x) (u : ℝ) :
    lowerPhiConvexEnvelope Φ I f u ≠ ⊥ := by
  intro hbot
  have h := coe_le_lowerPhiConvexEnvelope_of_minorant hg hgf u
  rw [hbot] at h
  exact EReal.coe_ne_bot (g u) (le_bot_iff.mp h)

/-- If $f$ admits a $\Phi$-convex minorant $g$ on $I$, then for every $u \in I$,
`lowerPhiConvexEnvelope Φ I f u` is finite and equals the coercion of
`lowerPhiConvexEnvelopeReal Φ I f u`. -/
theorem lowerPhiConvexEnvelope_eq_coe_real_of_minorant {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hg : IsPhiConvexOn Φ I g) (hgf : ∀ x ∈ I, g x ≤ f x) {u : ℝ} (hu : u ∈ I) :
    lowerPhiConvexEnvelope Φ I f u = ((lowerPhiConvexEnvelopeReal Φ I f u : ℝ) : EReal) :=
  (EReal.coe_toReal (lowerPhiConvexEnvelope_lt_top Φ f hu).ne
    (lowerPhiConvexEnvelope_ne_bot_of_minorant hg hgf u)).symm

theorem le_lowerPhiConvexEnvelopeReal_of_minorant {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hg : IsPhiConvexOn Φ I g) (hgf : ∀ x ∈ I, g x ≤ f x) {u : ℝ} (hu : u ∈ I) :
    g u ≤ lowerPhiConvexEnvelopeReal Φ I f u := by
  rw [← EReal.coe_le_coe_iff, ← lowerPhiConvexEnvelope_eq_coe_real_of_minorant hg hgf hu]
  exact coe_le_lowerPhiConvexEnvelope_of_minorant hg hgf u

theorem lowerPhiConvexEnvelopeReal_le_of_minorant {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hg : IsPhiConvexOn Φ I g) (hgf : ∀ x ∈ I, g x ≤ f x) {x y t u : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu_eq : t * x + (1 - t) * y = u) (hu : u ∈ I) :
    lowerPhiConvexEnvelopeReal Φ I f u ≤
      t * (f x + Φ ((1 - t) * |y - x|)) + (1 - t) * (f y + Φ (t * |y - x|)) := by
  rw [← EReal.coe_le_coe_iff, ← lowerPhiConvexEnvelope_eq_coe_real_of_minorant hg hgf hu]
  exact lowerPhiConvexEnvelope_le Φ f hx hy ht hu_eq

theorem lowerPhiConvexEnvelopeReal_le_self_of_minorant {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hΦ0 : Φ 0 = 0) (hg : IsPhiConvexOn Φ I g) (hgf : ∀ x ∈ I, g x ≤ f x) {u : ℝ}
    (hu : u ∈ I) : lowerPhiConvexEnvelopeReal Φ I f u ≤ f u := by
  rw [← EReal.coe_le_coe_iff, ← lowerPhiConvexEnvelope_eq_coe_real_of_minorant hg hgf hu]
  exact lowerPhiConvexEnvelope_le_coe hΦ0 f hu

theorem exists_lt_lowerPhiConvexEnvelopeReal_add_of_pos {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hg : IsPhiConvexOn Φ I g) (hgf : ∀ x ∈ I, g x ≤ f x) {u ε : ℝ} (hu : u ∈ I) (hε : 0 < ε) :
    ∃ x ∈ I, ∃ y ∈ I, ∃ t ∈ Set.Icc (0 : ℝ) 1, t * x + (1 - t) * y = u ∧
      t * (f x + Φ ((1 - t) * |y - x|)) + (1 - t) * (f y + Φ (t * |y - x|)) <
        lowerPhiConvexEnvelopeReal Φ I f u + ε := by
  have hlt : lowerPhiConvexEnvelope Φ I f u <
      ((lowerPhiConvexEnvelopeReal Φ I f u + ε : ℝ) : EReal) := by
    rw [lowerPhiConvexEnvelope_eq_coe_real_of_minorant hg hgf hu, EReal.coe_lt_coe_iff]
    linarith
  rw [lowerPhiConvexEnvelope, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨x, hx, y, hy, t, ht, hcomb, rfl⟩, hz⟩ := hlt
  exact ⟨x, hx, y, hy, t, ht, hcomb, EReal.coe_lt_coe_iff.mp hz⟩

/-! ### Concrete non-degenerate benchmark witnesses -/

/-- The quadratic function $x \mapsto x^2$ is $(t \mapsto t^2)$-affine on $(-1, 2)$. -/
theorem isPhiAffineOn_sq_Ioo :
    IsPhiAffineOn (fun t ↦ t ^ 2) (Set.Ioo (-1) 2) (fun x ↦ x ^ 2) := by
  intro x _ y _ t ht
  have hdiff : (t * x + (1 - t) * y) ^ 2 - t * x ^ 2 - (1 - t) * y ^ 2 =
      -(t * (1 - t) * (x - y) ^ 2) := by ring
  have hnonneg : 0 ≤ t * (1 - t) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
  have hrhs : t * ((1 - t) * |x - y|) ^ 2 + (1 - t) * (t * |x - y|) ^ 2 =
      t * (1 - t) * (x - y) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  rw [hdiff, abs_neg, abs_of_nonneg hnonneg, hrhs]

/-- The quadratic function $x \mapsto x^2$ is $(t \mapsto t^2)$-convex on $(-1, 2)$. -/
theorem isPhiConvexOn_sq_Ioo :
    IsPhiConvexOn (fun t ↦ t ^ 2) (Set.Ioo (-1) 2) (fun x ↦ x ^ 2) := by
  intro x hx y hy t ht
  have h := (le_abs_self _).trans (isPhiAffineOn_sq_Ioo x hx y hy t ht)
  linarith

/-- The quadratic function $x \mapsto x^2$ is not concave on $(-1, 2)$, showing that
$(t \mapsto t^2)$-affine functions need not be classically affine. -/
theorem not_concaveOn_sq_Ioo : ¬ ConcaveOn ℝ (Set.Ioo (-1 : ℝ) 2) (fun x : ℝ ↦ x ^ 2) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1) 2 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Ioo (-1) 2 := by norm_num
  have hmid := @h.2 0 h0 1 h1 (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  norm_num [smul_eq_mul] at hmid

/-- The absolute value function $x \mapsto |x|$ is $\mathrm{id}$-Hölder on $\mathbb{R}$. -/
theorem isPhiHolderOn_abs_univ : IsPhiHolderOn id Set.univ (fun x : ℝ ↦ |x|) :=
  fun x _ y _ ↦ abs_abs_sub_abs_le_abs_sub x y

/-- The absolute value function $x \mapsto |x|$ is $\mathrm{id}$-affine on $\mathbb{R}$. -/
theorem isPhiAffineOn_abs_univ : IsPhiAffineOn id Set.univ (fun x : ℝ ↦ |x|) := by
  intro x _ y _ t ht
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h1 : |(|t * x + (1 - t) * y| - |x|)| ≤ (1 - t) * |x - y| := by
    calc
      |(|t * x + (1 - t) * y| - |x|)| ≤ |t * x + (1 - t) * y - x| :=
        abs_abs_sub_abs_le_abs_sub _ _
      _ = |-(1 - t) * (x - y)| := by ring_nf
      _ = (1 - t) * |x - y| := by rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg ht']
  have h2 : |(|t * x + (1 - t) * y| - |y|)| ≤ t * |x - y| := by
    calc
      |(|t * x + (1 - t) * y| - |y|)| ≤ |t * x + (1 - t) * y - y| :=
        abs_abs_sub_abs_le_abs_sub _ _
      _ = |t * (x - y)| := by ring_nf
      _ = t * |x - y| := by rw [abs_mul, abs_of_nonneg ht.1]
  have hsplit : |t * x + (1 - t) * y| - t * |x| - (1 - t) * |y| =
      t * (|t * x + (1 - t) * y| - |x|) + (1 - t) * (|t * x + (1 - t) * y| - |y|) := by ring
  rw [hsplit]
  calc
    |t * (|t * x + (1 - t) * y| - |x|) + (1 - t) * (|t * x + (1 - t) * y| - |y|)| ≤
        |t * (|t * x + (1 - t) * y| - |x|)| + |(1 - t) * (|t * x + (1 - t) * y| - |y|)| :=
      abs_add_le _ _
    _ = t * |(|t * x + (1 - t) * y| - |x|)| + (1 - t) * |(|t * x + (1 - t) * y| - |y|)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg ht']
    _ ≤ t * id ((1 - t) * |x - y|) + (1 - t) * id (t * |x - y|) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ht.1) (mul_le_mul_of_nonneg_left h2 ht')

/-- The function $x \mapsto -|x|$ is not convex on $\mathbb{R}$, even though $x \mapsto |x|$ is
$\mathrm{id}$-affine on $\mathbb{R}$. -/
theorem not_convexOn_neg_abs_univ : ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ -|x|) := by
  intro h
  have hmid := @h.2 (-1) (Set.mem_univ (-1)) 1 (Set.mem_univ 1) (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [smul_eq_mul] at hmid

end Papers.arxiv_2012_12066

end
