module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Efficient quantization and weak covering of high dimensional cubes", arXiv:2005.07938,
   https://arxiv.org/abs/2005.07938. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_07938.BerryEsseenLimits
public import Papers.arxiv_2005_07938.Voronoi

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Exact Piecewise Coverage Formulas and Two-Sided Bounds for $\mathbb{D}_{n, \delta}$

Affine box--ball scaling, single-cell reduction of $C_d(\mathbb{D}_{n, \delta}, r)$ for all
$\delta \ge 0$, exact three-regime formulas (Theorem 3), and two-sided bounds (Lemma 2),
formalizing Sections 3.2 and 3.4 and Appendices A and B of Jack Noonan and Anatoly Zhigljavsky,
*Efficient quantization and weak covering of high dimensional cubes*, `arXiv:2005.07938`.

## Main declarations

- Scaling & symmetries: `volume_real_box_inter_closedBall`,
  `volume_real_nonnegCube_inter_closedBall`, `volume_real_adjacentCube_zero_inter_closedBall`,
  `ballCubeFraction_signFlipIsometryEquiv`, `volume_real_voronoiSpike_inter_closedBall_eq`.
- Theorem 3 (, --):
  `cubeCoverage_halfCubeDesign_eq_half_sum_voronoiSpike`,
  `cubeCoverage_halfCubeDesign_eq_half_add_voronoiSpike`, `cubeCoverage_halfCubeDesign_of_le_delta`,
  `volume_real_voronoiSpike_zero_inter_closedBall_of_ge`, `cubeCoverage_halfCubeDesign_of_mem_Icc`,
  `cubeCoverage_halfCubeDesign_of_one_add_delta_le`, `cubeCoverage_halfCubeDesign_eq_ite`.
- Lemma 2: `minAbsSector`,
  `voronoiSpikePos`, `voronoiSpikeAdj`, `volume_real_voronoiSpike_inter_closedBall_le`,
  `volume_real_voronoiSpikeAdj_inter_closedBall_le`,
  `cubeCoverage_halfCubeDesign_le_ballCubeFraction`,
  `half_add_ballCubeFraction_le_cubeCoverage_halfCubeDesign`, `cubeCoverage_halfCubeDesign_bounds`.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2005_07938

/-! ### 1. Affine Box–Ball Volume Scaling and Coordinate Isometries -/

private lemma volume_ne_top_of_subset_symmCube {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ symmCube d) : volume S ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_symmCube]; exact ENNReal.ofReal_ne_top) (measure_mono hS)

private lemma volume_real_iUnion_of_subset_symmCube {d k : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin d))} (hsub : ∀ j, S j ⊆ symmCube d)
    (hmeas : ∀ j, MeasurableSet (S j)) (hae : Pairwise (AEDisjoint volume on S)) :
    volume.real (⋃ j, S j) = ∑ j, volume.real (S j) := by
  have henn : volume (⋃ j, S j) = ∑ j, volume (S j) := by
    rw [measure_iUnion₀ hae (fun j ↦ (hmeas j).nullMeasurableSet), tsum_fintype]
  simpa only [Measure.real, ENNReal.toReal_sum fun j _ ↦ volume_ne_top_of_subset_symmCube (hsub j)]
    using congrArg ENNReal.toReal henn

private lemma volume_hyperplane_of_ofLp_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    {i : Fin d} (hv : v.ofLp i ≠ 0) :
    volume {x : EuclideanSpace ℝ (Fin d) | ⟪x - 0, v⟫ = 0} = 0 :=
  volume_hyperplane_eq_zero (fun h ↦ hv (by simpa using congrArg (fun x ↦ x.ofLp i) h)) 0

private lemma abs_signFlip_ofLp {d : ℕ} (s : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : |(signFlipIsometryEquiv s x).ofLp k| = |x.ofLp k| := by
  rw [signFlipIsometryEquiv_ofLp]; split_ifs <;> simp

private lemma norm_signFlip_sub_constVec_sq {d : ℕ} (s : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    ‖signFlipIsometryEquiv s x - constVec d δ‖ ^ 2 - ‖x - constVec d δ‖ ^ 2 =
      4 * δ * ∑ k ∈ s, x.ofLp k := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  have hterm : ∀ k : Fin d, ‖(signFlipIsometryEquiv s x - constVec d δ).ofLp k‖ ^ 2 -
      ‖(x - constVec d δ).ofLp k‖ ^ 2 = if k ∈ s then 4 * δ * x.ofLp k else 0 := fun k ↦ by
    simp only [PiLp.sub_apply, signFlipIsometryEquiv_ofLp, constVec_ofLp, Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring
  simp_rw [hterm]; simp

private lemma mem_closedBall_signFlip_of_sum_nonpos {d : ℕ} {s : Finset (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {δ r : ℝ} (hδ : 0 ≤ δ) (hsum : ∑ k ∈ s, x.ofLp k ≤ 0)
    (hx : x ∈ Metric.closedBall (constVec d δ) r) :
    signFlipIsometryEquiv s x ∈ Metric.closedBall (constVec d δ) r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  rw [← sq_le_sq₀ (norm_nonneg _) hr] at hx ⊢
  linarith [norm_signFlip_sub_constVec_sq s x δ,
    mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * δ) hsum]

private lemma mem_image_signFlip_iff {d : ℕ} (s : Finset (Fin d))
    {A : Set (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ signFlipIsometryEquiv s '' A ↔ signFlipIsometryEquiv s y ∈ A :=
  ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (signFlipIsometryEquiv_self s x).symm ▸ hx,
    fun hy ↦ ⟨signFlipIsometryEquiv s y, hy, signFlipIsometryEquiv_self s y⟩⟩

private lemma mem_symmCube_signFlip {d : ℕ} (s : Finset (Fin d)) {x : EuclideanSpace ℝ (Fin d)} :
    signFlipIsometryEquiv s x ∈ symmCube d ↔ x ∈ symmCube d := by
  have h : ∀ w ∈ symmCube d, signFlipIsometryEquiv s w ∈ symmCube d := fun w hw ↦
    mem_symmCube_iff.mpr fun i ↦ by
      obtain ⟨h1, h2⟩ := Set.mem_Icc.mp (mem_symmCube_iff.mp hw i)
      rw [signFlipIsometryEquiv_ofLp]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  exact ⟨fun hx ↦ signFlipIsometryEquiv_self s x ▸ h _ hx, h x⟩

/-- Coordinate sign reflections leave $C_{d, z, r}$ invariant. -/
theorem ballCubeFraction_signFlipIsometryEquiv {d : ℕ} (s : Finset (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeFraction (signFlipIsometryEquiv s z) r = ballCubeFraction z r := by
  let φ := signFlipIsometryEquiv s
  have hcube : φ '' symmCube d = symmCube d := by
    ext y; rw [mem_image_signFlip_iff, mem_symmCube_signFlip]
  rw [ballCubeFraction_def, ballCubeFraction_def, ← show φ '' (symmCube d ∩ Metric.closedBall z r) =
      symmCube d ∩ Metric.closedBall (φ z) r by
    rw [Set.image_inter φ.injective, hcube, φ.image_closedBall],
    volume_real_image_isometryEquiv φ ((measurableSet_symmCube d).inter measurableSet_closedBall)]

/-- Lebesgue volume of $[a, b]^m \cap \overline{B}(c, R)$ ($a < b$) via `ballCubeFraction`. -/
theorem volume_real_box_inter_closedBall {m : ℕ} {a b : ℝ} (hab : a < b)
    (c : EuclideanSpace ℝ (Fin m)) (R : ℝ) :
    volume.real ({x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x.ofLp i ∈ Set.Icc a b} ∩
        Metric.closedBall c R) =
      (b - a) ^ m * ballCubeFraction
        (WithLp.toLp 2 (fun i : Fin m ↦ (2 * c.ofLp i - (a + b)) / (b - a)))
        (2 * R / (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let s : ℝ := (b - a) / 2
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let mid := constVec m ((a + b) / 2)
  let z := WithLp.toLp 2 (fun i : Fin m ↦ (2 * c.ofLp i - (a + b)) / (b - a))
  let S : Set (EuclideanSpace ℝ (Fin m)) := symmCube m ∩ Metric.closedBall z (2 * R / (b - a))
  have hset : {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x.ofLp i ∈ Set.Icc a b} ∩
      Metric.closedBall c R = (fun w ↦ w + (-mid)) ⁻¹' (s • S) := by
    ext x
    have hmem : x + (-mid) ∈ s • S ↔ s⁻¹ • (x - mid) ∈ S := by
      rw [Set.mem_smul_set]
      exact ⟨fun ⟨y, hy, hsy⟩ ↦ (show s⁻¹ • (x - mid) = y by
          rw [sub_eq_add_neg, ← hsy, inv_smul_smul₀ hs_pos.ne']).symm ▸ hy,
        fun hx ↦ ⟨s⁻¹ • (x - mid), hx, by rw [smul_inv_smul₀ hs_pos.ne', sub_eq_add_neg]⟩⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, hmem, S, mem_symmCube_iff,
      Metric.mem_closedBall, dist_eq_norm]
    refine and_congr (forall_congr' fun i ↦ ?_) ?_
    · rw [show (s⁻¹ • (x - mid)).ofLp i = (2 * x.ofLp i - (a + b)) / (b - a) by
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mid, constVec_ofLp, s]
        field_simp [hba.ne'], Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · rw [show s⁻¹ • (x - mid) - z = s⁻¹ • (x - c) by
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mid, constVec_ofLp, z, s]
        field_simp [hba.ne']; ring, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
        inv_mul_le_iff₀ hs_pos, show s * (2 * R / (b - a)) = R by dsimp [s]; field_simp [hba.ne']]
  rw [Measure.real, hset, measure_preimage_add_right, Measure.addHaar_smul_of_nonneg volume
    hs_pos.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs_pos.le m), ballCubeFraction_def]
  dsimp only [Measure.real, S, s]; rw [div_pow]; ring

/-- $\mathrm{vol}([0, 1]^d \cap \overline{B}(\boldsymbol{\delta}, r)) =
C_{d, \boldsymbol{2\delta - 1}, 2r}$. -/
theorem volume_real_nonnegCube_inter_closedBall (d : ℕ) (δ r : ℝ) :
    volume.real (nonnegCube d ∩ Metric.closedBall (constVec d δ) r) =
      ballCubeFraction (constVec d (2 * δ - 1)) (2 * r) := by
  rw [nonnegCube_def, volume_real_box_inter_closedBall zero_lt_one (constVec d δ) r,
    show WithLp.toLp 2 (fun i : Fin d ↦ (2 * (constVec d δ).ofLp i - (0 + 1)) / (1 - 0)) =
      constVec d (2 * δ - 1) by ext i; simp [constVec_ofLp]]
  norm_num

private theorem measurableSet_adjacentCube (d : ℕ) (j : Fin d) :
    MeasurableSet (adjacentCube d j) := by
  have heq : adjacentCube d j = ((fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j) ⁻¹' Icc (-1 : ℝ) 0) ∩
      ⋂ (i : Fin d) (_ : i ≠ j), (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) ⁻¹' Icc 0 1 := by
    ext x; simp [adjacentCube_def]
  exact heq ▸ ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)).inter <|
    isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).measurableSet

/-- $\mathrm{vol}(C_1 \cap \overline{B}(\boldsymbol{\delta}, r)) =
C_{d, Z_{2\delta + 1, 2\delta - 1; d}, 2r}$ for $d \ge 1$. -/
theorem volume_real_adjacentCube_zero_inter_closedBall {d : ℕ} (hd : 1 ≤ d) (δ r : ℝ) :
    volume.real (adjacentCube d ⟨0, hd⟩ ∩ Metric.closedBall (constVec d δ) r) =
      ballCubeFraction (splitCenter d (2 * δ + 1) (2 * δ - 1)) (2 * r) := by
  let φ := signFlipIsometryEquiv ({(⟨0, hd⟩ : Fin d)} : Finset (Fin d))
  have himg_adj : φ '' adjacentCube d ⟨0, hd⟩ = nonnegCube d := by
    ext y; rw [mem_image_signFlip_iff, mem_adjacentCube_iff, mem_nonnegCube_iff]
    refine ⟨fun ⟨hy0, hyr⟩ i ↦ ?_, fun hy ↦ ⟨?_, fun i hi ↦ by simpa [φ, hi] using hy i⟩⟩
    · by_cases hi : i = ⟨0, hd⟩
      · subst hi; obtain ⟨h1, h2⟩ := Set.mem_Icc.mp hy0
        simp only [signFlipIsometryEquiv_ofLp, Finset.mem_singleton, ↓reduceIte] at h1 h2
        exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
      · simpa [φ, hi] using hyr i hi
    · obtain ⟨h1, h2⟩ := Set.mem_Icc.mp (hy ⟨0, hd⟩)
      simp only [signFlipIsometryEquiv_ofLp, Finset.mem_singleton, ↓reduceIte]
      exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  rw [← volume_real_image_isometryEquiv φ
      ((measurableSet_adjacentCube d ⟨0, hd⟩).inter measurableSet_closedBall),
    Set.image_inter φ.injective, himg_adj, φ.image_closedBall,
    show φ (constVec d δ) = splitCenter d (-δ) δ by
      ext i; simp [φ, signFlipIsometryEquiv_ofLp, constVec_ofLp, splitCenter_ofLp, Fin.ext_iff],
    nonnegCube_def, volume_real_box_inter_closedBall zero_lt_one,
    show WithLp.toLp 2 (fun i : Fin d ↦ (2 * (splitCenter d (-δ) δ).ofLp i - (0 + 1)) / (1 - 0)) =
        φ (splitCenter d (2 * δ + 1) (2 * δ - 1)) by
      ext i; simp only [splitCenter_ofLp, φ, signFlipIsometryEquiv_ofLp, Finset.mem_singleton,
        Fin.ext_iff]; split_ifs <;> ring,
    ballCubeFraction_signFlipIsometryEquiv]
  norm_num

private noncomputable def permIsometryEquiv {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun i : Fin d ↦ x.ofLp (σ i))
  invFun x := WithLp.toLp 2 (fun i : Fin d ↦ x.ofLp (σ.symm i))
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    let f (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ w.ofLp (σ i))
    have hsq : ‖f x - f y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp σ fun i ↦ ‖(x - y).ofLp i‖ ^ 2
    change dist (f x) (f y) = dist x y; rw [dist_eq_norm, dist_eq_norm,
      ← Real.sqrt_sq (norm_nonneg (f x - f y)), ← Real.sqrt_sq (norm_nonneg (x - y)), hsq]

@[simp] private lemma permIsometryEquiv_ofLp {d : ℕ} (σ : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : (permIsometryEquiv σ x).ofLp i = x.ofLp (σ i) :=
  rfl

/-- Coordinate permutation symmetry of $\mathrm{vol}(U_i \cap \overline{B}(\boldsymbol{\delta},
r))$. -/
theorem volume_real_voronoiSpike_inter_closedBall_eq (d : ℕ) (i j : Fin d) (δ r : ℝ) :
    volume.real (voronoiSpike d i ∩ Metric.closedBall (constVec d δ) r) =
      volume.real (voronoiSpike d j ∩ Metric.closedBall (constVec d δ) r) := by
  let φ := permIsometryEquiv (Equiv.swap i j)
  have hsub : ∀ a b : Fin d,
      permIsometryEquiv (Equiv.swap a b) '' voronoiSpike d a ⊆ voronoiSpike d b := by
    rintro a b _ ⟨x, hx, rfl⟩; rw [mem_voronoiSpike_iff] at hx ⊢
    refine ⟨by simpa using hx.1, fun k hkb ↦ ?_⟩
    have hk := hx.2 (Equiv.swap a b k) (fun h ↦ hkb (by simpa using congrArg (Equiv.swap a b) h))
    simpa using hk
  have hspike : φ '' voronoiSpike d i = voronoiSpike d j := Set.Subset.antisymm (hsub i j)
    (fun y hy ↦ ⟨φ y, by simpa [φ, Equiv.swap_comm] using hsub j i ⟨y, hy, rfl⟩,
      by ext k; simp [φ]⟩)
  rw [← show φ '' (voronoiSpike d i ∩ Metric.closedBall (constVec d δ) r) =
      voronoiSpike d j ∩ Metric.closedBall (constVec d δ) r by
    rw [Set.image_inter φ.injective, hspike, φ.image_closedBall,
      show φ (constVec d δ) = constVec d δ by ext k; simp [φ, constVec_ofLp]],
    volume_real_image_isometryEquiv φ
      ((measurableSet_voronoiSpike d i).inter measurableSet_closedBall)]

/-! ### 2. Single-Cell Coverage Decomposition for All $\delta \ge 0$ -/

private lemma even_card_symmDiff_fin {d : ℕ} {s t : Finset (Fin d)}
    (hs : Even s.card) (ht : Even t.card) : Even (symmDiff s t).card := by
  have hc1 := Finset.card_sdiff_add_card_inter s t
  have hc2 := Finset.inter_comm t s ▸ Finset.card_sdiff_add_card_inter t s
  have hsum : (symmDiff s t).card + 2 * (s ∩ t).card = s.card + t.card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega
  obtain ⟨a, ha⟩ := hs; obtain ⟨b, hb⟩ := ht; exact ⟨a + b - (s ∩ t).card, by omega⟩

private lemma cubeCoverage_halfCubeDesign_eq_half_cell {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) :
    cubeCoverage (halfCubeDesign d δ) r =
      (1 / 2 : ℝ) * volume.real ((nonnegCube d ∪ ⋃ j : Fin d, voronoiSpike d j) ∩
        Metric.closedBall (constVec d δ) r) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · classical
    have hne : NeZero (2 ^ (d - 1)) := ⟨pow_ne_zero (d - 1) (by norm_num)⟩
    let Z₁ := halfCubeDesign d 1
    have hunion0 : designBallUnion (halfCubeDesign d 0) r = Metric.closedBall 0 r := by
      ext x; simp only [designBallUnion_def, Set.mem_iUnion,
        show ∀ k : Fin (2 ^ (d - 1)), halfCubeDesign d 0 k = 0 from fun k ↦ by
          ext i; simp [halfCubeDesign_ofLp]]
      exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hx ↦ ⟨0, hx⟩⟩
    have hcell_img : ∀ k : Fin (2 ^ (d - 1)),
        signFlipIsometryEquiv (halfCubeNegSet d k) '' cubeVoronoiCell Z₁ 0 =
          cubeVoronoiCell Z₁ k := fun k ↦ by
      let s := halfCubeNegSet d k; let φ := signFlipIsometryEquiv s
      have h0k : φ (Z₁ 0) = Z₁ k := by ext i; simp [φ, s, Z₁, halfCubeDesign_ofLp]
      have himg_Z : ∀ x ∈ Set.range Z₁, φ x ∈ Set.range Z₁ := fun x hx ↦ by
        rw [range_halfCubeDesign hd 1] at hx ⊢; obtain ⟨t, ht, rfl⟩ := hx
        refine ⟨symmDiff t s, even_card_symmDiff_fin ht (even_card_halfCubeNegSet hd k), ?_⟩
        ext i; simp only [φ, signFlipIsometryEquiv_ofLp, Finset.mem_symmDiff]
        by_cases hit : i ∈ t <;> by_cases his : i ∈ s <;> simp [hit, his]
      ext y; rw [mem_image_signFlip_iff, cubeVoronoiCell_def, cubeVoronoiCell_def,
        Set.mem_inter_iff, Set.mem_inter_iff, mem_symmCube_signFlip, Metric.mem_voronoiCell_iff,
        Metric.mem_voronoiCell_iff]
      have hdist : ∀ u, dist (φ y) u = dist y (φ u) := fun u ↦ by
        conv_rhs => rw [← signFlipIsometryEquiv_self s y]
        exact (φ.dist_eq _ _).symm
      exact and_congr_right' ⟨fun h b hb ↦ by
          rw [← h0k, ← hdist, ← signFlipIsometryEquiv_self s b, ← hdist]
          exact h (φ b) (himg_Z b hb),
        fun h b hb ↦ by rw [hdist, h0k, hdist]; exact h (φ b) (himg_Z b hb)⟩
    let B := fun k : Fin (2 ^ (d - 1)) ↦ cubeVoronoiCell Z₁ k ∩ Metric.closedBall 0 r
    have hsum_real : volume.real (symmCube d ∩ Metric.closedBall 0 r) = ∑ k, volume.real (B k) := by
      rw [show symmCube d ∩ Metric.closedBall 0 r = ⋃ k, B k by
        simp only [B, ← Set.iUnion_inter, iUnion_cubeVoronoiCell Z₁]]
      exact volume_real_iUnion_of_subset_symmCube
        (fun k _ hx ↦ (cubeVoronoiCell_def Z₁ k ▸ hx.1).1)
        (fun k ↦ (measurableSet_cubeVoronoiCell Z₁ k).inter measurableSet_closedBall)
        (fun _ _ hkj ↦ (aeDisjoint_cubeVoronoiCell (injective_halfCubeDesign hd one_ne_zero)
          hkj).mono Set.inter_subset_left Set.inter_subset_left)
    have hBk : ∀ k, volume.real (B k) = volume.real (B 0) := fun k ↦ by
      let φ := signFlipIsometryEquiv (halfCubeNegSet d k)
      rw [← show φ '' B 0 = B k by
          dsimp [B]; rw [Set.image_inter φ.injective, hcell_img k, φ.image_closedBall,
            show φ 0 = 0 by ext i; simp [φ]],
        volume_real_image_isometryEquiv φ
          ((measurableSet_cubeVoronoiCell Z₁ 0).inter measurableSet_closedBall)]
    have hpow : (2 : ℝ) ^ d = 2 * ((2 ^ (d - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    rw [cubeCoverage_def, hunion0, hsum_real]
    simp only [hBk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [B]; rw [cubeVoronoiCell_halfCubeDesign_zero hd zero_lt_one, constVec_zero, hpow]
    field_simp [(by positivity : ((2 ^ (d - 1) : ℕ) : ℝ) ≠ 0)]
  · rw [← voronoiCoverageRatio_halfCubeDesign_zero_eq_cubeCoverage hd δ r,
      voronoiCoverageRatio_def, volume_real_cubeVoronoiCell_halfCubeDesign hd hδ_pos.ne' 0,
      cubeVoronoiCell_halfCubeDesign_zero hd hδ_pos, halfCubeDesign_zero]; ring

/-- Single-cell decomposition of $C_d(\mathbb{D}_{n, \delta}, r)$ for $d \ge 1$ and
$\delta \ge 0$. -/
theorem cubeCoverage_halfCubeDesign_eq_half_sum_voronoiSpike {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) :
    cubeCoverage (halfCubeDesign d δ) r =
      (1 / 2 : ℝ) * (volume.real (nonnegCube d ∩ Metric.closedBall (constVec d δ) r) +
        ∑ j : Fin d, volume.real (voronoiSpike d j ∩ Metric.closedBall (constVec d δ) r)) := by
  let B := Metric.closedBall (constVec d δ) r
  have hsubS : ∀ j : Fin d, voronoiSpike d j ∩ B ⊆ symmCube d := fun j ↦
    Set.inter_subset_left.trans <|
      (voronoiSpike_subset_adjacentCube d j).trans (adjacentCube_subset_symmCube d j)
  have hmeasS : ∀ j : Fin d, MeasurableSet (voronoiSpike d j ∩ B) := fun j ↦
    (measurableSet_voronoiSpike d j).inter measurableSet_closedBall
  have hae0U : AEDisjoint volume (nonnegCube d ∩ B) (⋃ j : Fin d, (voronoiSpike d j ∩ B)) := by
    change volume ((nonnegCube d ∩ B) ∩ ⋃ j : Fin d, (voronoiSpike d j ∩ B)) = 0
    rw [Set.inter_iUnion]; exact measure_iUnion_null fun j ↦
      (aeDisjoint_nonnegCube_voronoiSpike d j).mono Set.inter_subset_left Set.inter_subset_left
  have hvol_u : volume.real ((nonnegCube d ∪ ⋃ j : Fin d, voronoiSpike d j) ∩ B) =
      volume.real (nonnegCube d ∩ B) + volume.real (⋃ j : Fin d, (voronoiSpike d j ∩ B)) := by
    rw [Set.union_inter_distrib_right, Set.iUnion_inter, Measure.real,
      measure_union₀ (MeasurableSet.iUnion hmeasS).nullMeasurableSet hae0U,
      ENNReal.toReal_add
        (volume_ne_top_of_subset_symmCube (Set.inter_subset_left.trans
          (nonnegCube_subset_symmCube d)))
        (volume_ne_top_of_subset_symmCube (Set.iUnion_subset hsubS))]; rfl
  rw [cubeCoverage_halfCubeDesign_eq_half_cell hd hδ r, hvol_u,
    volume_real_iUnion_of_subset_symmCube hsubS hmeasS
      (fun _ _ hij ↦ (aeDisjoint_voronoiSpike d hij).mono
        Set.inter_subset_left Set.inter_subset_left)]

/-- Symmetric single-spike reduction of $C_d(\mathbb{D}_{n, \delta}, r)$ for $d \ge 1$ and
$\delta \ge 0$. -/
theorem cubeCoverage_halfCubeDesign_eq_half_add_voronoiSpike {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) :
    cubeCoverage (halfCubeDesign d δ) r =
      (1 / 2 : ℝ) * (volume.real (nonnegCube d ∩ Metric.closedBall (constVec d δ) r) +
        (d : ℝ) * volume.real (voronoiSpike d ⟨0, hd⟩ ∩ Metric.closedBall (constVec d δ) r)) := by
  rw [cubeCoverage_halfCubeDesign_eq_half_sum_voronoiSpike hd hδ r]
  simp [fun j ↦ volume_real_voronoiSpike_inter_closedBall_eq d j ⟨0, hd⟩ δ r]

/-! ### 3. Exact Three-Regime Representation of $C_d(\mathbb{D}_{n, \delta}, r)$ -/

/-- When $r \le \delta$, $\overline{B}(\boldsymbol{\delta}, r)$ meets $U_j$ in a null set. -/
theorem volume_real_voronoiSpike_inter_closedBall_eq_zero_of_le {d : ℕ} (j : Fin d)
    {δ r : ℝ} (hr : r ≤ δ) :
    volume.real (voronoiSpike d j ∩ Metric.closedBall (constVec d δ) r) = 0 := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hnull : volume (voronoiSpike d j ∩ Metric.closedBall (constVec d δ) r) = 0 := by
    refine measure_mono_null (t := {x | ⟪x - 0, e⟫ = 0}) (fun x ⟨hx_sp, hx_ball⟩ ↦ ?_)
      (volume_hyperplane_of_ofLp_ne_zero (i := j) (by simp [e]))
    rw [mem_voronoiSpike_iff] at hx_sp; rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball
    have hcoord : |x.ofLp j - δ| ≤ r := by
      simpa [Real.norm_eq_abs, constVec_ofLp] using
        (PiLp.norm_apply_le (x - constVec d δ) j).trans hx_ball
    change ⟪x - 0, e⟫ = 0; rw [sub_zero, EuclideanSpace.inner_single_right]; simp
    linarith [(abs_le.mp hcoord).1, hx_sp.1.2]
  simp [Measure.real, hnull]

/-- Small-radius regime $r \le \delta$: $C_d(\mathbb{D}_{n, \delta}, r) = \frac{1}{2}
C_{d, \boldsymbol{2\delta - 1}, 2r}$. -/
theorem cubeCoverage_halfCubeDesign_of_le_delta {d : ℕ} (hd : 1 ≤ d) {δ r : ℝ}
    (hδ : 0 ≤ δ) (hr : r ≤ δ) :
    cubeCoverage (halfCubeDesign d δ) r =
      (1 / 2 : ℝ) * ballCubeFraction (constVec d (2 * δ - 1)) (2 * r) := by
  rw [cubeCoverage_halfCubeDesign_eq_half_add_voronoiSpike hd hδ r,
    volume_real_voronoiSpike_inter_closedBall_eq_zero_of_le ⟨0, hd⟩ hr,
    volume_real_nonnegCube_inter_closedBall, mul_zero, add_zero]

/-- Fubini hyperplane-slice integral for $\mathrm{vol}(U_1 \cap \overline{B}(\boldsymbol{\delta},
r))$ when $d \ge 1$ and $0 \le \delta \le r$. -/
theorem volume_real_voronoiSpike_zero_inter_closedBall_of_ge {d : ℕ} (hd : 1 ≤ d)
    {δ r : ℝ} (hδ : 0 ≤ δ) (hr : δ ≤ r) :
    volume.real (voronoiSpike d ⟨0, hd⟩ ∩ Metric.closedBall (constVec d δ) r) =
      ∫ t in (0 : ℝ)..min (r - δ) 1,
        ballCubeFraction (constVec (d - 1) ((2 * δ - 1 - t) / (1 - t)))
          (2 * √(r ^ 2 - (t + δ) ^ 2) / (1 - t)) * (1 - t) ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  change volume.real (voronoiSpike (m + 1) 0 ∩ Metric.closedBall (constVec (m + 1) δ) r) =
    ∫ t in (0 : ℝ)..min (r - δ) 1,
      ballCubeFraction (constVec m ((2 * δ - 1 - t) / (1 - t)))
        (2 * √(r ^ 2 - (t + δ) ^ 2) / (1 - t)) * (1 - t) ^ m
  have hr_nn : 0 ≤ r := hδ.trans hr
  let consE : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
    (@WithLp.toLp 2 (Fin (m + 1) → ℝ)) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm ∘
      Prod.map id (@WithLp.ofLp 2 (Fin m → ℝ))
  have hmp : MeasurePreserving consE (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin (m + 1))).comp <|
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm).comp <|
        (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin m))
  have hcons_zero : ∀ (x₀ : ℝ) (y : EuclideanSpace ℝ (Fin m)), (consE (x₀, y)).ofLp 0 = x₀ :=
    fun _ _ ↦ by simp [consE, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hcons_succ : ∀ (x₀ : ℝ) (y : EuclideanSpace ℝ (Fin m)) (i : Fin m),
      (consE (x₀, y)).ofLp i.succ = y.ofLp i := fun _ _ _ ↦ by
    simp [consE, MeasurableEquiv.piFinSuccAbove_symm_apply]
  let A := voronoiSpike (m + 1) 0 ∩ Metric.closedBall (constVec (m + 1) δ) r
  have hmeasA : MeasurableSet A :=
    (measurableSet_voronoiSpike (m + 1) 0).inter measurableSet_closedBall
  let f : ℝ → ℝ≥0∞ := fun x₀ ↦ volume (Prod.mk x₀ ⁻¹' (consE ⁻¹' A))
  have hf_meas : Measurable f := measurable_measure_prodMk_left (hmp.measurable hmeasA)
  have hf_le : ∀ x₀ : ℝ, f x₀ ≤ ENNReal.ofReal ((2 : ℝ) ^ m) := fun x₀ ↦ by
    rw [← volume_symmCube m]; refine measure_mono fun y hy ↦ mem_symmCube_iff.mpr fun i ↦ ?_
    simpa [hcons_succ] using mem_symmCube_iff.mp
      (adjacentCube_subset_symmCube (m + 1) 0 (voronoiSpike_subset_adjacentCube _ 0 hy.1)) i.succ
  have hf_supp : Function.support f ⊆ Set.Icc (-1 : ℝ) 0 := fun x₀ hx₀ ↦ by
    by_contra hnot; refine hx₀ ?_
    have hemp : Prod.mk x₀ ⁻¹' (consE ⁻¹' A) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      hnot (by simpa [hcons_zero] using (mem_voronoiSpike_iff.mp hy.1).1)
    simp [f, hemp]
  let g : ℝ → ℝ := fun x₀ ↦ (f x₀).toReal
  have hg_le : ∀ x₀ : ℝ, g x₀ ≤ (2 : ℝ) ^ m := fun x₀ ↦ by
    rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hf_le x₀)
  have hvol_int : volume.real A = ∫ t in (0 : ℝ)..1, g (-t) := by
    have hprod : volume A = ∫⁻ x₀ in Set.Icc (-1 : ℝ) 0, f x₀ := by
      rw [← hmp.measure_preimage hmeasA.nullMeasurableSet,
        Measure.prod_apply (hmp.measurable hmeasA), setLIntegral_eq_of_support_subset hf_supp]
    rw [Measure.real, hprod, ← integral_toReal hf_meas.aemeasurable
      (Filter.Eventually.of_forall fun x₀ ↦ (hf_le x₀).trans_lt ENNReal.ofReal_lt_top)]
    change (∫ x₀ in Set.Icc (-1 : ℝ) 0, g x₀) = ∫ t in (0 : ℝ)..1, g (-t)
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    simp [intervalIntegral.integral_comp_neg]
  have hslice_eq : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → Prod.mk (-t) ⁻¹' (consE ⁻¹' A) =
      if t ≤ r - δ then {y : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, y.ofLp i ∈ Set.Icc t 1} ∩
        Metric.closedBall (constVec m δ) (√(r ^ 2 - (t + δ) ^ 2)) else ∅ := by
    intro t ht; obtain ⟨ht0, ht1⟩ := Set.mem_Ioo.mp ht; ext y
    have hsp_iff : consE (-t, y) ∈ voronoiSpike (m + 1) 0 ↔
        ∀ i : Fin m, y.ofLp i ∈ Set.Icc t 1 := by
      rw [mem_voronoiSpike_iff, hcons_zero, abs_of_neg (neg_lt_zero.mpr ht0), neg_neg]
      simp only [show -t ∈ Set.Icc (-1 : ℝ) 0 from Set.mem_Icc.mpr ⟨by linarith, by linarith⟩,
        true_and]
      refine ⟨fun h i ↦ by simpa [hcons_succ] using h i.succ (Fin.succ_ne_zero i), fun h k hk ↦ ?_⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk; simpa [hcons_succ] using h i
    have hnorm_iff : consE (-t, y) ∈ Metric.closedBall (constVec (m + 1) δ) r ↔
        ‖y - constVec m δ‖ ^ 2 ≤ r ^ 2 - (t + δ) ^ 2 := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr_nn,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply, hcons_zero, hcons_succ, constVec_ofLp, Real.norm_eq_abs, sq_abs]
      constructor <;> intro h <;> linarith [show (-t - δ) ^ 2 = (t + δ) ^ 2 by ring]
    simp only [Set.mem_preimage, A, Set.mem_inter_iff, hsp_iff, hnorm_iff]
    split_ifs with htr
    · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
      exact and_congr_right' <| by
        rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by nlinarith)]
    · simp only [Set.mem_empty_iff_false, iff_false, not_and]
      intro _; linarith [sq_nonneg ‖y - constVec m δ‖, show r ^ 2 - (t + δ) ^ 2 < 0 by nlinarith]
  let integrand (t : ℝ) : ℝ := ballCubeFraction (constVec m ((2 * δ - 1 - t) / (1 - t)))
    (2 * √(r ^ 2 - (t + δ) ^ 2) / (1 - t)) * (1 - t) ^ m
  have hb : 0 ≤ min (r - δ) 1 := le_min (sub_nonneg.mpr hr) zero_le_one
  have hb1 : min (r - δ) 1 ≤ 1 := min_le_right _ _
  have hint_g : IntegrableOn (fun t ↦ g (-t)) (Set.Ioc (0 : ℝ) 1) volume := by
    refine Integrable.mono' (g := fun _ : ℝ ↦ (2 : ℝ) ^ m)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hf_meas.ennreal_toReal.comp measurable_neg).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hg_le (-t)
  have htail_zero : ∫ t in Set.Ioc (min (r - δ) 1) 1, g (-t) = 0 := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    obtain ⟨ht_lo, ht1⟩ := Set.mem_Ioo.mp ht
    have htr : ¬ t ≤ r - δ := by rcases min_lt_iff.mp ht_lo with h | h <;> linarith
    have hse := hslice_eq (Set.mem_Ioo.mpr ⟨hb.trans_lt ht_lo, ht1⟩)
    simp only [htr, ↓reduceIte] at hse; simp [g, f, hse]
  have hhead_eq : ∫ t in Set.Ioc (0 : ℝ) (min (r - δ) 1), g (-t) =
      ∫ t in Set.Ioc (0 : ℝ) (min (r - δ) 1), integrand t := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    obtain ⟨ht0, ht_hi⟩ := Set.mem_Ioo.mp ht
    have htr : t ≤ r - δ := (ht_hi.trans_le (min_le_left _ _)).le
    have hse := hslice_eq (Set.mem_Ioo.mpr ⟨ht0, ht_hi.trans_le hb1⟩)
    simp only [htr, ↓reduceIte] at hse
    change volume.real (Prod.mk (-t) ⁻¹' (consE ⁻¹' A)) = integrand t
    rw [hse, volume_real_box_inter_closedBall (ht_hi.trans_le hb1),
      show WithLp.toLp 2 (fun i : Fin m ↦ (2 * (constVec m δ).ofLp i - (t + 1)) / (1 - t)) =
        constVec m ((2 * δ - 1 - t) / (1 - t)) by ext i; simp only [constVec_ofLp]; ring, mul_comm]
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (min (r - δ) 1)) (Set.Ioc (min (r - δ) 1) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
  rw [hvol_int, intervalIntegral.integral_of_le zero_le_one, ← Set.Ioc_union_Ioc_eq_Ioc hb hb1,
    setIntegral_union hdisj measurableSet_Ioc (hint_g.mono_set (Set.Ioc_subset_Ioc_right hb1))
      (hint_g.mono_set (Set.Ioc_subset_Ioc_left hb)),
    htail_zero, add_zero, hhead_eq, ← intervalIntegral.integral_of_le hb]

/-- Intermediate regime $\delta \le r \le 1 + \delta$ of Theorem 3. -/
theorem cubeCoverage_halfCubeDesign_of_mem_Icc {d : ℕ} (hd : 1 ≤ d) {δ r : ℝ}
    (hδ : 0 ≤ δ) (hr₁ : δ ≤ r) (hr₂ : r ≤ 1 + δ) :
    cubeCoverage (halfCubeDesign d δ) r =
      (1 / 2 : ℝ) * (ballCubeFraction (constVec d (2 * δ - 1)) (2 * r) +
        (d : ℝ) * ∫ t in (0 : ℝ)..(r - δ),
          ballCubeFraction (constVec (d - 1) ((2 * δ - 1 - t) / (1 - t)))
            (2 * √(r ^ 2 - (t + δ) ^ 2) / (1 - t)) * (1 - t) ^ (d - 1)) := by
  rw [cubeCoverage_halfCubeDesign_eq_half_add_voronoiSpike hd hδ r,
    volume_real_nonnegCube_inter_closedBall,
    volume_real_voronoiSpike_zero_inter_closedBall_of_ge hd hδ hr₁, min_eq_left (by linarith)]

/-- Large-radius regime $1 + \delta \le r$ of Theorem 3. -/
theorem cubeCoverage_halfCubeDesign_of_one_add_delta_le {d : ℕ} (hd : 1 ≤ d) {δ r : ℝ}
    (hδ : 0 ≤ δ) (hr : 1 + δ ≤ r) :
    cubeCoverage (halfCubeDesign d δ) r =
      (1 / 2 : ℝ) * (ballCubeFraction (constVec d (2 * δ - 1)) (2 * r) +
        (d : ℝ) * ∫ t in (0 : ℝ)..1,
          ballCubeFraction (constVec (d - 1) ((2 * δ - 1 - t) / (1 - t)))
            (2 * √(r ^ 2 - (t + δ) ^ 2) / (1 - t)) * (1 - t) ^ (d - 1)) := by
  rw [cubeCoverage_halfCubeDesign_eq_half_add_voronoiSpike hd hδ r,
    volume_real_nonnegCube_inter_closedBall,
    volume_real_voronoiSpike_zero_inter_closedBall_of_ge hd hδ (by linarith),
    min_eq_right (by linarith)]

/-- Unified three-branch exact representation of $C_d(\mathbb{D}_{n, \delta}, r)$ (`Theorem 3`). -/
theorem cubeCoverage_halfCubeDesign_eq_ite {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) :
    cubeCoverage (halfCubeDesign d δ) r =
      let main := ballCubeFraction (constVec d (2 * δ - 1)) (2 * r)
      let integrand (t : ℝ) : ℝ :=
        ballCubeFraction (constVec (d - 1) ((2 * δ - 1 - t) / (1 - t)))
          (2 * √(r ^ 2 - (t + δ) ^ 2) / (1 - t)) * (1 - t) ^ (d - 1)
      if r ≤ δ then (1 / 2 : ℝ) * main
      else if r ≤ 1 + δ then (1 / 2 : ℝ) * (main + (d : ℝ) * ∫ t in (0 : ℝ)..(r - δ), integrand t)
      else (1 / 2 : ℝ) * (main + (d : ℝ) * ∫ t in (0 : ℝ)..1, integrand t) := by
  dsimp only; split_ifs with h1 h2
  · exact cubeCoverage_halfCubeDesign_of_le_delta hd hδ h1
  · exact cubeCoverage_halfCubeDesign_of_mem_Icc hd hδ (le_of_not_ge h1) h2
  · exact cubeCoverage_halfCubeDesign_of_one_add_delta_le hd hδ (le_of_not_ge h2)

/-! ### 4. Explicit Upper and Lower Bounds on $C_d(\mathbb{D}_{n, \delta}, r)$ -/

/-- Sector $\{x \in \mathbb{R}^d : |x_j| \le |x_k| \text{ for all } k \ne j\}$. -/
def minAbsSector (d : ℕ) (j : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, k ≠ j → |x.ofLp j| ≤ |x.ofLp k|}
lemma minAbsSector_def (d : ℕ) (j : Fin d) :
    minAbsSector d j = {x | ∀ k : Fin d, k ≠ j → |x.ofLp j| ≤ |x.ofLp k|} := by rfl
@[simp, grind =] lemma mem_minAbsSector_iff {d : ℕ} {j : Fin d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ minAbsSector d j ↔ ∀ k : Fin d, k ≠ j → |x.ofLp j| ≤ |x.ofLp k| := by rfl

private lemma measurableSet_minAbsSector (d : ℕ) (j : Fin d) :
    MeasurableSet (minAbsSector d j) := by
  have heq : minAbsSector d j =
      ⋂ (k : Fin d) (_ : k ≠ j), {x : EuclideanSpace ℝ (Fin d) | |x.ofLp j| ≤ |x.ofLp k|} := by
    ext x; simp [minAbsSector_def]
  exact heq ▸ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    (isClosed_le (PiLp.continuous_apply 2 _ j).abs (PiLp.continuous_apply 2 _ k).abs).measurableSet

private lemma aeDisjoint_minAbsSector (d : ℕ) {i j : Fin d} (hij : i ≠ j) :
    AEDisjoint volume (minAbsSector d i) (minAbsSector d j) := by
  let v₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1 - EuclideanSpace.single j 1
  let v₂ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1 + EuclideanSpace.single j 1
  refine measure_mono_null (t := {x | ⟪x - 0, v₁⟫ = 0} ∪ {x | ⟪x - 0, v₂⟫ = 0})
    (fun x ⟨hxi, hxj⟩ ↦ ?_)
    (measure_union_null (volume_hyperplane_of_ofLp_ne_zero (i := i) (by simp [v₁, hij]))
      (volume_hyperplane_of_ofLp_ne_zero (i := i) (by simp [v₂, hij])))
  rcases abs_eq_abs.mp (le_antisymm (hxi j hij.symm) (hxj i hij)) with heq | hneg
  · left; change ⟪x - 0, v₁⟫ = 0; rw [sub_zero, inner_sub_right, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right]; simp [heq]
  · right; change ⟪x - 0, v₂⟫ = 0; rw [sub_zero, inner_add_right, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right]; simp; linarith

private lemma volume_real_eq_sum_inter_minAbsSector {d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hsub : A ⊆ symmCube d) (hmeas : MeasurableSet A) :
    volume.real A = ∑ j : Fin d, volume.real (minAbsSector d j ∩ A) := by
  have hunion : (⋃ j : Fin d, minAbsSector d j) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, mem_minAbsSector_iff, Set.mem_univ, iff_true]
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun k : Fin d ↦ |x.ofLp k|)
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    exact ⟨j, fun k _ ↦ hj k (Finset.mem_univ k)⟩
  conv_lhs => rw [show A = ⋃ j : Fin d, (minAbsSector d j ∩ A) by
    rw [← Set.iUnion_inter, hunion, Set.univ_inter]]
  exact volume_real_iUnion_of_subset_symmCube (fun _ ↦ Set.inter_subset_right.trans hsub)
    (fun j ↦ (measurableSet_minAbsSector d j).inter hmeas)
    (fun _ _ hij ↦ (aeDisjoint_minAbsSector d hij).mono
      Set.inter_subset_left Set.inter_subset_left)

private lemma mem_voronoiSpike_iff_adjacentCube_inter {d : ℕ} {j : Fin d}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ voronoiSpike d j ↔ x ∈ adjacentCube d j ∧ x ∈ minAbsSector d j := by
  rw [mem_voronoiSpike_iff, mem_adjacentCube_iff, mem_minAbsSector_iff]
  refine ⟨fun ⟨hxj, hsp⟩ ↦ ⟨⟨hxj, fun k hkj ↦ ⟨(abs_nonneg _).trans (hsp k hkj).1,
      (hsp k hkj).2⟩⟩, fun k hkj ↦ ?_⟩, fun ⟨⟨hxj, hrest⟩, hmin⟩ ↦ ⟨hxj, fun k hkj ↦ ?_⟩⟩
  · rw [abs_of_nonneg ((abs_nonneg _).trans (hsp k hkj).1)]; exact (hsp k hkj).1
  · have hk := hrest k hkj; have hm := hmin k hkj
    rw [abs_of_nonneg hk.1] at hm; exact ⟨hm, hk.2⟩

/-- Reflected positive-orthant spike $U_j' = C_0 \cap \mathrm{minAbsSector}(d, j)$. -/
def voronoiSpikePos (d : ℕ) (j : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  nonnegCube d ∩ minAbsSector d j
lemma voronoiSpikePos_def (d : ℕ) (j : Fin d) :
    voronoiSpikePos d j = nonnegCube d ∩ minAbsSector d j := by rfl
@[simp, grind =] lemma mem_voronoiSpikePos_iff {d : ℕ} {j : Fin d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ voronoiSpikePos d j ↔ x ∈ nonnegCube d ∧ x ∈ minAbsSector d j := by rfl

/-- Single-coordinate reflection gives $\mathrm{vol}(U_j \cap \overline{B}(\boldsymbol{\delta}, r))
\le \mathrm{vol}(U_j' \cap \overline{B}(\boldsymbol{\delta}, r))$ for $\delta \ge 0$. -/
theorem volume_real_voronoiSpike_inter_closedBall_le {d : ℕ} (j : Fin d) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : ℝ) :
    volume.real (voronoiSpike d j ∩ Metric.closedBall (constVec d δ) r) ≤
      volume.real (voronoiSpikePos d j ∩ Metric.closedBall (constVec d δ) r) := by
  let φ := signFlipIsometryEquiv ({j} : Finset (Fin d))
  have hsub : φ '' (voronoiSpike d j ∩ Metric.closedBall (constVec d δ) r) ⊆
      voronoiSpikePos d j ∩ Metric.closedBall (constVec d δ) r := by
    rintro _ ⟨x, ⟨hx_sp, hx_ball⟩, rfl⟩
    obtain ⟨hx_adj, hx_min⟩ := mem_voronoiSpike_iff_adjacentCube_inter.mp hx_sp
    rw [mem_adjacentCube_iff] at hx_adj
    refine ⟨mem_voronoiSpikePos_iff.mpr ⟨mem_nonnegCube_iff.mpr fun i ↦ ?_,
        mem_minAbsSector_iff.mpr fun k hkj ↦ ?_⟩,
      mem_closedBall_signFlip_of_sum_nonpos hδ (by simpa using hx_adj.1.2) hx_ball⟩
    · simp only [φ, signFlipIsometryEquiv_ofLp, Finset.mem_singleton]
      by_cases hij : i = j
      · subst hij; obtain ⟨h1, h2⟩ := Set.mem_Icc.mp hx_adj.1
        simp only [↓reduceIte]; exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
      · simp [hij, hx_adj.2 i hij]
    · rw [abs_signFlip_ofLp, abs_signFlip_ofLp]; exact hx_min k hkj
  rw [← volume_real_image_isometryEquiv φ
    ((measurableSet_voronoiSpike d j).inter measurableSet_closedBall)]
  exact measureReal_mono hsub
    (volume_ne_top_of_subset_symmCube fun _ hx ↦ nonnegCube_subset_symmCube d hx.1.1)

/-- Upper bound $C_d(\mathbb{D}_{n, \delta}, r) \le C_{d, \boldsymbol{2\delta - 1}, 2r}$ for
$d \ge 1$ and $\delta \ge 0$. -/
theorem cubeCoverage_halfCubeDesign_le_ballCubeFraction {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) :
    cubeCoverage (halfCubeDesign d δ) r ≤ ballCubeFraction (constVec d (2 * δ - 1)) (2 * r) := by
  let B := Metric.closedBall (constVec d δ) r
  have hsum : volume.real (nonnegCube d ∩ B) =
      ∑ j : Fin d, volume.real (voronoiSpikePos d j ∩ B) := by
    rw [volume_real_eq_sum_inter_minAbsSector hd
      (Set.inter_subset_left.trans (nonnegCube_subset_symmCube d))
      ((measurableSet_nonnegCube d).inter measurableSet_closedBall)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [voronoiSpikePos_def, Set.inter_assoc, Set.inter_left_comm]
  have hle : ∑ j : Fin d, volume.real (voronoiSpike d j ∩ B) ≤
      ∑ j : Fin d, volume.real (voronoiSpikePos d j ∩ B) :=
    Finset.sum_le_sum fun j _ ↦ volume_real_voronoiSpike_inter_closedBall_le j hδ r
  rw [cubeCoverage_halfCubeDesign_eq_half_sum_voronoiSpike hd hδ r,
    ← volume_real_nonnegCube_inter_closedBall d δ r]; linarith

/-- Adjacent-cube spike $V_j = C_{i_0} \cap \mathrm{minAbsSector}(d, j)$. -/
def voronoiSpikeAdj (d : ℕ) (i₀ j : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  adjacentCube d i₀ ∩ minAbsSector d j
lemma voronoiSpikeAdj_def (d : ℕ) (i₀ j : Fin d) :
    voronoiSpikeAdj d i₀ j = adjacentCube d i₀ ∩ minAbsSector d j := by rfl
@[simp, grind =] lemma mem_voronoiSpikeAdj_iff {d : ℕ} {i₀ j : Fin d}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ voronoiSpikeAdj d i₀ j ↔ x ∈ adjacentCube d i₀ ∧ x ∈ minAbsSector d j := by rfl

/-- Two-coordinate reflection gives $\mathrm{vol}(V_j \cap \overline{B}(\boldsymbol{\delta}, r))
\le \mathrm{vol}(U_j \cap \overline{B}(\boldsymbol{\delta}, r))$ for $\delta \ge 0$. -/
theorem volume_real_voronoiSpikeAdj_inter_closedBall_le {d : ℕ} (i₀ j : Fin d) {δ : ℝ}
    (hδ : 0 ≤ δ) (r : ℝ) :
    volume.real (voronoiSpikeAdj d i₀ j ∩ Metric.closedBall (constVec d δ) r) ≤
      volume.real (voronoiSpike d j ∩ Metric.closedBall (constVec d δ) r) := by
  by_cases hji : j = i₀
  · subst hji; rw [show voronoiSpikeAdj d j j = voronoiSpike d j by
      ext x; rw [mem_voronoiSpikeAdj_iff, mem_voronoiSpike_iff_adjacentCube_inter]]
  · let φ := signFlipIsometryEquiv ({i₀, j} : Finset (Fin d))
    have hsub : φ '' (voronoiSpikeAdj d i₀ j ∩ Metric.closedBall (constVec d δ) r) ⊆
        voronoiSpike d j ∩ Metric.closedBall (constVec d δ) r := by
      rintro _ ⟨x, ⟨hx_adj, hx_ball⟩, rfl⟩
      rw [mem_voronoiSpikeAdj_iff, mem_adjacentCube_iff] at hx_adj
      obtain ⟨⟨hx_i0, hx_rest⟩, hx_min⟩ := hx_adj
      have hx_j : x.ofLp j ∈ Set.Icc (0 : ℝ) 1 := hx_rest j hji
      have hsum_le : ∑ k ∈ ({i₀, j} : Finset (Fin d)), x.ofLp k ≤ 0 := by
        have hmin0 := hx_min i₀ (Ne.symm hji)
        rw [abs_of_nonneg hx_j.1, abs_of_nonpos hx_i0.2] at hmin0
        rw [Finset.sum_pair (Ne.symm hji)]; linarith
      refine ⟨mem_voronoiSpike_iff_adjacentCube_inter.mpr
        ⟨mem_adjacentCube_iff.mpr ⟨?_, fun k hkj ↦ ?_⟩,
          mem_minAbsSector_iff.mpr fun k hkj ↦ ?_⟩,
        mem_closedBall_signFlip_of_sum_nonpos hδ hsum_le hx_ball⟩
      · simp only [φ, signFlipIsometryEquiv_ofLp, Finset.mem_insert, Finset.mem_singleton,
          or_true, ↓reduceIte]
        exact Set.mem_Icc.mpr ⟨by linarith [hx_j.2], by linarith [hx_j.1]⟩
      · by_cases hki : k = i₀
        · subst hki; simp only [φ, signFlipIsometryEquiv_ofLp, Finset.mem_insert, true_or,
            ↓reduceIte]
          exact Set.mem_Icc.mpr ⟨by linarith [hx_i0.2], by linarith [hx_i0.1]⟩
        · simp [φ, hki, hkj, hx_rest k hki]
      · rw [abs_signFlip_ofLp, abs_signFlip_ofLp]; exact hx_min k hkj
    have hm : MeasurableSet (voronoiSpikeAdj d i₀ j ∩ Metric.closedBall (constVec d δ) r) :=
      (voronoiSpikeAdj_def d i₀ j ▸
        ((measurableSet_adjacentCube d i₀).inter (measurableSet_minAbsSector d j))).inter
        measurableSet_closedBall
    rw [← volume_real_image_isometryEquiv φ hm]
    exact measureReal_mono hsub (volume_ne_top_of_subset_symmCube fun _ hx ↦
      adjacentCube_subset_symmCube d j (voronoiSpike_subset_adjacentCube d j hx.1))

/-- Lower bound $\frac{1}{2}\bigl(C_{d, \boldsymbol{2\delta - 1}, 2r} +
C_{d, Z_{2\delta + 1, 2\delta - 1; d}, 2r}\bigr) \le C_d(\mathbb{D}_{n, \delta}, r)$ for
$d \ge 1$ and $\delta \ge 0$. -/
theorem half_add_ballCubeFraction_le_cubeCoverage_halfCubeDesign {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) :
    (1 / 2 : ℝ) * (ballCubeFraction (constVec d (2 * δ - 1)) (2 * r) +
        ballCubeFraction (splitCenter d (2 * δ + 1) (2 * δ - 1)) (2 * r)) ≤
      cubeCoverage (halfCubeDesign d δ) r := by
  let i₀ : Fin d := ⟨0, hd⟩
  let B := Metric.closedBall (constVec d δ) r
  have hsum : volume.real (adjacentCube d i₀ ∩ B) =
      ∑ j : Fin d, volume.real (voronoiSpikeAdj d i₀ j ∩ B) := by
    rw [volume_real_eq_sum_inter_minAbsSector hd
      (Set.inter_subset_left.trans (adjacentCube_subset_symmCube d i₀))
      ((measurableSet_adjacentCube d i₀).inter measurableSet_closedBall)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [voronoiSpikeAdj_def, Set.inter_assoc, Set.inter_left_comm]
  have hle : ∑ j : Fin d, volume.real (voronoiSpikeAdj d i₀ j ∩ B) ≤
      ∑ j : Fin d, volume.real (voronoiSpike d j ∩ B) :=
    Finset.sum_le_sum fun j _ ↦ volume_real_voronoiSpikeAdj_inter_closedBall_le i₀ j hδ r
  rw [cubeCoverage_halfCubeDesign_eq_half_sum_voronoiSpike hd hδ r,
    ← volume_real_nonnegCube_inter_closedBall d δ r,
    ← volume_real_adjacentCube_zero_inter_closedBall hd δ r, hsum]; linarith

/-- Combined two-sided bounds on $C_d(\mathbb{D}_{n, \delta}, r)$ (`Lemma 2`). -/
theorem cubeCoverage_halfCubeDesign_bounds {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) :
    (1 / 2 : ℝ) * (ballCubeFraction (constVec d (2 * δ - 1)) (2 * r) +
        ballCubeFraction (splitCenter d (2 * δ + 1) (2 * δ - 1)) (2 * r)) ≤
      cubeCoverage (halfCubeDesign d δ) r ∧
      cubeCoverage (halfCubeDesign d δ) r ≤
        ballCubeFraction (constVec d (2 * δ - 1)) (2 * r) :=
  ⟨half_add_ballCubeFraction_le_cubeCoverage_halfCubeDesign hd hδ r,
    cubeCoverage_halfCubeDesign_le_ballCubeFraction hd hδ r⟩

end Papers.arxiv_2005_07938
end
