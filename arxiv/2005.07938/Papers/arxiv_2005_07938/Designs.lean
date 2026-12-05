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

public import Papers.arxiv_2005_07938.Defs

import Mathlib.Data.Nat.Bitwise
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Renormalized Quantization, Weak-Coverage Radii, Covering Thickness, and Canonical Designs

Renormalized quantization error $Q_d(\mathbb{Z}_n)$, renormalized covering radius $R$ and
$(1-\gamma)$-covering radius $R_{1-\gamma}(\mathbb{Z}_n)$, optimal quantization and weak-covering
design predicates, space and normalized covering thickness, and the canonical cube designs
$\mathbb{D}_{n, \delta}^{(0)}$, $\mathbb{D}_n^{(0)}$, $\mathbb{D}^{(0)}$, and
$\mathbb{D}_{n, \delta}$ together with the shifted checkerboard lattice $D_d + \boldsymbol{1/2}$,
formalizing Sections 1.4--1.6 of Jack Noonan and Anatoly Zhigljavsky, *Efficient quantization and
weak covering of high dimensional cubes*, `arXiv:2005.07938`
(`Quant-and-weak-covering-Revision-3.tex`).

## Main declarations

- `Papers.arxiv_2005_07938.normQuantError`, `Papers.arxiv_2005_07938.normRadius`,
  `Papers.arxiv_2005_07938.weakCoverageRadius`,
  `Papers.arxiv_2005_07938.normWeakCoverageRadius`,
  `Papers.arxiv_2005_07938.IsOptimalQuantDesign`,
  `Papers.arxiv_2005_07938.IsOptimalWeakCoverageDesign`,
  `Papers.arxiv_2005_07938.spaceCoveringThickness`,
  `Papers.arxiv_2005_07938.normCoveringThickness`.
- `Papers.arxiv_2005_07938.fullCubeDesign`, `Papers.arxiv_2005_07938.stdFullCubeDesign`,
  `Papers.arxiv_2005_07938.originDesign`, `Papers.arxiv_2005_07938.halfCubeNegSet`,
  `Papers.arxiv_2005_07938.halfCubeDesign`,
  `Papers.arxiv_2005_07938.checkerboardLatticeShift`,
  `Papers.arxiv_2005_07938.range_halfCubeDesign_half_eq_symmCube_inter_checkerboardLatticeShift`.

## Source correspondence

- Section 1.4: `normQuantError`,
  `normQuantError_eq_integral_normSqDist`, `normQuantError_eq_integral_sq_normRadius_designDist`,
  `normRadius`, `weakCoverageRadius`, `normWeakCoverageRadius`, `IsOptimalQuantDesign`,
  `IsOptimalWeakCoverageDesign`.
- Section 1.5: `spaceCoveringThickness`,
  `spaceCoveringThickness_eq_mul_unitBall`, `normCoveringThickness`,
  `normCoveringThickness_eq_div_pow`, `isOptimalWeakCoverageDesign_iff_min_normCoveringThickness`.
- Section 1.6: `fullCubeDesign`, `stdFullCubeDesign`, `originDesign`,
  `halfCubeNegSet`, `halfCubeDesign`, `checkerboardLatticeShift`,
  `range_halfCubeDesign_half_eq_symmCube_inter_checkerboardLatticeShift`.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2005_07938

/-! ### 1. Renormalized Quantities, Weak-Coverage Radius, Optimality, and Thickness -/

/-- Renormalized quantization error $Q_d(\mathbb{Z}_n) = n^{2/d} \theta(\mathbb{Z}_n) / (4 d)$. -/
noncomputable def normQuantError {d n : ℕ} [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * quantError Z / (4 * (d : ℝ))
lemma normQuantError_def {d n : ℕ} [NeZero n] (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    normQuantError Z = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * quantError Z / (4 * (d : ℝ)) := by rfl
/-- Non-negativity $Q_d(\mathbb{Z}_n) \ge 0$. -/
theorem normQuantError_nonneg {d n : ℕ} [NeZero n] (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ normQuantError Z := by
  rw [normQuantError_def]
  exact div_nonneg (mul_nonneg (by positivity) (quantError_nonneg Z)) (by positivity)

/-- Renormalized covering radius $R = n^{1/d} r / (2 \sqrt{d})$. -/
noncomputable def normRadius (d n : ℕ) (r : ℝ) : ℝ :=
  (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * r / (2 * √(d : ℝ))
lemma normRadius_def (d n : ℕ) (r : ℝ) :
    normRadius d n r = (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * r / (2 * √(d : ℝ)) := by rfl
@[simp, grind =] lemma normRadius_zero (d n : ℕ) : normRadius d n 0 = 0 := by simp [normRadius_def]

/-- Expectation representation $Q_d(\mathbb{Z}_n) = \mathbb{E}_X [n^{2/d} \varrho^2(X, \mathbb{Z}_n)
/ (4 d)]$ for $X$ uniform on $[-1, 1]^d$ when $d \ge 1$. -/
theorem normQuantError_eq_integral_normSqDist {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    normQuantError Z =
      ∫ x, ((n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * designSqDist Z x / (4 * (d : ℝ)))
        ∂(uniformCubeMeasure d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h4d_ne : (4 : ℝ) * (d : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ h4d_ne
  rw [normQuantError_def, mul_div_cancel₀ _ h4d_ne, quantError_def, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_div_cancel₀ _ h4d_ne]

/-- Second-moment representation $Q_d(\mathbb{Z}_n) = \mathbb{E}_X [(n^{1/d}
\varrho(X, \mathbb{Z}_n) / (2 \sqrt{d}))^2]$ for $d \ge 1$. -/
theorem normQuantError_eq_integral_sq_normRadius_designDist {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    normQuantError Z = ∫ x, (normRadius d n (designDist Z x)) ^ 2 ∂(uniformCubeMeasure d) := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hrpow : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; norm_num; ring
  rw [normQuantError_eq_integral_normSqDist hd]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [normRadius_def, div_pow, mul_pow, mul_pow, hrpow, Real.sq_sqrt hd_nn, ← designSqDist_eq_sq]
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  field_simp [hd_ne]; ring

/-- The $(1 - \gamma)$-covering radius $r_{1 - \gamma}(\mathbb{Z}_n)$, defined for a nonempty
$n$-point design via the distribution function of $\varrho(X, \mathbb{Z}_n)$ (equivalently
$\inf \{r \ge 0 : C_d(\mathbb{Z}_n, r) = 1 - \gamma\}$). -/
noncomputable def weakCoverageRadius {d n : ℕ} [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ProbabilityTheory.cdf ((uniformCubeMeasure d).map (designDist Z)) r = 1 - γ}
lemma weakCoverageRadius_def {d n : ℕ} [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    weakCoverageRadius Z γ = sInf {r : ℝ | 0 ≤ r ∧
      ProbabilityTheory.cdf ((uniformCubeMeasure d).map (designDist Z)) r = 1 - γ} := by rfl
/-- Identification $r_{1 - \gamma}(\mathbb{Z}_n) = \inf \{r \ge 0 : C_d(\mathbb{Z}_n, r) =
1 - \gamma\}$. -/
theorem weakCoverageRadius_eq_sInf {d n : ℕ} [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    weakCoverageRadius Z γ = sInf {r : ℝ | 0 ≤ r ∧ cubeCoverage Z r = 1 - γ} := by
  simp only [weakCoverageRadius_def, cdf_map_designDist_apply]
/-- Non-negativity $r_{1 - \gamma}(\mathbb{Z}_n) \ge 0$. -/
theorem weakCoverageRadius_nonneg {d n : ℕ} [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) : 0 ≤ weakCoverageRadius Z γ := by
  rw [weakCoverageRadius_eq_sInf]; exact Real.sInf_nonneg fun _ hr ↦ hr.1
/-- Minimality of $r_{1 - \gamma}(\mathbb{Z}_n)$ among $r \ge 0$ achieving $1 - \gamma$ coverage. -/
theorem weakCoverageRadius_le_of_cubeCoverage_eq {d n : ℕ} [NeZero n]
    {Z : Fin n → EuclideanSpace ℝ (Fin d)} {r γ : ℝ} (hr : 0 ≤ r)
    (hcov : cubeCoverage Z r = 1 - γ) : weakCoverageRadius Z γ ≤ r := by
  rw [weakCoverageRadius_eq_sInf]; exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr, hcov⟩
/-- For $d \ge 1$, $n \ge 1$, and $\gamma \in [0, 1]$, $C_d(\mathbb{Z}_n,
r_{1 - \gamma}(\mathbb{Z}_n)) = 1 - \gamma$. -/
theorem cubeCoverage_weakCoverageRadius {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    cubeCoverage Z (weakCoverageRadius Z γ) = 1 - γ := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ cubeCoverage Z r = 1 - γ}
  obtain ⟨R, hR0, hR⟩ := cubeCoverage_eq_one_of_large Z
  have hγ_bds := Set.mem_Icc.mp hγ
  have hmem_Icc : 1 - γ ∈ Set.Icc (cubeCoverage Z 0) (cubeCoverage Z R) := by
    rw [cubeCoverage_nonpos_of_pos_dim hd Z le_rfl, hR R le_rfl]
    exact Set.mem_Icc.mpr ⟨by linarith [hγ_bds.2], by linarith [hγ_bds.1]⟩
  obtain ⟨r, hr_Icc, hr_eq⟩ :=
    intermediate_value_Icc hR0 (continuous_cubeCoverage hd Z).continuousOn hmem_Icc
  have hclosed : IsClosed S :=
    isClosed_Ici.inter (isClosed_singleton.preimage (continuous_cubeCoverage hd Z))
  rw [weakCoverageRadius_eq_sInf]
  exact (hclosed.csInf_mem ⟨r, (Set.mem_Icc.mp hr_Icc).1, hr_eq⟩ ⟨0, fun _ h ↦ h.1⟩).2
/-- Sublevel characterization $r_{1 - \gamma}(\mathbb{Z}_n) = \inf \{r \ge 0 : 1 - \gamma \le
C_d(\mathbb{Z}_n, r)\}$ for $d \ge 1$, $n \ge 1$, and $\gamma \in [0, 1]$. -/
theorem weakCoverageRadius_eq_sInf_ge {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    weakCoverageRadius Z γ = sInf {r : ℝ | 0 ≤ r ∧ 1 - γ ≤ cubeCoverage Z r} := by
  let S_eq : Set ℝ := {r : ℝ | 0 ≤ r ∧ cubeCoverage Z r = 1 - γ}
  let S_ge : Set ℝ := {r : ℝ | 0 ≤ r ∧ 1 - γ ≤ cubeCoverage Z r}
  have hr₀_mem : weakCoverageRadius Z γ ∈ S_eq :=
    ⟨weakCoverageRadius_nonneg Z γ, cubeCoverage_weakCoverageRadius hd Z hγ⟩
  have hsub : S_eq ⊆ S_ge := fun _ hr ↦ ⟨hr.1, hr.2.symm.le⟩
  have hγ_bds := Set.mem_Icc.mp hγ
  refine le_antisymm (le_csInf ⟨_, hsub hr₀_mem⟩ fun r hr ↦ ?_) ?_
  · have hmem : 1 - γ ∈ Set.Icc (cubeCoverage Z 0) (cubeCoverage Z r) := by
      rw [cubeCoverage_nonpos_of_pos_dim hd Z le_rfl]
      exact Set.mem_Icc.mpr ⟨by linarith [hγ_bds.2], hr.2⟩
    obtain ⟨r', hr'_Icc, hr'_eq⟩ :=
      intermediate_value_Icc hr.1 (continuous_cubeCoverage hd Z).continuousOn hmem
    have hr'_bds := Set.mem_Icc.mp hr'_Icc
    exact (weakCoverageRadius_le_of_cubeCoverage_eq hr'_bds.1 hr'_eq).trans hr'_bds.2
  · rw [weakCoverageRadius_eq_sInf]; exact csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ ⟨_, hr₀_mem⟩ hsub
/-- Threshold equivalence $r_{1 - \gamma}(\mathbb{Z}_n) \le r \iff 1 - \gamma \le
C_d(\mathbb{Z}_n, r)$ for $d \ge 1$, $n \ge 1$, $\gamma \in [0, 1]$, and $r \ge 0$. -/
theorem weakCoverageRadius_le_iff_le_cubeCoverage {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) :
    weakCoverageRadius Z γ ≤ r ↔ 1 - γ ≤ cubeCoverage Z r := by
  refine ⟨fun hle ↦ ?_, fun hcov ↦ ?_⟩
  · rw [← cubeCoverage_weakCoverageRadius hd Z hγ]; exact monotone_cubeCoverage Z hle
  · rw [weakCoverageRadius_eq_sInf_ge hd Z hγ]; exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr, hcov⟩

/-- Full coverage $C_d(\mathbb{Z}_n, r) = 1$ holds iff $[-1, 1]^d \subseteq
\mathcal{B}_d(\mathbb{Z}_n, r)$. -/
theorem cubeCoverage_eq_one_iff_subset {d n : ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    cubeCoverage Z r = 1 ↔ symmCube d ⊆ designBallUnion Z r := by
  constructor
  · intro hcov x hx
    by_contra hxnot
    have hfin : volume (symmCube d) ≠ ⊤ := by rw [volume_symmCube]; exact ENNReal.ofReal_ne_top
    have hmeas_inter : MeasurableSet (symmCube d ∩ designBallUnion Z r) :=
      (measurableSet_symmCube d).inter (measurableSet_designBallUnion Z r)
    have hvol_inter : volume.real (symmCube d ∩ designBallUnion Z r) = (2 : ℝ) ^ d := by
      rwa [cubeCoverage_def, div_eq_one_iff_eq (by positivity)] at hcov
    have hdiff_real : volume.real (symmCube d \ designBallUnion Z r) = 0 := by
      have heq_diff : symmCube d \ designBallUnion Z r =
          symmCube d \ (symmCube d ∩ designBallUnion Z r) := by ext y; simp
      rw [heq_diff, measureReal_sdiff Set.inter_subset_left hmeas_inter hfin,
        volume_real_symmCube, hvol_inter, sub_self]
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (isClosed_designBallUnion Z r).isOpen_compl x hxnot
    let t : ℝ := min (1 / 2) (ε / (2 * (√(d : ℝ) + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    let c : EuclideanSpace ℝ (Fin d) := (1 - t) • x
    have hsub_ball : Metric.ball c t ⊆ symmCube d \ designBallUnion Z r := fun y hy ↦ by
      have hyc : ‖y - c‖ < t := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
      refine ⟨mem_symmCube_iff.mpr fun i ↦ ?_, hball ?_⟩
      · have hxi := Set.mem_Icc.mp (mem_symmCube_iff.mp hx i)
        have hyi : |y.ofLp i - (1 - t) * x.ofLp i| < t := by
          simpa only [c, Real.norm_eq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
            (PiLp.norm_apply_le (y - c) i).trans_lt hyc
        obtain ⟨hy1, hy2⟩ := abs_lt.mp hyi
        exact Set.mem_Icc.mpr ⟨by nlinarith [hxi.1], by nlinarith [hxi.2]⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hdecomp : y - x = (y - c) - t • x := by dsimp [c]; rw [sub_smul, one_smul]; abel
        have htx : ‖t • x‖ ≤ t * √(d : ℝ) := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          exact mul_le_mul_of_nonneg_left (norm_le_sqrt_of_mem_symmCube hx) ht_pos.le
        have ht_le : t ≤ ε / (2 * (√(d : ℝ) + 1)) := min_le_right _ _
        have ht_eps : t * (√(d : ℝ) + 1) ≤ ε / 2 := by
          calc
            t * (√(d : ℝ) + 1) ≤ (ε / (2 * (√(d : ℝ) + 1))) * (√(d : ℝ) + 1) := by gcongr
            _ = ε / 2 := by field_simp [(by positivity : √(d : ℝ) + 1 ≠ 0)]
        have htri := hdecomp ▸ norm_sub_le (y - c) (t • x)
        linarith
    have hpos : 0 < volume.real (Metric.ball c t) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume c ht_pos).ne' measure_ball_lt_top.ne
    have hle :=
      measureReal_mono hsub_ball (ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset))
    linarith
  · intro hsub
    rw [cubeCoverage_def, Set.inter_eq_self_of_subset_left hsub, volume_real_symmCube,
      div_self (by positivity)]

/-- At $\gamma = 0$, $r_1(\mathbb{Z}_n) = \sup_{x \in [-1, 1]^d} \varrho(x, \mathbb{Z}_n)$. -/
theorem weakCoverageRadius_zero_eq_sSup_designDist {d n : ℕ} [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    weakCoverageRadius Z 0 = sSup (designDist Z '' symmCube d) := by
  let Img := designDist Z '' symmCube d
  have hne : Img.Nonempty := (nonempty_symmCube d).image (designDist Z)
  have hbdd : BddAbove Img := ((isCompact_symmCube d).image (continuous_designDist Z)).bddAbove
  let M := sSup Img
  have hM_nn : 0 ≤ M :=
    (designDist_nonneg Z 0).trans (le_csSup hbdd ⟨0, zero_mem_symmCube d, rfl⟩)
  have hM_cov : cubeCoverage Z M = 1 - 0 := by
    rw [sub_zero, cubeCoverage_eq_one_iff_subset]
    exact fun x hx ↦ designDist_le_iff.mp (le_csSup hbdd ⟨x, hx, rfl⟩)
  refine le_antisymm (weakCoverageRadius_le_of_cubeCoverage_eq hM_nn hM_cov) ?_
  rw [weakCoverageRadius_eq_sInf]; refine le_csInf ⟨M, hM_nn, hM_cov⟩ fun r hr ↦ ?_
  have hsub : symmCube d ⊆ designBallUnion Z r :=
    (cubeCoverage_eq_one_iff_subset Z r).mp (by simpa using hr.2)
  exact csSup_le hne <| Set.forall_mem_image.mpr fun x hx ↦ designDist_le_iff.mpr (hsub hx)

/-- Renormalized $(1 - \gamma)$-covering radius $R_{1 - \gamma}(\mathbb{Z}_n) =
n^{1/d} r_{1 - \gamma}(\mathbb{Z}_n) / (2 \sqrt{d})$ for a nonempty $n$-point design. -/
noncomputable def normWeakCoverageRadius {d n : ℕ} [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) : ℝ :=
  normRadius d n (weakCoverageRadius Z γ)
lemma normWeakCoverageRadius_def {d n : ℕ} [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    normWeakCoverageRadius Z γ = normRadius d n (weakCoverageRadius Z γ) := by rfl

/-- Optimal quantization design in $[-1, 1]^d$: minimizes $Q_d$ over all $n \ge 1$ and all
$n$-point designs. -/
def IsOptimalQuantDesign {d m : ℕ} [NeZero m] (Z : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (n : ℕ) [NeZero n] (Z' : Fin n → EuclideanSpace ℝ (Fin d)),
    normQuantError Z ≤ normQuantError Z'
lemma isOptimalQuantDesign_def {d m : ℕ} [NeZero m] (Z : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsOptimalQuantDesign Z = (∀ (n : ℕ) [NeZero n] (Z' : Fin n → EuclideanSpace ℝ (Fin d)),
      normQuantError Z ≤ normQuantError Z') := by rfl
@[simp, grind =] lemma isOptimalQuantDesign_iff {d m : ℕ} [NeZero m]
    {Z : Fin m → EuclideanSpace ℝ (Fin d)} : IsOptimalQuantDesign Z ↔
      ∀ (n : ℕ) [NeZero n] (Z' : Fin n → EuclideanSpace ℝ (Fin d)),
        normQuantError Z ≤ normQuantError Z' := by rfl

/-- Optimal $(1 - \gamma)$-coverage design in $[-1, 1]^d$: achieves $(1 - \gamma)$-coverage at its
covering radius $r_{1 - \gamma}(\mathbb{Z}_m)$ and minimizes $R_{1 - \gamma}$ over all $n \ge 1$
and all $n$-point designs. -/
def IsOptimalWeakCoverageDesign {d m : ℕ} [NeZero m]
    (Z : Fin m → EuclideanSpace ℝ (Fin d)) (γ : ℝ) : Prop :=
  IsWeakCoverage Z (weakCoverageRadius Z γ) γ ∧
    ∀ (n : ℕ) [NeZero n] (Z' : Fin n → EuclideanSpace ℝ (Fin d)),
      normWeakCoverageRadius Z γ ≤ normWeakCoverageRadius Z' γ
lemma isOptimalWeakCoverageDesign_def {d m : ℕ} [NeZero m]
    (Z : Fin m → EuclideanSpace ℝ (Fin d)) (γ : ℝ) : IsOptimalWeakCoverageDesign Z γ =
      (IsWeakCoverage Z (weakCoverageRadius Z γ) γ ∧
        ∀ (n : ℕ) [NeZero n] (Z' : Fin n → EuclideanSpace ℝ (Fin d)),
          normWeakCoverageRadius Z γ ≤ normWeakCoverageRadius Z' γ) := by rfl
@[simp, grind =] lemma isOptimalWeakCoverageDesign_iff {d m : ℕ} [NeZero m]
    {Z : Fin m → EuclideanSpace ℝ (Fin d)} {γ : ℝ} : IsOptimalWeakCoverageDesign Z γ ↔
      IsWeakCoverage Z (weakCoverageRadius Z γ) γ ∧
        ∀ (n : ℕ) [NeZero n] (Z' : Fin n → EuclideanSpace ℝ (Fin d)),
          normWeakCoverageRadius Z γ ≤ normWeakCoverageRadius Z' γ := by rfl
/-- For $d \ge 1$ and $\gamma \in [0, 1]$, every nonempty design attains $(1 - \gamma)$-coverage at
$r_{1 - \gamma}$, so `IsOptimalWeakCoverageDesign Z γ` reduces to minimizing $R_{1 - \gamma}$ over
all $n \ge 1$ and all $n$-point designs. -/
theorem isOptimalWeakCoverageDesign_iff_forall_le {d m : ℕ} (hd : 1 ≤ d) [NeZero m]
    (Z : Fin m → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    IsOptimalWeakCoverageDesign Z γ ↔
      ∀ (n : ℕ) [NeZero n] (Z' : Fin n → EuclideanSpace ℝ (Fin d)),
        normWeakCoverageRadius Z γ ≤ normWeakCoverageRadius Z' γ := by
  rw [isOptimalWeakCoverageDesign_iff, and_iff_right]
  exact isWeakCoverage_iff.mpr (cubeCoverage_weakCoverageRadius hd Z hγ)

/-- Space covering thickness $\Theta(\mathcal{B}_d(\mathbb{Z}_{(n)}, r)) =
n \, \mathrm{vol}(\overline{B}(0, r)) / 2^d$. -/
noncomputable def spaceCoveringThickness (d n : ℕ) (r : ℝ) : ℝ :=
  (n : ℝ) * MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) /
    (2 : ℝ) ^ d
lemma spaceCoveringThickness_def (d n : ℕ) (r : ℝ) : spaceCoveringThickness d n r =
    (n : ℝ) * MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) /
      (2 : ℝ) ^ d := by rfl
/-- Scaling identity $\Theta = n r^d \, \mathrm{vol}(\overline{B}(0, 1)) / 2^d$ for $d \ge 1$ and
$r \ge 0$. -/
theorem spaceCoveringThickness_eq_mul_unitBall {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    spaceCoveringThickness d n r = (n : ℝ) * r ^ d *
      MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
      (2 : ℝ) ^ d := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [spaceCoveringThickness_def, Measure.real, Measure.real, EuclideanSpace.volume_closedBall,
    EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, mul_assoc]

/-- Normalized covering thickness $\theta(\mathcal{B}_d(\mathbb{Z}_n, r)) = (\sqrt{d} R)^d$, where
$R = n^{1/d} r / (2 \sqrt{d})$. -/
noncomputable def normCoveringThickness (d n : ℕ) (r : ℝ) : ℝ := (√(d : ℝ) * normRadius d n r) ^ d
lemma normCoveringThickness_def (d n : ℕ) (r : ℝ) :
    normCoveringThickness d n r = (√(d : ℝ) * normRadius d n r) ^ d := by rfl
/-- Explicit formula $\theta(\mathcal{B}_d(\mathbb{Z}_n, r)) = n r^d / 2^d$ for $d \ge 1$. -/
theorem normCoveringThickness_eq_div_pow {d n : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    normCoveringThickness d n r = (n : ℝ) * r ^ d / (2 : ℝ) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqrt_ne : √(d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
  have hprod : √(d : ℝ) * normRadius d n r = (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * r / 2 := by
    rw [normRadius_def]; field_simp [hsqrt_ne]
  have hrpow : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  rw [normCoveringThickness_def, hprod, div_pow, mul_pow, hrpow]

/-- Equivalence between `IsOptimalWeakCoverageDesign` and minimizing normalized covering thickness
$\theta$ across all $(1 - \gamma)$-covering designs when $d \ge 1$, $m \ge 1$, and
$\gamma \in [0, 1]$. -/
theorem isOptimalWeakCoverageDesign_iff_min_normCoveringThickness {d m : ℕ} (hd : 1 ≤ d) [NeZero m]
    (Z : Fin m → EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    IsOptimalWeakCoverageDesign Z γ ↔
      ∀ (n : ℕ) [NeZero n] (Z' : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ),
        0 ≤ r → IsWeakCoverage Z' r γ →
          normCoveringThickness d m (weakCoverageRadius Z γ) ≤ normCoveringThickness d n r := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ne : d ≠ 0 := Nat.ne_of_gt hd
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hR_nn : ∀ {k : ℕ} {r : ℝ}, 0 ≤ r → 0 ≤ normRadius d k r := fun hr ↦ by
    rw [normRadius_def]; exact div_nonneg (mul_nonneg (by positivity) hr) (by positivity)
  have hnn₁ : 0 ≤ √(d : ℝ) * normWeakCoverageRadius Z γ := by
    rw [normWeakCoverageRadius_def]
    exact mul_nonneg hsqrt_pos.le (hR_nn (weakCoverageRadius_nonneg Z γ))
  rw [isOptimalWeakCoverageDesign_iff_forall_le hd Z hγ]
  constructor
  · intro hopt n _ Z' r hr hcov
    have hr_min := weakCoverageRadius_le_of_cubeCoverage_eq hr (isWeakCoverage_iff.mp hcov)
    have hR_le : normWeakCoverageRadius Z γ ≤ normRadius d n r := by
      refine (hopt n Z').trans ?_
      rw [normWeakCoverageRadius_def, normRadius_def, normRadius_def]; gcongr
    rw [normCoveringThickness_def, normCoveringThickness_def, ← normWeakCoverageRadius_def]
    exact pow_le_pow_left₀ hnn₁ (mul_le_mul_of_nonneg_left hR_le hsqrt_pos.le) d
  · intro hmin n _ Z'
    have hthick := hmin n Z' (weakCoverageRadius Z' γ) (weakCoverageRadius_nonneg Z' γ)
      (isWeakCoverage_iff.mpr (cubeCoverage_weakCoverageRadius hd Z' hγ))
    rw [normCoveringThickness_def, normCoveringThickness_def, ← normWeakCoverageRadius_def,
      ← normWeakCoverageRadius_def] at hthick
    have hnn₂ : 0 ≤ √(d : ℝ) * normWeakCoverageRadius Z' γ := by
      rw [normWeakCoverageRadius_def]
      exact mul_nonneg hsqrt_pos.le (hR_nn (weakCoverageRadius_nonneg Z' γ))
    exact le_of_mul_le_mul_left ((pow_le_pow_iff_left₀ hnn₁ hnn₂ hd_ne).mp hthick) hsqrt_pos

/-! ### 2. Canonical Designs $\mathbb{D}_{n, \delta}^{(0)}$, $\mathbb{D}_{n, \delta}$, and
Checkerboard Lattice -/

private noncomputable def bitmaskOfFinset {m : ℕ} (s : Finset (Fin m)) : ℕ :=
  s.toList.foldr (fun (i : Fin m) (acc : ℕ) ↦ 2 ^ i.val ||| acc) 0

private lemma testBit_bitmaskOfFinset {m : ℕ} (s : Finset (Fin m)) (j : ℕ) :
    (bitmaskOfFinset s).testBit j = decide (∃ i ∈ s, i.val = j) := by
  have hlist : ∀ (l : List (Fin m)),
      (l.foldr (fun (i : Fin m) (acc : ℕ) ↦ 2 ^ i.val ||| acc) 0).testBit j =
        decide (∃ i ∈ l, i.val = j) := fun l ↦ by
    induction l with
    | nil => simp
    | cons i tl ih =>
      simp only [List.foldr_cons, Nat.testBit_lor, ih, List.mem_cons, exists_eq_or_imp]
      by_cases hij : i.val = j
      · rw [hij, Nat.testBit_two_pow_self]; simp
      · rw [Nat.testBit_two_pow_of_ne hij]; simp [hij]
  simpa only [bitmaskOfFinset, Finset.mem_toList] using hlist s.toList

private lemma bitmaskOfFinset_lt_two_pow {m : ℕ} (s : Finset (Fin m)) :
    bitmaskOfFinset s < 2 ^ m := by
  refine Nat.lt_of_testBit m ?_ Nat.testBit_two_pow_self fun j hj ↦ ?_
  · rw [testBit_bitmaskOfFinset, decide_eq_false_iff_not]; rintro ⟨i, _, hi⟩; exact i.isLt.ne hi
  · rw [testBit_bitmaskOfFinset, Nat.testBit_two_pow_of_ne hj.ne, decide_eq_false_iff_not]
    rintro ⟨i, _, hi⟩; exact (i.isLt.trans hj).ne hi

/-- The $2^d$-point full cube vertex design $\mathbb{D}_{n, \delta}^{(0)}$ on
$\{\pm \delta\}^d \subseteq \mathbb{R}^d$. -/
def fullCubeDesign (d : ℕ) (δ : ℝ) (k : Fin (2 ^ d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if k.val.testBit i.val then -δ else δ)
lemma fullCubeDesign_def (d : ℕ) (δ : ℝ) (k : Fin (2 ^ d)) :
    fullCubeDesign d δ k =
      WithLp.toLp 2 (fun i : Fin d ↦ if k.val.testBit i.val then -δ else δ) := by rfl
@[simp, grind =]
lemma fullCubeDesign_ofLp (d : ℕ) (δ : ℝ) (k : Fin (2 ^ d)) (i : Fin d) :
    (fullCubeDesign d δ k).ofLp i = if k.val.testBit i.val then -δ else δ := by rfl
@[simp, grind =]
theorem fullCubeDesign_zero (d : ℕ) (δ : ℝ) : fullCubeDesign d δ 0 = constVec d δ := by ext i; simp

/-- For $\delta \ne 0$, `fullCubeDesign d δ` is injective. -/
theorem injective_fullCubeDesign {d : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Injective (fullCubeDesign d δ) := by
  intro k₁ k₂ heq; ext1; refine Nat.eq_of_testBit_eq fun m ↦ ?_
  by_cases hm : m < d
  · have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⟨m, hm⟩) heq
    simp only [fullCubeDesign_ofLp] at hcoord
    cases hb₁ : k₁.val.testBit m <;> cases hb₂ : k₂.val.testBit m
    · rfl
    · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hcoord
      exact False.elim (hδ (by linarith))
    · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hcoord
      exact False.elim (hδ (by linarith))
    · rfl
  · have h₁ := k₁.isLt.trans_le (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hm))
    have h₂ := k₂.isLt.trans_le (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hm))
    rw [Nat.testBit_eq_false_of_lt h₁, Nat.testBit_eq_false_of_lt h₂]

/-- The range of `fullCubeDesign d δ` is the vertex set $\{\pm \delta\}^d$. -/
theorem range_fullCubeDesign (d : ℕ) (δ : ℝ) :
    Set.range (fullCubeDesign d δ) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i = δ ∨ x.ofLp i = -δ} := by
  classical
  ext x; constructor
  · rintro ⟨k, rfl⟩ i; simp only [fullCubeDesign_ofLp]; split_ifs <;> simp
  · intro hx
    let s : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ x.ofLp i ≠ δ
    refine ⟨⟨bitmaskOfFinset s, bitmaskOfFinset_lt_two_pow s⟩, ?_⟩
    ext i; simp only [fullCubeDesign_ofLp, testBit_bitmaskOfFinset]
    have hmem : (∃ j ∈ s, j.val = i.val) ↔ x.ofLp i ≠ δ :=
      ⟨fun ⟨j, hj, hji⟩ ↦ Fin.ext hji ▸ (Finset.mem_filter.mp hj).2,
        fun h ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩, rfl⟩⟩
    by_cases h : x.ofLp i = δ
    · simp [hmem, h]
    · rcases hx i with hi | hi
      · exact False.elim (h hi)
      · rw [hi]; simp [hmem, h]

/-- Standard $2^d$-point full cube design $\mathbb{D}_n^{(0)} = \{\pm 1/2\}^d$. -/
noncomputable def stdFullCubeDesign (d : ℕ) : Fin (2 ^ d) → EuclideanSpace ℝ (Fin d) :=
  fullCubeDesign d (1 / 2)
lemma stdFullCubeDesign_def (d : ℕ) : stdFullCubeDesign d = fullCubeDesign d (1 / 2) := by rfl
@[simp, grind =] lemma stdFullCubeDesign_zero (d : ℕ) :
    stdFullCubeDesign d 0 = constVec d (1 / 2) := by rw [stdFullCubeDesign_def, fullCubeDesign_zero]
/-- Single-point origin design $\mathbb{D}^{(0)} = \{0\} \subseteq \mathbb{R}^d$. -/
def originDesign (d : ℕ) : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
lemma originDesign_def (d : ℕ) :
    originDesign d = fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin d)) := by rfl
@[simp, grind =] lemma originDesign_apply (d : ℕ) (i : Fin 1) : originDesign d i = 0 := by rfl

/-- Negated-coordinate subset for the $k$-th point of $\mathbb{D}_{n, \delta}$ ($k \in
\mathrm{Fin}\,(2^{d-1})$), choosing coordinate $0$ so that the cardinality is even. -/
def halfCubeNegSet (d : ℕ) (k : Fin (2 ^ (d - 1))) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦
    if i.val = 0 then
      Odd (Finset.univ.filter fun j : Fin d ↦ 0 < j.val ∧ k.val.testBit (j.val - 1)).card
    else k.val.testBit (i.val - 1)
lemma halfCubeNegSet_def (d : ℕ) (k : Fin (2 ^ (d - 1))) :
    halfCubeNegSet d k = Finset.univ.filter fun i : Fin d ↦
      if i.val = 0 then
        Odd (Finset.univ.filter fun j : Fin d ↦ 0 < j.val ∧ k.val.testBit (j.val - 1)).card
      else k.val.testBit (i.val - 1) := by rfl
/-- The $2^{d-1}$-point half-cube vertex design $\mathbb{D}_{n, \delta}$ on vertices of
$[-\delta, \delta]^d$ having an even number of $-\delta$ coordinates. -/
def halfCubeDesign (d : ℕ) (δ : ℝ) (k : Fin (2 ^ (d - 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ halfCubeNegSet d k then -δ else δ)
lemma halfCubeDesign_def (d : ℕ) (δ : ℝ) (k : Fin (2 ^ (d - 1))) : halfCubeDesign d δ k =
    WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ halfCubeNegSet d k then -δ else δ) := by rfl
@[simp, grind =] lemma halfCubeDesign_ofLp (d : ℕ) (δ : ℝ) (k : Fin (2 ^ (d - 1))) (i : Fin d) :
    (halfCubeDesign d δ k).ofLp i = if i ∈ halfCubeNegSet d k then -δ else δ := by rfl
@[simp, grind =] theorem halfCubeNegSet_zero (d : ℕ) : halfCubeNegSet d 0 = ∅ := by
  ext i; simp [halfCubeNegSet_def]
@[simp, grind =] theorem halfCubeDesign_zero (d : ℕ) (δ : ℝ) :
    halfCubeDesign d δ 0 = constVec d δ := by ext i; simp

/-- For $d \ge 1$, every `halfCubeNegSet d k` has even cardinality. -/
theorem even_card_halfCubeNegSet {d : ℕ} (hd : 1 ≤ d) (k : Fin (2 ^ (d - 1))) :
    Even (halfCubeNegSet d k).card := by
  let tail : Finset (Fin d) :=
    Finset.univ.filter fun j : Fin d ↦ 0 < j.val ∧ k.val.testBit (j.val - 1)
  let i₀ : Fin d := ⟨0, hd⟩
  have hi₀_notMem : i₀ ∉ tail := by simp [tail, i₀]
  by_cases hodd : Odd tail.card
  · have heq : halfCubeNegSet d k = insert i₀ tail := by
      ext i
      simp only [halfCubeNegSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      by_cases hi : i.val = 0
      · have hii₀ : i = i₀ := Fin.ext hi
        subst hii₀; simp [tail, i₀, hodd]
      · simp [tail, hi, show i ≠ i₀ from fun h ↦ hi (congrArg Fin.val h), Nat.pos_of_ne_zero hi]
    rw [heq, Finset.card_insert_of_notMem hi₀_notMem]; exact hodd.add_one
  · have heq : halfCubeNegSet d k = tail := by
      ext i; simp only [halfCubeNegSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i.val = 0 <;> simp [tail, hi, hodd, Nat.pos_of_ne_zero]
    exact heq ▸ Nat.not_odd_iff_even.mp hodd

/-- For $d \ge 1$, `halfCubeNegSet d` bijects `Fin (2 ^ (d - 1))` onto even-cardinality subsets of
`Fin d`. -/
theorem bijective_halfCubeNegSet {d : ℕ} (hd : 1 ≤ d) :
    Function.Bijective (fun k : Fin (2 ^ (d - 1)) ↦
      (⟨halfCubeNegSet d k, even_card_halfCubeNegSet hd k⟩ :
        {s : Finset (Fin d) // Even s.card})) := by
  constructor
  · intro k₁ k₂ heq
    have hset : halfCubeNegSet d k₁ = halfCubeNegSet d k₂ := congrArg Subtype.val heq
    ext1; refine Nat.eq_of_testBit_eq fun m ↦ ?_
    by_cases hm : m < d - 1
    · let i : Fin d := ⟨m + 1, by omega⟩
      simpa [halfCubeNegSet_def, i] using Finset.ext_iff.mp hset i
    · have h₁ := k₁.isLt.trans_le (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hm))
      have h₂ := k₂.isLt.trans_le (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hm))
      rw [Nat.testBit_eq_false_of_lt h₁, Nat.testBit_eq_false_of_lt h₂]
  · rintro ⟨s, hs_even⟩
    let s' : Finset (Fin (d - 1)) :=
      Finset.univ.filter fun m : Fin (d - 1) ↦ (⟨m.val + 1, by omega⟩ : Fin d) ∈ s
    let k : Fin (2 ^ (d - 1)) := ⟨bitmaskOfFinset s', bitmaskOfFinset_lt_two_pow s'⟩
    refine ⟨k, Subtype.ext ?_⟩
    let i₀ : Fin d := ⟨0, hd⟩
    have herase : (halfCubeNegSet d k).erase i₀ = s.erase i₀ := by
      ext i; by_cases hi : i.val = 0
      · simp [show i = i₀ from Fin.ext hi]
      · have hne_i₀ : i ≠ i₀ := fun h ↦ hi (congrArg Fin.val h)
        have hm_lt : i.val - 1 < d - 1 := by omega
        have htb : k.val.testBit (i.val - 1) = decide (i ∈ s) := by
          simp only [k, testBit_bitmaskOfFinset, s', Finset.mem_filter, Finset.mem_univ, true_and]
          congr 1
          refine propext ⟨fun ⟨m, hm_mem, hm_eq⟩ ↦ ?_, fun his ↦ ⟨⟨i.val - 1, hm_lt⟩, ?_, rfl⟩⟩
          · exact (Fin.ext (by dsimp; omega) : (⟨m.val + 1, by omega⟩ : Fin d) = i) ▸ hm_mem
          · exact (Fin.ext (by dsimp; omega) :
              (⟨(⟨i.val - 1, hm_lt⟩ : Fin (d - 1)).val + 1, by omega⟩ : Fin d) = i).symm ▸ his
        simp [Finset.mem_erase, hne_i₀, halfCubeNegSet_def, hi, htb]
    have hcard_even₁ : Even (halfCubeNegSet d k).card := even_card_halfCubeNegSet hd k
    have hi₀_iff : i₀ ∈ halfCubeNegSet d k ↔ i₀ ∈ s := by
      have hc₁ := Finset.card_erase_add_one (a := i₀) (s := halfCubeNegSet d k)
      have hc₂ := Finset.card_erase_add_one (a := i₀) (s := s)
      by_cases h1 : i₀ ∈ halfCubeNegSet d k <;> by_cases h2 : i₀ ∈ s
      · simp [h1, h2]
      · exfalso; rw [Finset.erase_eq_of_notMem h2] at herase
        have hce := hc₁ h1; rw [herase] at hce
        obtain ⟨a, ha⟩ := hcard_even₁; obtain ⟨b, hb⟩ := hs_even; omega
      · exfalso; rw [Finset.erase_eq_of_notMem h1] at herase
        have hce := hc₂ h2; rw [← herase] at hce
        obtain ⟨a, ha⟩ := hcard_even₁; obtain ⟨b, hb⟩ := hs_even; omega
      · simp [h1, h2]
    ext i; by_cases hi : i = i₀
    · exact hi ▸ hi₀_iff
    · simpa [Finset.mem_erase, hi] using Finset.ext_iff.mp herase i

/-- For $d \ge 1$ and $\delta \ne 0$, `halfCubeDesign d δ` is injective. -/
theorem injective_halfCubeDesign {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Injective (halfCubeDesign d δ) := by
  intro k₁ k₂ heq
  have hset : halfCubeNegSet d k₁ = halfCubeNegSet d k₂ := by
    ext i; have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) heq
    simp only [halfCubeDesign_ofLp] at hcoord
    by_cases h₁ : i ∈ halfCubeNegSet d k₁ <;> by_cases h₂ : i ∈ halfCubeNegSet d k₂
    · simp [h₁, h₂]
    · simp only [h₁, h₂, ↓reduceIte] at hcoord; exact False.elim (hδ (by linarith))
    · simp only [h₁, h₂, ↓reduceIte] at hcoord; exact False.elim (hδ (by linarith))
    · simp [h₁, h₂]
  exact (bijective_halfCubeNegSet hd).injective (Subtype.ext hset)

/-- For $d \ge 1$, the range of `halfCubeDesign d δ` consists of all vertices in
$\{\pm \delta\}^d$ with an even number of $-\delta$ coordinates. -/
theorem range_halfCubeDesign {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) :
    Set.range (halfCubeDesign d δ) =
      (fun s : Finset (Fin d) ↦ WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ s then -δ else δ)) ''
        {s : Finset (Fin d) | Even s.card} := by
  ext x
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨halfCubeNegSet d k, even_card_halfCubeNegSet hd k, hk.symm ▸ rfl⟩, ?_⟩
  rintro ⟨s, hs, rfl⟩; obtain ⟨k, hk⟩ := (bijective_halfCubeNegSet hd).surjective ⟨s, hs⟩
  have hks : halfCubeNegSet d k = s := congrArg Subtype.val hk
  exact ⟨k, by simp [halfCubeDesign_def, hks]⟩

/-- Shifted checkerboard lattice $D_d + \boldsymbol{1/2} =
\{z + \boldsymbol{1/2} : z \in \mathbb{Z}^d,\; \sum_{i=1}^d z_i \equiv 0 \pmod{2}\}$. -/
def checkerboardLatticeShift (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ z : Fin d → ℤ, (∀ i : Fin d, x.ofLp i = (z i : ℝ) + 1 / 2) ∧ Even (∑ i : Fin d, z i)}
lemma checkerboardLatticeShift_def (d : ℕ) :
    checkerboardLatticeShift d = {x | ∃ z : Fin d → ℤ,
      (∀ i : Fin d, x.ofLp i = (z i : ℝ) + 1 / 2) ∧ Even (∑ i : Fin d, z i)} := by rfl
@[simp, grind =] lemma mem_checkerboardLatticeShift_iff {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ checkerboardLatticeShift d ↔ ∃ z : Fin d → ℤ,
      (∀ i : Fin d, x.ofLp i = (z i : ℝ) + 1 / 2) ∧ Even (∑ i : Fin d, z i) := by rfl

/-- For $d \ge 1$, $\mathrm{range}(\mathbb{D}_{n, 1/2}) = [-1, 1]^d \cap
(D_d + \boldsymbol{1/2})$. -/
theorem range_halfCubeDesign_half_eq_symmCube_inter_checkerboardLatticeShift
    {d : ℕ} (hd : 1 ≤ d) :
    Set.range (halfCubeDesign d (1 / 2)) = symmCube d ∩ checkerboardLatticeShift d := by
  classical
  rw [range_halfCubeDesign hd (1 / 2)]; ext x; constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨mem_symmCube_iff.mpr fun i ↦ ?_,
      mem_checkerboardLatticeShift_iff.mpr ⟨fun i ↦ if i ∈ s then -1 else 0, fun i ↦ ?_, ?_⟩⟩
    · simp only; split_ifs <;> exact Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
    · simp only; split_ifs <;> norm_num
    · have hsum : (∑ i : Fin d, (if i ∈ s then (-1 : ℤ) else 0)) = -(s.card : ℤ) := by simp
      rw [hsum, even_neg, Int.even_natCast]; exact hs
  · rintro ⟨hcube, hlat⟩
    obtain ⟨z, hz, heven⟩ := mem_checkerboardLatticeShift_iff.mp hlat
    have hz_vals : ∀ i : Fin d, z i = -1 ∨ z i = 0 := fun i ↦ by
      have hc := Set.mem_Icc.mp (mem_symmCube_iff.mp hcube i); rw [hz i] at hc
      have hlo : (-3 : ℤ) ≤ 2 * z i := by exact_mod_cast (show (-3 : ℝ) ≤ 2 * (z i : ℝ) by linarith)
      have hhi : 2 * z i ≤ 1 := by exact_mod_cast (show 2 * (z i : ℝ) ≤ 1 by linarith)
      omega
    let s : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ z i = -1
    have hzi_eq : ∀ i : Fin d, z i = if i ∈ s then -1 else 0 := fun i ↦ by
      rcases hz_vals i with h1 | h0 <;> simp [s, *]
    have hsum : (∑ i : Fin d, z i) = -(s.card : ℤ) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hzi_eq i]; simp
    have hs_even : Even s.card := by rwa [hsum, even_neg, Int.even_natCast] at heven
    refine ⟨s, hs_even, ?_⟩; ext i; rw [hz i, hzi_eq i]; simp only; split_ifs <;> norm_num

end Papers.arxiv_2005_07938
end
