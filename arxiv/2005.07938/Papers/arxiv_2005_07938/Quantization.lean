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

public import Papers.arxiv_2005_07938.Voronoi

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2005_07938.BallMoments

/-!
# Exact Quantization Error of $\mathbb{D}_{n, \delta}$, Optimal $\delta^\ast$, and Comparisons

Closed-form formulas for $\theta(\mathbb{D}_{n, \delta})$ and $Q_d(\mathbb{D}_{n, \delta})$ of the
$2^{d-1}$-point half-cube design $\mathbb{D}_{n, \delta}$, the unique optimal parameter
$\delta^\ast = \frac{1}{2} - \frac{1}{d(d+1)}$, its Voronoi-centroid characterization, exact values
for $\mathbb{D}_{n, 1/2}$, $\mathbb{D}^{(0)}$, and $\mathbb{D}_{n, \delta}^{(0)}$, dimensional
monotonicity, global minimum at $d = 15$, superiority over $\mathbb{D}_n^{(0)}$ for $d \ge 7$, and
limit $\frac{1}{12}$, formalizing Sections 2.4 and 4.1 of Noonan--Zhigljavsky (`arXiv:2005.07938`).

## Main declarations

- `Papers.arxiv_2005_07938.quantError_halfCubeDesign`, `Papers.arxiv_2005_07938.optDelta`,
  `Papers.arxiv_2005_07938.normQuantError_halfCubeDesign`,
  `Papers.arxiv_2005_07938.normQuantError_halfCubeDesign_optDelta`,
  `Papers.arxiv_2005_07938.isLeast_normQuantError_halfCubeDesign_Icc`,
  `Papers.arxiv_2005_07938.cellCentroid_cubeVoronoiCell_halfCubeDesign_eq_self_iff`.
- `Papers.arxiv_2005_07938.normQuantError_halfCubeDesign_optDelta_lt_stdFullCubeDesign`,
  `Papers.arxiv_2005_07938.strictMonoOn_normQuantError_halfCubeDesign_optDelta`,
  `Papers.arxiv_2005_07938.normQuantError_halfCubeDesign_optDelta_fifteen_lt`,
  `Papers.arxiv_2005_07938.tendsto_normQuantError_halfCubeDesign_optDelta`.

## Source correspondence

- Section 2.4: `setIntegral_nonnegCube_norm_sub_constVec_sq`,
  `setIntegral_voronoiSpike_norm_sub_constVec_sq`, `quantError_halfCubeDesign`,
  `normQuantError_halfCubeDesign`, `optDelta`, `normQuantError_halfCubeDesign_optDelta`,
  `cellCentroid_cubeVoronoiCell_halfCubeDesign_eq_self_iff`, `normQuantError_halfCubeDesign_half`,
  `normQuantError_originDesign`, `normQuantError_stdFullCubeDesign`.
- Sections 2.4 & 4.1:
  `normQuantError_stdFullCubeDesign_lt_halfCubeDesign_optDelta`,
  `normQuantError_halfCubeDesign_optDelta_lt_stdFullCubeDesign`,
  `strictMonoOn_normQuantError_halfCubeDesign_optDelta`,
  `normQuantError_halfCubeDesign_optDelta_fifteen_lt`,
  `tendsto_normQuantError_halfCubeDesign_optDelta`.

## Formalization Notes

None.
-/

public section
open Function MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2005_07938

/-! ### 1. Second-Moment Integrals over $C_0 = [0, 1]^d$ and Voronoi Spikes $U_j$ -/

private lemma volume_real_univ_pi_Icc (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    volume.real (Set.univ.pi fun _ : Fin n ↦ Set.Icc a b) = (b - a) ^ n := by
  rw [Measure.real, volume_pi_pi]; simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hab) _)]
private lemma setIntegral_Icc_sub_sq {a b : ℝ} (hab : a ≤ b) (δ : ℝ) :
    ∫ u in Set.Icc a b, (u - δ) ^ 2 = ((b - δ) ^ 3 - (a - δ) ^ 3) / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hd : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ (t - δ) ^ 3 / 3) ((u - δ) ^ 2) u :=
    fun u _ ↦ (((hasDerivAt_id' u).sub_const δ).pow 3 |>.div_const 3).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u : ℝ ↦ (u - δ) ^ 2).intervalIntegrable a b), sub_div]
private lemma setIntegral_pi_Icc_coord_sub_sq {m : ℕ} (k : Fin (m + 1)) {a b : ℝ} (hab : a ≤ b)
    (δ : ℝ) : (∫ w : Fin (m + 1) → ℝ in Set.univ.pi (fun _ ↦ Set.Icc a b), (w k - δ) ^ 2) =
      (((b - δ) ^ 3 - (a - δ) ^ 3) / 3) * (b - a) ^ m := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have hmp : MeasurePreserving e volume (volume.prod volume) := Measure.volume_eq_prod (α := ℝ)
    (β := Fin m → ℝ) ▸ volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have himg : e.symm ⁻¹' (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Icc a b) =
      Set.Icc a b ×ˢ Set.univ.pi (fun _ : Fin m ↦ Set.Icc a b) := by
    ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e,
      MeasurableEquiv.piFinSuccAbove_symm_apply]; rw [k.forall_iff_succAbove]; simp
  rw [← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding, himg,
    setIntegral_congr_fun (g := fun p : ℝ × (Fin m → ℝ) ↦ (p.1 - δ) ^ 2 * (1 : ℝ))
      (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
      fun ⟨u, v⟩ _ ↦ by simp [e],
    setIntegral_prod_mul (fun u : ℝ ↦ (u - δ) ^ 2) (fun _ : Fin m → ℝ ↦ (1 : ℝ)),
    setIntegral_Icc_sub_sq hab δ, setIntegral_const, smul_eq_mul, mul_one,
    volume_real_univ_pi_Icc m hab]
private lemma setIntegral_pi_Icc_sum_sub_sq (n : ℕ) {a b : ℝ} (hab : a ≤ b) (δ : ℝ) :
    (∫ w : Fin n → ℝ in Set.univ.pi (fun _ ↦ Set.Icc a b), ∑ k : Fin n, (w k - δ) ^ 2) = (n : ℝ) *
      ((b - δ) ^ 2 * (b - a) ^ n - (b - δ) * (b - a) ^ (n + 1) + (1 / 3) * (b - a) ^ (n + 2)) := by
  rcases n with _ | m; · simp
  rw [integral_finsetSum Finset.univ fun k _ ↦ (((continuous_apply k).sub
    continuous_const).pow 2).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)]
  simp_rw [setIntegral_pi_Icc_coord_sub_sq _ hab δ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (b - δ) ^ 3 - (a - δ) ^ 3 =
    3 * (b - δ) ^ 2 * (b - a) - 3 * (b - δ) * (b - a) ^ 2 + (b - a) ^ 3 by ring]; ring

/-- Second-moment integral $\int_{[0, 1]^d} \lVert x - \boldsymbol{\delta} \rVert^2 \, dx =
d (\delta^2 - \delta + \frac{1}{3})$. -/
theorem setIntegral_nonnegCube_norm_sub_constVec_sq (d : ℕ) (δ : ℝ) :
    ∫ x in nonnegCube d, ‖x - constVec d δ‖ ^ 2 = (d : ℝ) * (δ ^ 2 - δ + 1 / 3) := by
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' nonnegCube d =
      Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext w; simp only [Set.mem_preimage, mem_nonnegCube_iff, Set.mem_univ_pi]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding, hpre]
  have hfun : ∀ w : Fin d → ℝ,
      ‖@WithLp.toLp 2 (Fin d → ℝ) w - constVec d δ‖ ^ 2 = ∑ k : Fin d, (w k - δ) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun k _ ↦ by
      simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hfun]; rw [setIntegral_pi_Icc_sum_sub_sq d zero_le_one δ]; ring

/-- Second-moment integral $\int_{U_j} \lVert x - \boldsymbol{\delta} \rVert^2 \, dx =
\delta^2 - \delta + \frac{1}{3} + \frac{4 \delta}{d (d + 1)}$ for $d \ge 1$. -/
theorem setIntegral_voronoiSpike_norm_sub_constVec_sq {d : ℕ} (hd : 1 ≤ d) (j : Fin d) (δ : ℝ) :
    ∫ x in voronoiSpike d j, ‖x - constVec d δ‖ ^ 2 =
      δ ^ 2 - δ + 1 / 3 + 4 * δ / ((d : ℝ) * ((d : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  set e := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j)
  have hmp : MeasurePreserving e volume (volume.prod volume) := Measure.volume_eq_prod (α := ℝ)
    (β := Fin m → ℝ) ▸ (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).comp
      (PiLp.volume_preserving_ofLp (Fin (m + 1)))
  set I : Set ℝ := Set.Icc (-1 : ℝ) 0; set Q : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
  set S : Set (ℝ × (Fin m → ℝ)) := {p | p.1 ∈ I ∧ ∀ k : Fin m, p.2 k ∈ Set.Icc (-p.1) 1}
  have hofLp : ∀ (t : ℝ) (w : Fin m → ℝ),
      (e.symm (t, w)).ofLp = j.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) t w := fun _ _ ↦ rfl
  have hpre : e.symm ⁻¹' voronoiSpike (m + 1) j = S := by
    ext ⟨t, w⟩; rw [Set.mem_preimage, mem_voronoiSpike_iff, hofLp, Fin.insertNth_apply_same]
    refine and_congr_right fun ht ↦ abs_of_nonpos (Set.mem_Icc.mp ht).2 ▸ ⟨fun h k ↦
      by simpa using h (j.succAbove k) (Fin.succAbove_ne j k),
      fun hw k hkj ↦ by obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkj; simpa using hw r⟩
  have hS_meas : MeasurableSet S := hpre ▸ e.symm.measurable (measurableSet_voronoiSpike (m + 1) j)
  have hS_sub : S ⊆ I ×ˢ Q := fun ⟨t, w⟩ ⟨ht, hw⟩ ↦ ⟨ht, fun k _ ↦
    ⟨by linarith [(Set.mem_Icc.mp ht).2, (Set.mem_Icc.mp (hw k)).1], (Set.mem_Icc.mp (hw k)).2⟩⟩
  set F : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ (p.1 - δ) ^ 2 + ∑ k : Fin m, (p.2 k - δ) ^ 2
  have hF_int : IntegrableOn (S.indicator F) (I ×ˢ Q) (volume.prod volume) :=
    Measure.volume_eq_prod (α := ℝ) (β := Fin m → ℝ) ▸
      ((by dsimp [F]; fun_prop : Continuous F).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))).indicator hS_meas
  set g : ℝ → ℝ := fun t ↦ (t - δ) ^ 2 * (1 + t) ^ m + (m : ℝ) * ((1 - δ) ^ 2 * (1 + t) ^ m -
    (1 - δ) * (1 + t) ^ (m + 1) + (1 / 3) * (1 + t) ^ (m + 2))
  have hred : (∫ x in voronoiSpike (m + 1) j, ‖x - constVec (m + 1) δ‖ ^ 2) = ∫ t in I, g t := by
    rw [← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding, hpre,
      setIntegral_congr_fun (g := F) hS_meas fun ⟨t, w⟩ _ ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ j]
        simp [F, hofLp, Real.norm_eq_abs, sq_abs],
      ← Set.inter_eq_right.mpr hS_sub, ← setIntegral_indicator hS_meas, setIntegral_prod _ hF_int]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    let Qt : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc (-t) 1
    have hQt_sub : Qt ⊆ Q := fun w hw k _ ↦ ⟨by linarith [(Set.mem_Icc.mp ht).2,
      (Set.mem_Icc.mp (hw k trivial)).1], (Set.mem_Icc.mp (hw k trivial)).2⟩
    have hslice : (fun w ↦ S.indicator F (t, w)) = Qt.indicator (fun w ↦ F (t, w)) := by
      ext w; by_cases hw : w ∈ Qt
      · simp [Set.indicator_of_mem (show (t, w) ∈ S from ⟨ht, fun k ↦ hw k trivial⟩), hw]
      · simp [Set.indicator_of_notMem (show (t, w) ∉ S from fun hs ↦ hw fun k _ ↦ hs.2 k), hw]
    have hle : -t ≤ (1 : ℝ) := by linarith [(Set.mem_Icc.mp ht).1]
    have hK := isCompact_univ_pi fun _ : Fin m ↦ isCompact_Icc (a := -t) (b := 1)
    rw [hslice, setIntegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      Set.inter_eq_right.mpr hQt_sub]; dsimp only [F, Qt]
    rw [integral_add (continuous_const.continuousOn.integrableOn_compact hK) ((by fun_prop :
        Continuous fun w : Fin m → ℝ ↦ ∑ k, (w k - δ) ^ 2).continuousOn.integrableOn_compact hK),
      setIntegral_const, smul_eq_mul, volume_real_univ_pi_Icc m hle,
      setIntegral_pi_Icc_sum_sub_sq m hle δ, show (1 : ℝ) - -t = 1 + t by ring]
    dsimp only [g]; ring
  rw [hred, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
  let G : ℝ → ℝ := fun t ↦
    ((1 + δ) ^ 2 + (m : ℝ) * (1 - δ) ^ 2) * (1 + t) ^ (m + 1) / ((m : ℝ) + 1) +
      (-2 * (1 + δ) - (m : ℝ) * (1 - δ)) * (1 + t) ^ (m + 2) / ((m : ℝ) + 2) +
      (1 + (m : ℝ) / 3) * (1 + t) ^ (m + 3) / ((m : ℝ) + 3)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℝ) + 2) ≠ 0 := (by positivity); have hm3 : ((m : ℝ) + 3) ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt G (g t) t := fun t _ ↦ by
    have hu : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id' t).const_add 1
    refine ((((hu.pow (m + 1)).const_mul ((1 + δ) ^ 2 + (m : ℝ) * (1 - δ) ^ 2)).div_const
      ((m : ℝ) + 1)).add (((hu.pow (m + 2)).const_mul
      (-2 * (1 + δ) - (m : ℝ) * (1 - δ))).div_const ((m : ℝ) + 2)) |>.add
      (((hu.pow (m + 3)).const_mul (1 + (m : ℝ) / 3)).div_const ((m : ℝ) + 3))).congr_deriv ?_
    push_cast; dsimp [g]; rw [show t - δ = (1 + t) - (1 + δ) by ring]
    field_simp [hm1, hm2, hm3]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by dsimp [g]; fun_prop : Continuous g).intervalIntegrable (-1) 0)]; dsimp [G]
  simp only [Nat.cast_add, Nat.cast_one, add_zero, add_neg_cancel, zero_pow (by omega : m + 1 ≠ 0),
    zero_pow (by omega : m + 2 ≠ 0), zero_pow (by omega : m + 3 ≠ 0), one_pow]
  field_simp [hm1, hm2, hm3]; ring

/-! ### 2. Exact Quantization Error of $\mathbb{D}_{n, \delta}$ and Sign Symmetry -/

private lemma quantError_of_eq_zero {d n : ℕ} [NeZero n] {Z : Fin n → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ k, Z k = 0) : quantError Z = (d : ℝ) / 3 := by
  have hsq : designSqDist Z = fun x ↦ ‖x - 0‖ ^ 2 := by ext x; rw [designSqDist_def]; simp [hZ]
  rw [quantError_def, hsq, integral_norm_sub_sq_uniformCubeMeasure, ballCubeMean_def, norm_zero]
  ring
private lemma mem_symmCube_signFlip {d : ℕ} (s : Finset (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ symmCube d) : signFlipIsometryEquiv s x ∈ symmCube d := by
  rw [mem_symmCube_iff]; intro i; have := Set.mem_Icc.mp (mem_symmCube_iff.mp hx i)
  rw [signFlipIsometryEquiv_ofLp]; split_ifs <;> exact ⟨by linarith, by linarith⟩
private lemma image_symmCube_signFlip {d : ℕ} (s : Finset (Fin d)) :
    signFlipIsometryEquiv s '' symmCube d = symmCube d := by
  ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ mem_symmCube_signFlip s hx,
    fun hy ↦ ⟨_, mem_symmCube_signFlip s hy, signFlipIsometryEquiv_self s y⟩⟩

/-- Exact mean squared quantization error $\theta(\mathbb{D}_{n, \delta}) =
d (\delta^2 - \delta + \frac{1}{3}) + \frac{2 \delta}{d + 1}$ for $d \ge 1$ and $\delta \ge 0$. -/
theorem quantError_halfCubeDesign {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) :
    quantError (halfCubeDesign d δ) = (d : ℝ) * (δ ^ 2 - δ + 1 / 3) + 2 * δ / ((d : ℝ) + 1) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [quantError_of_eq_zero fun k ↦ by ext i; simp [halfCubeDesign_ofLp]]; ring
  · rw [quantError_eq_div_volume_setIntegral_of_isPointedVoronoiCongruent
        (injective_halfCubeDesign hd hδ_pos.ne') (isPointedVoronoiCongruent_halfCubeDesign d δ) 0,
      volume_real_cubeVoronoiCell_halfCubeDesign hd hδ_pos.ne' 0, halfCubeDesign_zero,
      cubeVoronoiCell_halfCubeDesign_zero hd hδ_pos]
    set f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - constVec d δ‖ ^ 2
    have hf_cube : IntegrableOn f (symmCube d) volume := (((continuous_id.sub
      continuous_const).norm).pow 2).continuousOn.integrableOn_compact (isCompact_symmCube d)
    have hf_u : IntegrableOn f (⋃ j : Fin d, voronoiSpike d j) volume := hf_cube.mono_set <|
      Set.iUnion_subset fun j ↦ (voronoiSpike_subset_adjacentCube d j).trans
        (adjacentCube_subset_symmCube d j)
    have hae : AEDisjoint volume (nonnegCube d) (⋃ j : Fin d, voronoiSpike d j) := by
      change volume (nonnegCube d ∩ ⋃ j : Fin d, voronoiSpike d j) = 0
      rw [Set.inter_iUnion]; exact measure_iUnion_null (aeDisjoint_nonnegCube_voronoiSpike d)
    rw [setIntegral_union₀ hae (MeasurableSet.iUnion (measurableSet_voronoiSpike
          d)).nullMeasurableSet (hf_cube.mono_set (nonnegCube_subset_symmCube d)) hf_u,
      integral_iUnion_ae (fun j ↦ (measurableSet_voronoiSpike d j).nullMeasurableSet)
        (fun _ _ hij ↦ aeDisjoint_voronoiSpike d hij) hf_u, tsum_fintype]
    dsimp only [f]; rw [setIntegral_nonnegCube_norm_sub_constVec_sq]
    simp_rw [setIntegral_voronoiSpike_norm_sub_constVec_sq hd _ δ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    field_simp [hd_pos.ne']; ring
/-- Exact renormalized quantization error $Q_d(\mathbb{D}_{n, \delta})$ for $d \ge 1$,
$\delta \ge 0$. -/
theorem normQuantError_halfCubeDesign {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) :
    normQuantError (halfCubeDesign d δ) = (2 : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) *
      (δ ^ 2 - δ + 1 / 3 + 2 * δ / ((d : ℝ) * ((d : ℝ) + 1))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpow : (((2 ^ (d - 1) : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) =
      4 * (2 : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one,
      ← Real.rpow_mul zero_le_two, show ((d : ℝ) - 1) * ((2 : ℝ) / (d : ℝ)) =
        (2 : ℝ) + -(2 : ℝ) / (d : ℝ) by field_simp [hd_pos.ne']; ring, Real.rpow_add two_pos]
    norm_num
  rw [normQuantError_def, quantError_halfCubeDesign hd hδ, hpow]; field_simp [hd_pos.ne']
/-- Negation symmetry $\theta(\mathbb{D}_{n, -\delta}) = \theta(\mathbb{D}_{n, \delta})$. -/
theorem quantError_halfCubeDesign_neg (d : ℕ) (δ : ℝ) :
    quantError (halfCubeDesign d (-δ)) = quantError (halfCubeDesign d δ) := by
  set φ := signFlipIsometryEquiv (Finset.univ : Finset (Fin d))
  have hφZ : ∀ k : Fin (2 ^ (d - 1)), φ (halfCubeDesign d δ k) = halfCubeDesign d (-δ) k :=
    fun k ↦ by ext i; simp only [φ, signFlipIsometryEquiv_ofLp, Finset.mem_univ, ↓reduceIte,
      halfCubeDesign_ofLp]; split_ifs <;> ring
  rw [quantError_eq_setIntegral, quantError_eq_setIntegral]; congr 1
  conv_lhs => rw [← image_symmCube_signFlip (Finset.univ : Finset (Fin d))]
  rw [(measurePreserving_isometryEquiv φ).setIntegral_image_emb φ.toHomeomorph.measurableEmbedding]
  refine setIntegral_congr_fun (measurableSet_symmCube d) fun x _ ↦ ?_
  rw [designSqDist_def, designSqDist_def]; congr 1; ext k
  rw [← hφZ k, ← dist_eq_norm, ← dist_eq_norm x (halfCubeDesign d δ k), φ.dist_eq]
/-- Negation symmetry $Q_d(\mathbb{D}_{n, -\delta}) = Q_d(\mathbb{D}_{n, \delta})$. -/
theorem normQuantError_halfCubeDesign_neg (d : ℕ) (δ : ℝ) :
    normQuantError (halfCubeDesign d (-δ)) = normQuantError (halfCubeDesign d δ) := by
  rw [normQuantError_def, normQuantError_def, quantError_halfCubeDesign_neg]
/-- Exact formula for $\theta(\mathbb{D}_{n, \delta})$ for all $\delta \in \mathbb{R}$
($d \ge 1$). -/
theorem quantError_halfCubeDesign_abs {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) :
    quantError (halfCubeDesign d δ) =
      (d : ℝ) * (δ ^ 2 - |δ| + 1 / 3) + 2 * |δ| / ((d : ℝ) + 1) := by
  rcases le_or_gt 0 δ with hδ | hδ
  · rw [abs_of_nonneg hδ, quantError_halfCubeDesign hd hδ]
  · rw [abs_of_neg hδ, ← quantError_halfCubeDesign_neg,
      quantError_halfCubeDesign hd (by linarith : 0 ≤ -δ)]; ring
/-- Exact formula for $Q_d(\mathbb{D}_{n, \delta})$ for all $\delta \in \mathbb{R}$ ($d \ge 1$). -/
theorem normQuantError_halfCubeDesign_abs {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) :
    normQuantError (halfCubeDesign d δ) = (2 : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) *
      (δ ^ 2 - |δ| + 1 / 3 + 2 * |δ| / ((d : ℝ) * ((d : ℝ) + 1))) := by
  rcases le_or_gt 0 δ with hδ | hδ
  · rw [abs_of_nonneg hδ, normQuantError_halfCubeDesign hd hδ]
  · rw [abs_of_neg hδ, ← normQuantError_halfCubeDesign_neg,
      normQuantError_halfCubeDesign hd (by linarith : 0 ≤ -δ)]; ring

/-! ### 3. Optimal Parameter $\delta^\ast$ and Unique Global Optimality -/

/-- Optimal half-cube scaling parameter $\delta^\ast = \frac{1}{2} - \frac{1}{d (d + 1)}$. -/
noncomputable def optDelta (d : ℕ) : ℝ := 1 / 2 - 1 / ((d : ℝ) * ((d : ℝ) + 1))
lemma optDelta_def (d : ℕ) : optDelta d = 1 / 2 - 1 / ((d : ℝ) * ((d : ℝ) + 1)) := by rfl
/-- For $d \ge 1$, $\delta^\ast \ge 0$. -/
theorem optDelta_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ optDelta d := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [optDelta_def]
  linarith [one_div_le_one_div_of_le two_pos (by nlinarith : (2 : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1))]
/-- For $d \ge 1$, $\delta^\ast < \frac{1}{2}$. -/
theorem optDelta_lt_half {d : ℕ} (hd : 1 ≤ d) : optDelta d < 1 / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [optDelta_def]; linarith [show 0 < 1 / ((d : ℝ) * ((d : ℝ) + 1)) by positivity]
/-- For $d \ge 1$, $\delta^\ast \in [0, 1]$. -/
theorem optDelta_mem_Icc {d : ℕ} (hd : 1 ≤ d) : optDelta d ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨optDelta_nonneg hd, (optDelta_lt_half hd).le.trans (by norm_num)⟩
private lemma sq_completion_optDelta {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    t ^ 2 - t + 1 / 3 + 2 * t / ((d : ℝ) * ((d : ℝ) + 1)) = (t - optDelta d) ^ 2 +
      (1 / 12 + ((d : ℝ) ^ 2 + (d : ℝ) - 1) / (((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [optDelta_def]; field_simp [hd_pos.ne']; ring
/-- Exact mean squared quantization error at $\delta = \delta^\ast$ for $d \ge 1$. -/
theorem quantError_halfCubeDesign_optDelta {d : ℕ} (hd : 1 ≤ d) :
    quantError (halfCubeDesign d (optDelta d)) = (d : ℝ) *
      (1 / 12 + ((d : ℝ) ^ 2 + (d : ℝ) - 1) / (((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [quantError_halfCubeDesign hd (optDelta_nonneg hd),
    show (d : ℝ) * ((optDelta d) ^ 2 - optDelta d + 1 / 3) + 2 * optDelta d / ((d : ℝ) + 1) =
      (d : ℝ) * ((optDelta d) ^ 2 - optDelta d + 1 / 3 +
        2 * optDelta d / ((d : ℝ) * ((d : ℝ) + 1))) by field_simp [hd_pos.ne'],
    sq_completion_optDelta hd (optDelta d), sub_self, zero_pow (by norm_num), zero_add]
/-- Exact renormalized quantization error at $\delta = \delta^\ast$ for $d \ge 1$. -/
theorem normQuantError_halfCubeDesign_optDelta {d : ℕ} (hd : 1 ≤ d) :
    normQuantError (halfCubeDesign d (optDelta d)) = (2 : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) *
      (1 / 12 + ((d : ℝ) ^ 2 + (d : ℝ) - 1) / (((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ 2)) := by
  rw [normQuantError_halfCubeDesign hd (optDelta_nonneg hd),
    sq_completion_optDelta hd (optDelta d), sub_self, zero_pow (by norm_num), zero_add]
/-- Global optimality of $\delta^\ast$ for $\theta(\mathbb{D}_{n, \delta})$ over $\mathbb{R}$. -/
theorem quantError_halfCubeDesign_optDelta_le {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) :
    quantError (halfCubeDesign d (optDelta d)) ≤ quantError (halfCubeDesign d δ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [quantError_halfCubeDesign_abs hd δ, quantError_halfCubeDesign_optDelta hd,
    show (d : ℝ) * (δ ^ 2 - |δ| + 1 / 3) + 2 * |δ| / ((d : ℝ) + 1) =
      (d : ℝ) * (|δ| ^ 2 - |δ| + 1 / 3 + 2 * |δ| / ((d : ℝ) * ((d : ℝ) + 1))) by
        rw [sq_abs]; field_simp [hd_pos.ne'], sq_completion_optDelta hd |δ|]
  nlinarith [sq_nonneg (|δ| - optDelta d)]
/-- Global optimality of $\delta^\ast$ for $Q_d(\mathbb{D}_{n, \delta})$ over $\mathbb{R}$. -/
theorem normQuantError_halfCubeDesign_optDelta_le {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) :
    normQuantError (halfCubeDesign d (optDelta d)) ≤ normQuantError (halfCubeDesign d δ) := by
  rw [normQuantError_halfCubeDesign_abs hd δ, normQuantError_halfCubeDesign_optDelta hd]
  have h := sq_completion_optDelta hd |δ|; rw [sq_abs] at h; rw [h]
  nlinarith [sq_nonneg (|δ| - optDelta d), show 0 ≤ (2 : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) by positivity]
/-- Unique optimality of $\delta^\ast$ on $[0, \infty)$ for $d \ge 1$. -/
theorem normQuantError_halfCubeDesign_eq_optDelta_iff {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) :
    normQuantError (halfCubeDesign d δ) = normQuantError (halfCubeDesign d (optDelta d)) ↔
      δ = optDelta d := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [normQuantError_halfCubeDesign hd hδ, normQuantError_halfCubeDesign_optDelta hd,
    sq_completion_optDelta hd δ] at heq
  have hrpow : 0 < (2 : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by positivity
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
/-- Minimum characterization of $Q_d(\mathbb{D}_{n, \delta^\ast})$ over $\delta \in [0, 1]$. -/
theorem isLeast_normQuantError_halfCubeDesign_Icc {d : ℕ} (hd : 1 ≤ d) :
    IsLeast ((fun δ ↦ normQuantError (halfCubeDesign d δ)) '' Set.Icc 0 1)
      (normQuantError (halfCubeDesign d (optDelta d))) :=
  ⟨⟨optDelta d, optDelta_mem_Icc hd, rfl⟩,
    Set.forall_mem_image.mpr fun δ _ ↦ normQuantError_halfCubeDesign_optDelta_le hd δ⟩

/-! ### 4. Voronoi-Centroid Characterization and Canonical Benchmark Designs -/

private lemma image_cubeVoronoiCell_zero_halfCubeDesign {d : ℕ} (hd : 1 ≤ d) (δ : ℝ)
    (k : Fin (2 ^ (d - 1))) :
    signFlipIsometryEquiv (halfCubeNegSet d k) '' cubeVoronoiCell (halfCubeDesign d δ) 0 =
      cubeVoronoiCell (halfCubeDesign d δ) k := by
  classical
  set s := halfCubeNegSet d k; set φ := signFlipIsometryEquiv s
  have hs : Even s.card := even_card_halfCubeNegSet hd k
  have h0k : φ (halfCubeDesign d δ 0) = halfCubeDesign d δ k := by
    ext i; simp [φ, s, halfCubeDesign_ofLp]
  have himg_range : ∀ z ∈ Set.range (halfCubeDesign d δ),
      φ z ∈ Set.range (halfCubeDesign d δ) := fun z hz ↦ by
    rw [range_halfCubeDesign hd δ] at hz ⊢; obtain ⟨t, ⟨a, ha⟩, rfl⟩ := hz; obtain ⟨b, hb⟩ := hs
    have hc1 := Finset.card_sdiff_add_card_inter t s
    have hc2 := Finset.inter_comm s t ▸ Finset.card_sdiff_add_card_inter s t
    have hsum : (symmDiff t s).card + 2 * (t ∩ s).card = t.card + s.card := by
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega
    refine ⟨symmDiff t s, ⟨a + b - (t ∩ s).card, by omega⟩, ?_⟩
    ext i; simp only [φ, signFlipIsometryEquiv_ofLp, Finset.mem_symmDiff]
    by_cases hit : i ∈ t <;> by_cases his : i ∈ s <;> simp [hit, his]
  ext y
  have hinv : y ∈ φ '' cubeVoronoiCell (halfCubeDesign d δ) 0 ↔
      φ y ∈ cubeVoronoiCell (halfCubeDesign d δ) 0 :=
    ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; simpa [φ] using hx,
      fun hy ↦ ⟨φ y, hy, signFlipIsometryEquiv_self s y⟩⟩
  rw [hinv, cubeVoronoiCell_def, cubeVoronoiCell_def, Set.mem_inter_iff, Set.mem_inter_iff,
    Metric.mem_voronoiCell_iff, Metric.mem_voronoiCell_iff]
  have hd0k : dist y (halfCubeDesign d δ k) = dist (φ y) (halfCubeDesign d δ 0) := by
    rw [← h0k, ← φ.dist_eq (φ y) (halfCubeDesign d δ 0), signFlipIsometryEquiv_self]
  exact and_congr ⟨fun h ↦ by simpa [φ] using mem_symmCube_signFlip s h, mem_symmCube_signFlip s⟩
    ⟨fun h w hw ↦ by rw [hd0k, ← φ.dist_eq y w]; exact h (φ w) (himg_range w hw), fun h w hw ↦ by
      rw [← hd0k, ← φ.dist_eq (φ y) w, signFlipIsometryEquiv_self]; exact h (φ w) (himg_range w hw)⟩

/-- Explicit cell centroid of every cube Voronoi cell of $\mathbb{D}_{n, \delta}$ ($d \ge 1$,
$\delta > 0$). -/
theorem cellCentroid_cubeVoronoiCell_halfCubeDesign {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (k : Fin (2 ^ (d - 1))) :
    Metric.cellCentroid MeasureTheory.volume (cubeVoronoiCell (halfCubeDesign d δ) k)
      (halfCubeDesign d δ k) = halfCubeDesign d (optDelta d) k := by
  set A₀ := cubeVoronoiCell (halfCubeDesign d δ) 0
  have hA₀_eq : A₀ = nonnegCube d ∪ ⋃ j : Fin d, voronoiSpike d j :=
    cubeVoronoiCell_halfCubeDesign_zero hd hδ
  have hA₀_sub : A₀ ⊆ symmCube d := fun _ hx ↦ by
    dsimp only [A₀] at hx; rw [cubeVoronoiCell_def] at hx; exact hx.1
  have hvol_real₀ : volume.real A₀ = 2 := volume_real_cubeVoronoiCell_halfCubeDesign hd hδ.ne' 0
  have hvol_ne₀ : volume A₀ ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hvol_real₀
  have hint_A₀ : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x) A₀ volume :=
    (continuous_id.continuousOn.integrableOn_compact (isCompact_symmCube d)).mono_set hA₀_sub
  have hsymm : ∀ i : Fin d, (∫ x in A₀, x).ofLp i = (∫ x in A₀, x).ofLp ⟨0, hd⟩ := fun i ↦ by
    classical
    let σ : Equiv.Perm (Fin d) := Equiv.swap i ⟨0, hd⟩
    let ψ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
    have hψ_apply : ∀ (v : EuclideanSpace ℝ (Fin d)) (m : Fin d), (ψ v).ofLp m = v.ofLp (σ m) :=
      fun v m ↦ by simp [ψ, σ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
    have hψ_mem : ∀ {v : EuclideanSpace ℝ (Fin d)}, v ∈ A₀ → ψ v ∈ A₀ := fun {v} hv ↦ by
      rw [hA₀_eq] at hv ⊢; rcases hv with h0 | hsp
      · exact Or.inl <| mem_nonnegCube_iff.mpr fun m ↦ by
          simpa [hψ_apply] using mem_nonnegCube_iff.mp h0 (σ m)
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hsp; obtain ⟨hj1, hj2⟩ := mem_voronoiSpike_iff.mp hj
        exact Or.inr <| Set.mem_iUnion.mpr ⟨σ j, mem_voronoiSpike_iff.mpr ⟨by
          simpa [hψ_apply, σ] using hj1, fun m hm ↦ by
            simpa [hψ_apply, σ] using hj2 (σ m) fun h ↦ hm (by simpa [σ] using congrArg σ h)⟩⟩
    have hψ_A₀ : ψ.toIsometryEquiv '' A₀ = A₀ := by
      ext y; exact ⟨fun ⟨v, hv, hvy⟩ ↦ hvy ▸ hψ_mem hv,
        fun hy ↦ ⟨ψ y, hψ_mem hy, by ext m; simp [hψ_apply, σ]⟩⟩
    have heq_int : ∫ y in A₀, y = ψ (∫ x in A₀, x) := by
      conv_lhs => rw [← hψ_A₀]
      rw [(measurePreserving_isometryEquiv ψ.toIsometryEquiv).setIntegral_image_emb
        ψ.toHomeomorph.measurableEmbedding]
      exact ψ.toContinuousLinearMap.integral_comp_comm hint_A₀
    simpa [hψ_apply, σ] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) heq_int
  set c₀ := Metric.cellCentroid volume A₀ (halfCubeDesign d δ 0); set a : ℝ := c₀.ofLp ⟨0, hd⟩
  have hc₀_const : c₀ = constVec d a := by
    ext i; simp [c₀, a, Metric.cellCentroid_of_measure_ne_zero hvol_ne₀, hsymm i]
  let μ := volume.restrict (symmCube d)
  have : Fact (volume (symmCube d) < ⊤) := ⟨volume_symmCube d ▸ ENNReal.ofReal_lt_top⟩
  have hμ_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_symmCube d)).integrable
  have hμ_A₀ : μ A₀ = volume A₀ := by
    rw [Measure.restrict_apply (measurableSet_cubeVoronoiCell _ _), Set.inter_eq_left.mpr hA₀_sub]
  have hμ_real : μ.real A₀ = 2 := by rw [Measure.real, hμ_A₀, ← Measure.real, hvol_real₀]
  have hcent_μ : Metric.cellCentroid μ A₀ (halfCubeDesign d δ 0) = constVec d a := by
    rw [Metric.cellCentroid_of_measure_ne_zero (hμ_A₀ ▸ hvol_ne₀), hμ_real,
      Measure.restrict_restrict (measurableSet_cubeVoronoiCell _ _), Set.inter_eq_left.mpr hA₀_sub]
    simpa [c₀, Metric.cellCentroid_of_measure_ne_zero hvol_ne₀, hvol_real₀] using hc₀_const
  have hquad : ∀ {t : ℝ}, 0 < t →
      (∫ x in A₀, ‖x - constVec d a‖ ^ 2) + 2 * ((d : ℝ) * (t - a) ^ 2) =
        2 * ((d : ℝ) * (t ^ 2 - t + 1 / 3) + 2 * t / ((d : ℝ) + 1)) := fun {t} ht ↦ by
    have hq := quantError_eq_div_volume_setIntegral_of_isPointedVoronoiCongruent
      (injective_halfCubeDesign hd ht.ne') (isPointedVoronoiCongruent_halfCubeDesign d t) 0
    rw [quantError_halfCubeDesign hd ht.le, volume_real_cubeVoronoiCell_halfCubeDesign hd ht.ne' 0,
      halfCubeDesign_zero, (cubeVoronoiCell_halfCubeDesign_zero hd ht).trans hA₀_eq.symm] at hq
    have hhs := Metric.setIntegral_norm_sub_sq_eq_cellCentroid hμ_sq (halfCubeDesign d δ 0)
      (constVec d t) (hμ_A₀ ▸ hvol_ne₀)
    rw [hcent_μ, hμ_real, Measure.restrict_restrict (measurableSet_cubeVoronoiCell _ _),
      Set.inter_eq_left.mpr hA₀_sub, show constVec d t - constVec d a = constVec d (t - a) by
        ext i; simp, norm_constVec_sq] at hhs; linarith
  have ha_eq : a = optDelta d := by
    have hsub := congrArg₂ (· - ·) (hquad one_pos) (hquad (by norm_num : (0 : ℝ) < 1 / 2))
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [optDelta_def]; refine mul_left_cancel₀ (by positivity : 2 * (d : ℝ) ≠ 0) ?_
    field_simp [hd_pos.ne'] at hsub ⊢; linarith
  set φ := signFlipIsometryEquiv (halfCubeNegSet d k); let L := φ.toRealLinearIsometryEquiv
  have hL : ∀ x, L x = φ x := fun x ↦ by
    simp [L, IsometryEquiv.toRealLinearIsometryEquiv_apply, show φ 0 = 0 by ext; simp [φ]]
  have hvol_realk : volume.real (cubeVoronoiCell (halfCubeDesign d δ) k) = 2 :=
    volume_real_cubeVoronoiCell_halfCubeDesign hd hδ.ne' k
  rw [Metric.cellCentroid_of_measure_ne_zero (fun h0 ↦ by simp [Measure.real, h0] at hvol_realk),
    hvol_realk, ← image_cubeVoronoiCell_zero_halfCubeDesign hd δ k,
    (measurePreserving_isometryEquiv φ).setIntegral_image_emb φ.toHomeomorph.measurableEmbedding]
  simp_rw [← hL]
  change (2 : ℝ)⁻¹ • ∫ x in A₀, L.toContinuousLinearMap x = halfCubeDesign d (optDelta d) k
  rw [L.toContinuousLinearMap.integral_comp_comm hint_A₀]
  change (2 : ℝ)⁻¹ • L (∫ x in A₀, x) = halfCubeDesign d (optDelta d) k
  have hc₀_int : (2 : ℝ)⁻¹ • ∫ x in A₀, x = constVec d (optDelta d) := by
    rw [← ha_eq, ← hc₀_const]; dsimp only [c₀]
    rw [Metric.cellCentroid_of_measure_ne_zero hvol_ne₀, hvol_real₀]
  rw [← L.map_smul, hc₀_int, hL]; ext i; simp [φ, halfCubeDesign_ofLp]

/-- Centroidal optimality condition: for $d \ge 1$ and $\delta > 0$, every point of
$\mathbb{D}_{n, \delta}$ is the centroid of its cube Voronoi cell iff $\delta = \delta^\ast$. -/
theorem cellCentroid_cubeVoronoiCell_halfCubeDesign_eq_self_iff {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) : (∀ k : Fin (2 ^ (d - 1)),
      Metric.cellCentroid MeasureTheory.volume (cubeVoronoiCell (halfCubeDesign d δ) k)
        (halfCubeDesign d δ k) = halfCubeDesign d δ k) ↔ δ = optDelta d := by
  simp_rw [cellCentroid_cubeVoronoiCell_halfCubeDesign hd hδ]
  exact ⟨fun h ↦ by simpa using (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩)
    (h 0)).symm, fun h _ ↦ by rw [h]⟩
/-- Renormalized quantization error $Q_d(\mathbb{D}_{n, 1/2})$ for $d \ge 1$. -/
theorem normQuantError_halfCubeDesign_half {d : ℕ} (hd : 1 ≤ d) :
    normQuantError (halfCubeDesign d (1 / 2)) =
      (2 : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) * (1 / 12 + 1 / (((d : ℝ) + 1) * (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [normQuantError_halfCubeDesign hd (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1; field_simp [hd_pos.ne']; ring
/-- Strict improvement $Q_d(\mathbb{D}_{n, \delta^\ast}) < Q_d(\mathbb{D}_{n, 1/2})$ ($d \ge 1$). -/
theorem normQuantError_halfCubeDesign_optDelta_lt_half {d : ℕ} (hd : 1 ≤ d) :
    normQuantError (halfCubeDesign d (optDelta d)) < normQuantError (halfCubeDesign d (1 / 2)) :=
  lt_of_le_of_ne (normQuantError_halfCubeDesign_optDelta_le hd (1 / 2)) fun heq ↦
    (optDelta_lt_half hd).ne
      ((normQuantError_halfCubeDesign_eq_optDelta_iff hd (by norm_num)).mp heq.symm).symm
/-- Mean squared quantization error $\theta(\mathbb{D}^{(0)}) = d / 3$. -/
theorem quantError_originDesign (d : ℕ) : quantError (originDesign d) = (d : ℝ) / 3 :=
  quantError_of_eq_zero (originDesign_apply d)
/-- Renormalized quantization error $Q_d(\mathbb{D}^{(0)}) = \frac{1}{12}$ for $d \ge 1$. -/
theorem normQuantError_originDesign {d : ℕ} (hd : 1 ≤ d) :
    normQuantError (originDesign d) = 1 / 12 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [normQuantError_def, quantError_originDesign, Nat.cast_one, Real.one_rpow, one_mul]
  field_simp [hd_pos.ne']; ring
/-- Mean squared quantization error $\theta(\mathbb{D}_{n, \delta}^{(0)})$ for $\delta \ge 0$. -/
theorem quantError_fullCubeDesign {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    quantError (fullCubeDesign d δ) = (d : ℝ) * (δ ^ 2 - δ + 1 / 3) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [quantError_of_eq_zero fun k ↦ by ext i; simp [fullCubeDesign_ofLp]]; ring
  · rw [quantError_eq_div_volume_setIntegral_of_isPointedVoronoiCongruent
        (injective_fullCubeDesign hδ_pos.ne') (isPointedVoronoiCongruent_fullCubeDesign d δ) 0,
      cubeVoronoiCell_fullCubeDesign_zero d hδ_pos, fullCubeDesign_zero, volume_real_nonnegCube,
      inv_one, one_mul, setIntegral_nonnegCube_norm_sub_constVec_sq]
/-- Renormalized quantization error $Q_d(\mathbb{D}_{n, \delta}^{(0)})$ ($d \ge 1$,
$\delta \ge 0$). -/
theorem normQuantError_fullCubeDesign {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) :
    normQuantError (fullCubeDesign d δ) = δ ^ 2 - δ + 1 / 3 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpow : (((2 ^ d : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) = 4 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      mul_div_cancel₀ _ hd_pos.ne']; norm_num
  rw [normQuantError_def, quantError_fullCubeDesign hδ, hpow]; field_simp [hd_pos.ne']
/-- Renormalized quantization error $Q_d(\mathbb{D}_n^{(0)}) = \frac{1}{12}$ for $d \ge 1$. -/
theorem normQuantError_stdFullCubeDesign {d : ℕ} (hd : 1 ≤ d) :
    normQuantError (stdFullCubeDesign d) = 1 / 12 := by
  rw [stdFullCubeDesign_def, normQuantError_fullCubeDesign hd (by norm_num)]; norm_num

/-! ### 5. Dimensional Monotonicity, Global Minimum at $d = 15$, and High-Dimensional Limit -/

private noncomputable def optQuantFactor (x : ℝ) : ℝ :=
  1 / 12 + (x ^ 2 + x - 1) / ((x + 1) ^ 2 * x ^ 2)
private noncomputable def optQuantProfile (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(2 : ℝ) / x) * optQuantFactor x
private noncomputable def derivBoundPoly (c x : ℝ) : ℝ :=
  (c / 6) * x ^ 2 * (x + 1) ^ 3 + 2 * c * (x + 1) * (x ^ 2 + x - 1) -
    x * (2 * x + 1) * (x ^ 2 + x - 2)
private lemma derivBoundPoly_lt_of_lt {c₁ c₂ x : ℝ} (hc : c₁ < c₂) (hx : 2 ≤ x) :
    derivBoundPoly c₁ x < derivBoundPoly c₂ x := by
  dsimp only [derivBoundPoly]
  nlinarith [show 0 < x ^ 2 * (x + 1) ^ 3 by positivity,
    show 0 < (x + 1) * (x ^ 2 + x - 1) by nlinarith]
private lemma continuousOn_optQuantProfile {s : Set ℝ} (hs : ∀ x ∈ s, x ≠ 0 ∧ x + 1 ≠ 0) :
    ContinuousOn optQuantProfile s :=
  (ContinuousOn.rpow continuousOn_const (continuousOn_const.div continuousOn_id
    fun x hx ↦ (hs x hx).1) fun _ _ ↦ Or.inl (by norm_num)).mul <|
    continuousOn_const.add <| (((continuousOn_id.pow 2).add continuousOn_id).sub
      continuousOn_const).div (((continuousOn_id.add continuousOn_const).pow 2).mul
        (continuousOn_id.pow 2)) fun x hx ↦
          mul_ne_zero (pow_ne_zero 2 (hs x hx).2) (pow_ne_zero 2 (hs x hx).1)
private lemma hasDerivAt_optQuantProfile {x : ℝ} (hx : 0 < x) :
    HasDerivAt optQuantProfile
      ((2 : ℝ) ^ (-(2 : ℝ) / x) / (x ^ 4 * (x + 1) ^ 3) * derivBoundPoly (Real.log 2) x) x := by
  have hx_ne : x ≠ 0 := hx.ne'; have hx1_ne : x + 1 ≠ 0 := by linarith
  have hexp : HasDerivAt (fun y : ℝ ↦ -(2 : ℝ) / y) (2 / x ^ 2) x := by
    simpa [div_eq_mul_inv, show -(2 : ℝ) * (-(x ^ 2)⁻¹) = 2 / x ^ 2 by ring] using
      (hasDerivAt_inv hx_ne).const_mul (-(2 : ℝ))
  have hu : HasDerivAt (fun y : ℝ ↦ (y * (y + 1))⁻¹) (-(2 * x + 1) / (x * (x + 1)) ^ 2) x :=
    (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).add_const 1)).congr_deriv (by ring)).inv
      (mul_ne_zero hx_ne hx1_ne)
  have hg_alt : HasDerivAt (fun y : ℝ ↦ 1 / 12 + (y * (y + 1))⁻¹ - ((y * (y + 1))⁻¹) ^ 2)
      (-(2 * x + 1) * (x ^ 2 + x - 2) / (x ^ 3 * (x + 1) ^ 3)) x :=
    ((hu.const_add (1 / 12)).sub (hu.pow 2)).congr_deriv (by norm_num; field_simp [hx_ne, hx1_ne])
  have hg : HasDerivAt optQuantFactor
      (-(2 * x + 1) * (x ^ 2 + x - 2) / (x ^ 3 * (x + 1) ^ 3)) x := by
    refine hg_alt.congr_of_eventuallyEq ?_; filter_upwards [lt_mem_nhds hx] with y hy
    dsimp [optQuantFactor]; field_simp [hy.ne', (by linarith : y + 1 ≠ 0)]; ring
  refine ((hexp.const_rpow two_pos).mul hg).congr_deriv ?_
  dsimp [optQuantFactor, derivBoundPoly]; field_simp [hx_ne, hx1_ne]; ring
private lemma deriv_optQuantProfile_pos {x : ℝ} (hx : 15 ≤ x) : 0 < deriv optQuantProfile x := by
  rw [(hasDerivAt_optQuantProfile (by linarith)).deriv]
  refine mul_pos (div_pos (by positivity) (by positivity)) ?_
  have hlow := derivBoundPoly_lt_of_lt (c₁ := 693 / 1000) (c₂ := Real.log 2)
    (by linarith [Real.log_two_gt_d9]) (by linarith)
  let y : ℝ := x - 15; have hy : 0 ≤ y := sub_nonneg.mpr hx
  have hpoly : derivBoundPoly (693 / 1000) x = 134358 / 125 + (24947 / 4) * y + (6459 / 4) * y ^ 2 +
      (63759 / 400) * y ^ 3 + (7009 / 1000) * y ^ 4 + (231 / 2000) * y ^ 5 := by
    dsimp only [derivBoundPoly]; rw [show x = 15 + y by dsimp [y]; ring]; ring
  linarith [show 0 < 134358 / 125 + (24947 / 4) * y + (6459 / 4) * y ^ 2 +
    (63759 / 400) * y ^ 3 + (7009 / 1000) * y ^ 4 + (231 / 2000) * y ^ 5 by positivity]
private lemma strictAntiOn_optQuantProfile_Icc : StrictAntiOn optQuantProfile (Set.Icc 2 14) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 2 14) (continuousOn_optQuantProfile fun x hx ↦
    ⟨by linarith [(Set.mem_Icc.mp hx).1], by linarith [(Set.mem_Icc.mp hx).1]⟩) ?_
  rw [interior_Icc]; intro x hx; obtain ⟨hx2, hx14⟩ := Set.mem_Ioo.mp hx
  rw [(hasDerivAt_optQuantProfile (by linarith)).deriv]
  refine mul_neg_of_pos_of_neg (div_pos (by positivity) (by positivity)) ?_
  have hup := derivBoundPoly_lt_of_lt (c₁ := Real.log 2) (c₂ := 69315 / 100000)
    (by linarith [Real.log_two_lt_d9]) hx2.le
  let u : ℝ := (x - 2) / (14 - x)
  have hu : 0 < u := div_pos (by linarith) (by linarith); have hu1 : 0 < 1 + u := by linarith
  have hpoly : derivBoundPoly (69315 / 100000) x * (1 + u) ^ 5 = -(8411 / 1250 +
      (270932 / 625) * u + (15742429 / 2500) * u ^ 2 + (83546767 / 2500) * u ^ 3 +
      (149942441 / 2500) * u ^ 4 + (1841081 / 500) * u ^ 5) := by
    rw [show x = (2 + 14 * u) / (1 + u) by
      dsimp [u]; field_simp [(by linarith : 14 - x ≠ 0), hu1.ne']; ring]
    dsimp only [derivBoundPoly]; field_simp [hu1.ne']; ring
  have hneg_prod : derivBoundPoly (69315 / 100000) x * (1 + u) ^ 5 < 0 :=
    hpoly ▸ neg_lt_zero.mpr (by positivity)
  have hneg : derivBoundPoly (69315 / 100000) x < 0 := by
    by_contra! hnn; linarith [mul_nonneg hnn (pow_pos hu1 5).le]
  linarith
private lemma strictMonoOn_optQuantProfile_Ici : StrictMonoOn optQuantProfile (Set.Ici 15) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 15) (continuousOn_optQuantProfile fun x hx ↦
    ⟨by linarith [Set.mem_Ici.mp hx], by linarith [Set.mem_Ici.mp hx]⟩) ?_
  rw [interior_Ici]; exact fun x hx ↦ deriv_optQuantProfile_pos (Set.mem_Ioi.mp hx).le

/-- Strict monotonicity of $d \mapsto Q_d(\mathbb{D}_{n, \delta^\ast})$ for $d \ge 15$. -/
theorem strictMonoOn_normQuantError_halfCubeDesign_optDelta :
    StrictMonoOn (fun d : ℕ ↦ normQuantError (halfCubeDesign d (optDelta d))) (Set.Ici 15) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  have h1 : 15 ≤ d₁ := Set.mem_Ici.mp hd₁; have h2 : 15 ≤ d₂ := Set.mem_Ici.mp hd₂
  dsimp only; rw [normQuantError_halfCubeDesign_optDelta (by omega),
    normQuantError_halfCubeDesign_optDelta (by omega)]
  exact strictMonoOn_optQuantProfile_Ici (Set.mem_Ici.mpr (by exact_mod_cast h1))
    (Set.mem_Ici.mpr (by exact_mod_cast h2)) (by exact_mod_cast hlt)

/-- High-dimensional limit $\lim_{d \to \infty} Q_d(\mathbb{D}_{n, \delta^\ast}) = \frac{1}{12}$. -/
theorem tendsto_normQuantError_halfCubeDesign_optDelta :
    Filter.Tendsto (fun d : ℕ ↦ normQuantError (halfCubeDesign d (optDelta d)))
      Filter.atTop (nhds (1 / 12)) := by
  have hu : Tendsto (fun d : ℕ ↦ ((d : ℝ) * ((d : ℝ) + 1))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp <| tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrpow : Tendsto (fun d : ℕ ↦ (2 : ℝ) ^ (-(2 : ℝ) / (d : ℝ))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.rpow
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (Or.inl (by norm_num : (2 : ℝ) ≠ 0))
  have hfac : Tendsto (fun d : ℕ ↦ (1 / 12 : ℝ) + ((d : ℝ) * ((d : ℝ) + 1))⁻¹ -
      (((d : ℝ) * ((d : ℝ) + 1))⁻¹) ^ 2) atTop (nhds (1 / 12)) := by
    simpa using (tendsto_const_nhds.add hu).sub (hu.pow 2)
  refine ((hrpow.mul hfac).congr' ?_).trans_eq (by rw [one_mul])
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [normQuantError_halfCubeDesign_optDelta hd]; congr 1; field_simp [hd_pos.ne']; ring

/-- At $d = 1$, $Q_1(\mathbb{D}_{1, \delta^\ast}) = \frac{1}{12} = Q_1(\mathbb{D}_n^{(0)})$. -/
theorem normQuantError_halfCubeDesign_optDelta_one :
    normQuantError (halfCubeDesign 1 (optDelta 1)) = 1 / 12 := by
  rw [normQuantError_halfCubeDesign_optDelta le_rfl]; norm_num

/-- In dimensions $2 \le d \le 6$, $Q_d(\mathbb{D}_n^{(0)}) < Q_d(\mathbb{D}_{n, \delta^\ast})$. -/
theorem normQuantError_stdFullCubeDesign_lt_halfCubeDesign_optDelta {d : ℕ}
    (hd₂ : 2 ≤ d) (hd₆ : d ≤ 6) :
    normQuantError (stdFullCubeDesign d) < normQuantError (halfCubeDesign d (optDelta d)) := by
  rw [normQuantError_stdFullCubeDesign (by omega),
    normQuantError_halfCubeDesign_optDelta (by omega)]
  change (1 / 12 : ℝ) < optQuantProfile (d : ℝ)
  refine lt_of_lt_of_le (b := optQuantProfile 6) ?_ (strictAntiOn_optQuantProfile_Icc.antitoneOn
    ⟨by exact_mod_cast hd₂, by exact_mod_cast (by omega : d ≤ 14)⟩
    ⟨by norm_num, by norm_num⟩ (by exact_mod_cast hd₆))
  dsimp only [optQuantProfile]
  have hlt : (2 : ℝ) ^ ((1 : ℝ) / 3) < 188 / 147 := lt_of_pow_lt_pow_left₀ 6 (by norm_num)
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num)
  rw [show (2 : ℝ) ^ (-(2 : ℝ) / (6 : ℝ)) = ((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ by
      rw [← Real.rpow_neg zero_le_two]; congr 1; norm_num,
    show optQuantFactor 6 = (1 / 12) * (188 / 147) by dsimp [optQuantFactor]; norm_num]
  exact (lt_inv_mul_iff₀ (by positivity)).mpr (by linarith)

/-- From dimension $d \ge 7$ onwards,
$Q_d(\mathbb{D}_{n, \delta^\ast}) < Q_d(\mathbb{D}_n^{(0)}) = \frac{1}{12}$. -/
theorem normQuantError_halfCubeDesign_optDelta_lt_stdFullCubeDesign {d : ℕ} (hd : 7 ≤ d) :
    normQuantError (halfCubeDesign d (optDelta d)) < normQuantError (stdFullCubeDesign d) := by
  rw [normQuantError_stdFullCubeDesign (by omega)]
  by_cases hd14 : d ≤ 14
  · rw [normQuantError_halfCubeDesign_optDelta (by omega)]
    change optQuantProfile (d : ℝ) < 1 / 12
    refine lt_of_le_of_lt (b := optQuantProfile 7) (strictAntiOn_optQuantProfile_Icc.antitoneOn
      ⟨by norm_num, by norm_num⟩ ⟨by exact_mod_cast (by omega : 2 ≤ d), by exact_mod_cast hd14⟩
      (by exact_mod_cast hd)) ?_
    dsimp only [optQuantProfile]
    have hlt : (949 / 784 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 7) :=
      lt_of_pow_lt_pow_left₀ 7 (by positivity) (by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 7)), ← Real.rpow_mul zero_le_two]; norm_num)
    rw [show (2 : ℝ) ^ (-(2 : ℝ) / (7 : ℝ)) = ((2 : ℝ) ^ ((2 : ℝ) / 7))⁻¹ by
        rw [← Real.rpow_neg zero_le_two]; congr 1; norm_num,
      show optQuantFactor 7 = (1 / 12) * (949 / 784) by dsimp [optQuantFactor]; norm_num]
    exact (inv_mul_lt_iff₀ (by positivity)).mpr (by linarith)
  · exact (strictMonoOn_normQuantError_halfCubeDesign_optDelta (Set.mem_Ici.mpr (by omega))
      (Set.mem_Ici.mpr (by omega)) (Nat.lt_succ_self d)).trans_le
      (ge_of_tendsto tendsto_normQuantError_halfCubeDesign_optDelta
        ((eventually_ge_atTop (d + 1)).mono fun n hn ↦
          strictMonoOn_normQuantError_halfCubeDesign_optDelta.monotoneOn
            (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hn))

private lemma optQuantProfile_fifteen_lt_fourteen : optQuantProfile 15 < optQuantProfile 14 := by
  dsimp only [optQuantProfile]
  rw [show optQuantFactor 14 = 971 / 11025 by dsimp [optQuantFactor]; norm_num,
    show optQuantFactor 15 = 5039 / 57600 by dsimp [optQuantFactor]; norm_num]
  let u : ℝ := Real.log 2 / 105
  have hu_lt : u < 69315 / 10500000 := by dsimp [u]; linarith [Real.log_two_lt_d9]
  have h1mu : 0 < 1 - u := by linarith
  have hexp_inv : 1 - u ≤ (Real.exp u)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-u)]
  have hexp_le : Real.exp u ≤ (1 - u)⁻¹ := (le_inv_comm₀ (Real.exp_pos u) h1mu).mpr hexp_inv
  have hstep : Real.exp u * (5039 / 57600) < 971 / 11025 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hexp_le (by norm_num))
      ((inv_mul_lt_iff₀ h1mu).mpr (by linarith))
  rw [show (2 : ℝ) ^ (-(2 : ℝ) / 15) = (2 : ℝ) ^ (-(2 : ℝ) / 14) * Real.exp u by
      rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_add]
      congr 1; dsimp [u]; ring, mul_assoc]
  exact mul_lt_mul_of_pos_left hstep (by positivity)

/-- Unique global minimum at $d = 15$: for $d \ge 1$ with $d \ne 15$,
$Q_{15}(\mathbb{D}_{n, \delta^\ast}) < Q_d(\mathbb{D}_{n, \delta^\ast})$. -/
theorem normQuantError_halfCubeDesign_optDelta_fifteen_lt {d : ℕ} (hd : 1 ≤ d) (hne : d ≠ 15) :
    normQuantError (halfCubeDesign 15 (optDelta 15)) <
      normQuantError (halfCubeDesign d (optDelta d)) := by
  by_cases hd1 : d = 1
  · subst hd1; rw [normQuantError_halfCubeDesign_optDelta_one,
      ← normQuantError_stdFullCubeDesign (by omega : 1 ≤ 15)]
    exact normQuantError_halfCubeDesign_optDelta_lt_stdFullCubeDesign (by omega)
  · by_cases hd14 : d ≤ 14
    · rw [normQuantError_halfCubeDesign_optDelta (by omega),
        normQuantError_halfCubeDesign_optDelta hd]
      exact optQuantProfile_fifteen_lt_fourteen.trans_le
        (strictAntiOn_optQuantProfile_Icc.antitoneOn
          ⟨by exact_mod_cast (by omega : 2 ≤ d), by exact_mod_cast hd14⟩
          ⟨by norm_num, by norm_num⟩ (by exact_mod_cast hd14))
    · exact strictMonoOn_normQuantError_halfCubeDesign_optDelta (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (by omega)) (by omega)

/-- Global minimum at $d = 15$: for all $d \ge 1$,
$Q_{15}(\mathbb{D}_{n, \delta^\ast}) \le Q_d(\mathbb{D}_{n, \delta^\ast})$. -/
theorem normQuantError_halfCubeDesign_optDelta_fifteen_le {d : ℕ} (hd : 1 ≤ d) :
    normQuantError (halfCubeDesign 15 (optDelta 15)) ≤
      normQuantError (halfCubeDesign d (optDelta d)) := by
  rcases eq_or_ne d 15 with rfl | hne
  · exact le_rfl
  · exact (normQuantError_halfCubeDesign_optDelta_fifteen_lt hd hne).le

end Papers.arxiv_2005_07938
end
