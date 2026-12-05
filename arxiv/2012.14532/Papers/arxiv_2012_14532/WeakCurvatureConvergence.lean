module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyang Lu, Dejan Slepcev,
   "Average-distance problem with curvature penalization for data parameterization: regularity
   of minimizers", arXiv:2012.14532v1, https://arxiv.org/abs/2012.14532. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14532.CurvatureSemicontinuity
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Weak-* and Weak `L²` Curvature Convergence for Non-Degenerate Curve Limits

Weak convergence of curvature vectors `κ_{γ_n} ⇀ κ_γ` for uniformly convergent sequences of
constant-speed `H²` curves with positive limit length `L(γ) > 0` and uniformly bounded length and
squared curvature, complementing Lemma 2.1 (`\label{conv}`) in the positive-length regime.

## Main declarations

- `Papers.«arxiv-2012.14532».tendsto_integral_inner_curvatureVec_of_tendsto_uniform`: weak-* /
  weak `L²` convergence `∫_0^1 ⟨f(t), κ_{γ_n}(t)⟩ dt → ∫_0^1 ⟨f(t), κ_γ(t)⟩ dt` for every
  `f ∈ C([0, 1]; ℝ^d)` when `L(γ) > 0`.

## Source correspondence

- `curve-pen-arXiv.tex`, Lemma 2.1 weak-* / weak `L²` curvature conclusion (lines 654–662)
- `curve-pen-arXiv.tex`, Theorem 2.4 weak `L²` curvature step (lines 1288–1304)

-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace Topology

private theorem tendsto_apply_of_tendsto_continuousMap {α X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [SeminormedAddCommGroup Y] {l : Filter α} {F : α → C(X, Y)} {f : C(X, Y)}
    (h : Tendsto F l (𝓝 f)) (x : X) : Tendsto (fun n ↦ F n x) l (𝓝 (f x)) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ContinuousMap.norm_coe_le_norm (F n - f) x) (tendsto_iff_norm_sub_tendsto_zero.1 h)

private theorem integral_coord {d : ℕ} {μ : Measure ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Integrable f μ) (i : Fin d) : (∫ t, f t ∂μ) i = ∫ t, f t i ∂μ :=
  ((EuclideanSpace.proj i).integral_comp_comm hf).symm

private theorem intervalIntegral_coord {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin d) :
    (∫ t in a..b, f t) i = ∫ t in a..b, f t i :=
  ((EuclideanSpace.proj i).intervalIntegral_comp_comm hf).symm

private theorem tendsto_sum_finset {α ι : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons a s ha ih =>
    simpa [Finset.sum_cons] using (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_sum_finset {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := fun t ht ↦ by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [show (fun x ↦ ∑ i ∈ Finset.cons a t ha, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
        funext fun _ ↦ Finset.sum_cons _]
      exact (ht a (Finset.mem_cons_self a t)).add (ih fun i hi ↦ ht i (Finset.mem_cons_of_mem hi))
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_cons _, Finset.sum_cons, integral_add
      (hf a (Finset.mem_cons_self a s)) (hint s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-! ### Weak-* / weak `L²` convergence of curvature when `0 < L(γ)` -/

private theorem ibp_curvatureVec_constSpeed {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) (hH2 : γ.MemH2) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ t in Ioo (0 : ℝ) 1, ψ t • γ.curvatureVec t =
      γ.length⁻¹ • (ψ 1 • (γ.length⁻¹ •
          constSpeedVelMap γ hL hH2 ⟨1, right_mem_Icc.2 zero_le_one⟩) -
        ψ 0 • (γ.length⁻¹ • constSpeedVelMap γ hL hH2 ⟨0, left_mem_Icc.2 zero_le_one⟩) -
        ∫ t in (0 : ℝ)..1, deriv ψ t • (γ.length⁻¹ •
          constSpeedVelMap γ hL hH2 (projIcc 0 1 zero_le_one t))) := by
  let U : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ γ.length⁻¹ • constSpeedVelMap γ hL hH2 (projIcc 0 1 zero_le_one s)
  have hU_cont : Continuous U := Continuous.const_smul
    ((constSpeedVelMap γ hL hH2).continuous.comp continuous_projIcc) γ.length⁻¹
  have hκ_int : IntegrableOn (fun s ↦ γ.length • γ.curvatureVec s) (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_curvatureVec_constSpeed γ hL hH2).smul γ.length
  have hw_U : HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      U (fun s ↦ γ.length • γ.curvatureVec s) 1 := by
    have hP : HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (fun t ↦ U 0 + ∫ s in (0 : ℝ)..t, γ.length • γ.curvatureVec s)
        (fun s ↦ γ.length • γ.curvatureVec s) 1 := by
      simpa only [Pi.add_def, zero_add] using (hasWeakLineDerivOn_const (μ := volume)
        (Ω := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (v := (1 : ℝ)) (U 0)).add
        (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hκ_int)
    exact hP.congr_ae ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ by
      have hu := unitTangent_ftc_constSpeed γ hL hH2 (Ioo_subset_Icc_self ht)
      simpa only [U, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht),
        projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)] using hu.symm))
  have hibp := hw_U.integral_deriv_smul_eq_sub hκ_int hU_cont.continuousOn EventuallyEq.rfl
    zero_le_one hψ
  rw [show (∫ t in (0 : ℝ)..1, ψ t • (γ.length • γ.curvatureVec t)) =
      γ.length • ∫ t in Ioo (0 : ℝ) 1, ψ t • γ.curvatureVec t by
    rw [show (fun t ↦ ψ t • (γ.length • γ.curvatureVec t)) =
      fun t ↦ γ.length • (ψ t • γ.curvatureVec t) from funext fun _ ↦ smul_comm _ _ _,
      intervalIntegral.integral_smul, intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]] at hibp
  have hiso : γ.length • ∫ t in Ioo (0 : ℝ) 1, ψ t • γ.curvatureVec t =
      ψ 1 • U 1 - ψ 0 • U 0 - ∫ t in (0 : ℝ)..1, deriv ψ t • U t :=
    eq_sub_of_add_eq (by rw [add_comm, hibp]; abel)
  rw [← inv_smul_smul₀ hL.ne' (∫ t in Ioo (0 : ℝ) 1, ψ t • γ.curvatureVec t), hiso]
  simp only [U, projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one),
    projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]

/-- Weak-* / weak `L²` convergence of curvature vectors on `(0, 1)` when `0 < L(γ)`. -/
theorem tendsto_integral_inner_curvatureVec_of_tendsto_uniform {d : ℕ}
    {γs : ℕ → ConstSpeedCurve d} {γ : ConstSpeedCurve d}
    (hγ_pos : 0 < γ.length) (hH2 : ∀ n, (γs n).MemH2)
    (hunif : Tendsto (fun n ↦ (γs n).toContinuousMap) atTop (𝓝 γ.toContinuousMap))
    (hbdd : ∃ B C : ℝ, (∀ n, (γs n).length ≤ B) ∧ (∀ n, (γs n).curvatureSqIntegral ≤ C)) :
    γ.MemH2 ∧ ∀ f : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)),
      Tendsto (fun n ↦ ∫ t in Ioo (0 : ℝ) 1,
        ⟪f (projIcc 0 1 zero_le_one t), (γs n).curvatureVec t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo (0 : ℝ) 1, ⟪f (projIcc 0 1 zero_le_one t), γ.curvatureVec t⟫_ℝ)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  rcases hbdd with ⟨B, C, hlen, hcurv⟩
  have hlen_lim : Tendsto (fun n ↦ (γs n).length) atTop (𝓝 γ.length) := by
    have hlsc : ∀ᶠ n in atTop, γ.length / 2 < (γs n).length := by
      by_contra! hnot
      obtain ⟨σ, hσ, hσ_le⟩ := Filter.extraction_of_frequently_atTop hnot
      have hpt : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k ↦ γs (σ k) t) atTop (𝓝 (γ t)) := fun t ht ↦ by
        have hsub : Tendsto (fun k ↦ (γs (σ k)).toContinuousMap) atTop (𝓝 γ.toContinuousMap) :=
          hunif.comp hσ.tendsto_atTop
        simpa only [ConstSpeedCurve.toContinuousMap_apply] using
          tendsto_apply_of_tendsto_continuousMap hsub ⟨t, ht⟩
      have hvar_le := TauCeti.eVariationOn_le_liminf_of_eventually_le
        (l := atTop) (s := Icc (0 : ℝ) 1) (f := γ) (F := fun k ↦ γs (σ k))
        (u := fun _ ↦ ENNReal.ofReal (γ.length / 2))
        (Eventually.of_forall fun k ↦ by
          rw [(γs (σ k)).eVariationOn_subinterval le_rfl zero_le_one le_rfl, sub_zero, one_mul]
          exact ENNReal.ofReal_le_ofReal (hσ_le k)) hpt
      rw [γ.eVariationOn_subinterval le_rfl zero_le_one le_rfl, sub_zero, one_mul,
        liminf_const, ENNReal.ofReal_le_ofReal_iff (half_pos hγ_pos).le] at hvar_le; linarith
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hlsc
    obtain ⟨γc, hγc_eq, hlim_c, -⟩ :=
      tendsto_length_of_tendsto_uniform_of_curvatureSqIntegral_bdd
        (fun k ↦ (half_pos hγ_pos).trans (hN₀ (k + N₀) (Nat.le_add_left N₀ k)))
        (fun k ↦ hH2 (k + N₀)) (hunif.comp (tendsto_add_atTop_nat N₀))
        ⟨B, C, fun k ↦ hlen (k + N₀), fun k ↦ hcurv (k + N₀)⟩
    have hγc_len : γc.length = γ.length := by
      have hfun : (γc : ℝ → EuclideanSpace ℝ (Fin d)) = (γ : ℝ → EuclideanSpace ℝ (Fin d)) :=
        funext fun t ↦ by
          rw [γc.eq_projIcc t, γ.eq_projIcc t]
          simpa only [ConstSpeedCurve.toContinuousMap_apply] using
            congrArg (fun f : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)) ↦
              f (projIcc 0 1 zero_le_one t)) hγc_eq
      rw [ConstSpeedCurve.length_def, ConstSpeedCurve.length_def, hfun]
    exact (tendsto_add_atTop_iff_nat N₀).1 (hγc_len ▸ hlim_c)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 hlen_lim).1 (γ.length / 2) (half_lt_self hγ_pos))
  have hpos_tail : ∀ k, 0 < (γs (k + N₀)).length :=
    fun k ↦ (half_pos hγ_pos).trans (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
  have hcs_eq : ∀ c : ConstSpeedCurve d, c.toArcLength.toConstSpeedMap = c.toContinuousMap :=
    fun c ↦ ContinuousMap.ext fun t ↦ by
      have h := congrArg (fun g : ConstSpeedCurve d ↦ g t.1) c.toConstSpeed_toArcLength
      rw [ArcLengthCurve.toConstSpeed_apply_of_mem _ t.2] at h
      rw [ArcLengthCurve.toConstSpeedMap_apply, ConstSpeedCurve.toContinuousMap_apply, h]
  have hunif_tail : Tendsto (fun k ↦ (γs (k + N₀)).toContinuousMap) atTop (𝓝 γ.toContinuousMap) :=
    hunif.comp (tendsto_add_atTop_nat N₀)
  have harc_lim : Tendsto (fun k ↦ (γs (k + N₀)).toArcLength) atTop (𝓝 γ.toArcLength) := by
    rw [tendsto_arcLengthCurve_iff]
    refine ⟨by simpa only [Function.comp_def, ConstSpeedCurve.length_toArcLength] using
      hlen_lim.comp (tendsto_add_atTop_nat N₀), tendsto_iff_norm_sub_tendsto_zero.2 <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (tendsto_iff_norm_sub_tendsto_zero.1 hunif_tail)⟩
    rw [norm_preferredOrientation_sub_eq_min]
    exact (min_le_left _ _).trans_eq (by rw [hcs_eq, hcs_eq])
  have harc_curv : ∀ k, (γs (k + N₀)).toArcLength.curvatureSqIntegral ≤ max B 0 * max C 0 :=
    fun k ↦ by
      rw [(γs (k + N₀)).curvatureSqIntegral_toArcLength (hpos_tail k) (hH2 (k + N₀))]
      exact mul_le_mul ((hlen (k + N₀)).trans (le_max_left B 0))
        ((hcurv (k + N₀)).trans (le_max_left C 0))
        (γs (k + N₀)).curvatureSqIntegral_nonneg (le_max_right B 0)
  have hγ_H2 : γ.MemH2 := (γ.memH2_toArcLength_iff hγ_pos).1
    (memH2_and_curvatureSqIntegral_le_of_tendsto harc_lim
      (fun k ↦ ((γs (k + N₀)).memH2_toArcLength_iff (hpos_tail k)).2 (hH2 (k + N₀))) harc_curv).1
  refine ⟨hγ_H2, fun f ↦ ?_⟩; rw [← tendsto_add_atTop_iff_nat N₀]
  obtain ⟨-, -, -, -, w, hw_lim, -, hw_ftc⟩ := exists_tendsto_velMap_and_length_of_tendsto_uniform
    hpos_tail (fun k ↦ hH2 (k + N₀)) hunif_tail
    (fun k ↦ hlen (k + N₀)) (fun k ↦ hcurv (k + N₀))
  have hw_eq_vel : w = constSpeedVelMap γ hγ_pos hγ_H2 := ContinuousMap.ext fun t ↦ by
    have hEqIoo : EqOn (fun s : ℝ ↦ w (projIcc 0 1 zero_le_one s))
        (fun s : ℝ ↦ constSpeedVelMap γ hγ_pos hγ_H2 (projIcc 0 1 zero_le_one s)) (Ioo 0 1) :=
      fun s hs ↦ by
        have hd_of : ∀ F : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun r ↦ γ 0 + ∫ u in (0 : ℝ)..r, F (projIcc 0 1 zero_le_one u))
              (F (projIcc 0 1 zero_le_one s)) s := fun F ↦ by
          let G : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦ F (projIcc 0 1 zero_le_one u)
          have hG : Continuous G := F.continuous.comp continuous_projIcc
          simpa [G] using (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 s)
            (hG.stronglyMeasurableAtFilter volume (𝓝 s)) hG.continuousAt).const_add (γ 0)
        have hev1 : (γ : ℝ → EuclideanSpace ℝ (Fin d)) =ᶠ[𝓝 s]
            fun r ↦ γ 0 + ∫ u in (0 : ℝ)..r, w (projIcc 0 1 zero_le_one u) := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          rw [← hw_ftc r (Ioo_subset_Icc_self hr), ConstSpeedCurve.toContinuousMap_apply,
            ConstSpeedCurve.toContinuousMap_apply, add_sub_cancel]
        have hev2 : (γ : ℝ → EuclideanSpace ℝ (Fin d)) =ᶠ[𝓝 s]
            fun r ↦ γ 0 + ∫ u in (0 : ℝ)..r,
              constSpeedVelMap γ hγ_pos hγ_H2 (projIcc 0 1 zero_le_one u) := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          rw [← constSpeedCurve_sub_eq_integral_velMap γ hγ_pos hγ_H2 (Ioo_subset_Icc_self hr),
            add_sub_cancel]
        dsimp only; rw [← (hd_of w).deriv, ← hev1.deriv_eq, hev2.deriv_eq, (hd_of _).deriv]
    have hEqIcc := (hEqIoo.closure (w.continuous.comp continuous_projIcc)
      ((constSpeedVelMap γ hγ_pos hγ_H2).continuous.comp continuous_projIcc)).mono
      (closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).ge
    simpa only [projIcc_of_mem zero_le_one t.2] using hEqIcc t.2
  rw [hw_eq_vel] at hw_lim
  let uSeq : ℕ → C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)) := fun k ↦
    ((γs (k + N₀)).length)⁻¹ • constSpeedVelMap (γs (k + N₀)) (hpos_tail k) (hH2 (k + N₀))
  let uγ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)) :=
    γ.length⁻¹ • constSpeedVelMap γ hγ_pos hγ_H2
  have hu_lim : Tendsto uSeq atTop (𝓝 uγ) :=
    ((hlen_lim.comp (tendsto_add_atTop_nat N₀)).inv₀ hγ_pos.ne').smul hw_lim
  have hsmooth_pair : ∀ (ψ : ℝ → ℝ) (i : Fin d), ContDiff ℝ 1 ψ →
      Tendsto (fun k ↦ ∫ t in Ioo (0 : ℝ) 1, ψ t * ((γs (k + N₀)).curvatureVec t i)) atTop
        (𝓝 (∫ t in Ioo (0 : ℝ) 1, ψ t * (γ.curvatureVec t i))) := fun ψ i hψ ↦ by
    have hproj_int : ∀ (c : ConstSpeedCurve d) (hcL : 0 < c.length) (hcH2 : c.MemH2),
        (∫ t in Ioo (0 : ℝ) 1, ψ t * (c.curvatureVec t i)) =
          c.length⁻¹ * (ψ 1 * (c.length⁻¹ •
              constSpeedVelMap c hcL hcH2 ⟨1, right_mem_Icc.2 zero_le_one⟩) i -
            ψ 0 * (c.length⁻¹ • constSpeedVelMap c hcL hcH2 ⟨0, left_mem_Icc.2 zero_le_one⟩) i -
            ∫ t in (0 : ℝ)..1, deriv ψ t * (c.length⁻¹ •
              constSpeedVelMap c hcL hcH2 (projIcc 0 1 zero_le_one t)) i) := fun c hcL hcH2 ↦ by
      obtain ⟨Cψ, _, hCψ⟩ := bdd_of_continuousOn_Icc (a := (0 : ℝ)) (b := 1)
        hψ.continuous.continuousOn
      have hint_smul : IntegrableOn (fun t ↦ ψ t • c.curvatureVec t) (Ioo (0 : ℝ) 1) volume :=
        ((integrableOn_curvatureVec_constSpeed c hcL hcH2).norm.const_mul Cψ).mono'
          (hψ.continuous.aestronglyMeasurable.smul
            (integrableOn_curvatureVec_constSpeed c hcL hcH2).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_right (hCψ t (Ioo_subset_Icc_self ht)) (norm_nonneg _))
      have h1 : (∫ t in Ioo (0 : ℝ) 1, ψ t * (c.curvatureVec t i)) =
          (∫ t in Ioo (0 : ℝ) 1, ψ t • c.curvatureVec t) i := (integral_coord hint_smul i).symm
      rw [h1, ibp_curvatureVec_constSpeed c hcL hcH2 hψ]
      have hcont_fn : Continuous (fun t ↦ deriv ψ t • (c.length⁻¹ •
          constSpeedVelMap c hcL hcH2 (projIcc 0 1 zero_le_one t))) :=
        (hψ.continuous_deriv le_rfl).smul (((constSpeedVelMap c hcL hcH2).continuous.comp
          continuous_projIcc).const_smul c.length⁻¹)
      have h2 := intervalIntegral_coord (hcont_fn.intervalIntegrable 0 1) i
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h2 ⊢; rw [h2]
    simp_rw [fun k ↦ hproj_int (γs (k + N₀)) (hpos_tail k) (hH2 (k + N₀)),
      hproj_int γ hγ_pos hγ_H2]
    have hu_pt : ∀ s : Icc (0 : ℝ) 1, Tendsto (fun k ↦ uSeq k s i) atTop (𝓝 (uγ s i)) :=
      fun s ↦ ((EuclideanSpace.proj i).continuous.tendsto _).comp
        (tendsto_apply_of_tendsto_continuousMap hu_lim s)
    have huint : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..1, deriv ψ t *
        (uSeq k (projIcc 0 1 zero_le_one t) i)) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, deriv ψ t * (uγ (projIcc 0 1 zero_le_one t) i))) := by
      obtain ⟨Kψ, hKψ_nn, hKψ⟩ := bdd_of_continuousOn_Icc (a := (0 : ℝ)) (b := 1)
        (hψ.continuous_deriv le_rfl).continuousOn
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hu_lim).const_mul Kψ)
      rw [← intervalIntegral.integral_sub
        (f := fun t ↦ deriv ψ t * (uSeq k (projIcc 0 1 zero_le_one t) i))
        (g := fun t ↦ deriv ψ t * (uγ (projIcc 0 1 zero_le_one t) i))
        (((hψ.continuous_deriv le_rfl).mul ((EuclideanSpace.proj i).continuous.comp
          ((uSeq k).continuous.comp continuous_projIcc))).intervalIntegrable 0 1)
        (((hψ.continuous_deriv le_rfl).mul ((EuclideanSpace.proj i).continuous.comp
          (uγ.continuous.comp continuous_projIcc))).intervalIntegrable 0 1),
        intervalIntegral.integral_of_le zero_le_one]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hconst1 : ∫ _t in Ioc (0 : ℝ) 1, Kψ * ‖uSeq k - uγ‖ = Kψ * ‖uSeq k - uγ‖ := by
        rw [integral_const, measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioc,
          sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul]
      rw [← hconst1]
      refine integral_mono_ae ((((hψ.continuous_deriv le_rfl).mul
        ((EuclideanSpace.proj i).continuous.comp ((uSeq k).continuous.comp continuous_projIcc))).sub
        ((hψ.continuous_deriv le_rfl).mul ((EuclideanSpace.proj i).continuous.comp
          (uγ.continuous.comp continuous_projIcc)))).norm.integrableOn_Ioc) (integrable_const _)
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_))
      dsimp only; rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have hd_le : |deriv ψ t| ≤ Kψ := by
        rw [← Real.norm_eq_abs]; exact hKψ t (Ioc_subset_Icc_self ht)
      have hu_le : |uSeq k (projIcc 0 1 zero_le_one t) i - uγ (projIcc 0 1 zero_le_one t) i| ≤
          ‖uSeq k - uγ‖ := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le ((uSeq k - uγ) (projIcc 0 1 zero_le_one t)) i).trans
          (ContinuousMap.norm_coe_le_norm (uSeq k - uγ) _)
      exact mul_le_mul hd_le hu_le (abs_nonneg _) hKψ_nn
    exact ((hlen_lim.comp (tendsto_add_atTop_nat N₀)).inv₀ hγ_pos.ne').mul
      (((hu_pt ⟨1, right_mem_Icc.2 zero_le_one⟩ |>.const_mul (ψ 1)).sub
        (hu_pt ⟨0, left_mem_Icc.2 zero_le_one⟩ |>.const_mul (ψ 0))).sub huint)
  set M_κ := max (Real.sqrt (max C 0)) (Real.sqrt γ.curvatureSqIntegral) + 1
  have hM_κ_pos : 0 < M_κ := by positivity
  have hcoord_le : ∀ (v : EuclideanSpace ℝ (Fin d)) (i : Fin d), |v i| ≤ ‖v‖ := fun v i ↦ by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
  have hcoord_cont : ∀ i : Fin d,
      Tendsto (fun k ↦ ∫ t in Ioo (0 : ℝ) 1,
        f (projIcc 0 1 zero_le_one t) i * ((γs (k + N₀)).curvatureVec t i)) atTop
        (𝓝 (∫ t in Ioo (0 : ℝ) 1, f (projIcc 0 1 zero_le_one t) i * (γ.curvatureVec t i))) :=
    fun i ↦ by
      let fi : C(Icc (0 : ℝ) 1, ℝ) :=
        ⟨fun t ↦ f t i, (EuclideanSpace.proj i).continuous.comp f.continuous⟩
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 1 fi (ε / (3 * M_κ))
        (div_pos hε (by positivity))
      have hP_lim := hsmooth_pair (fun t ↦ P.eval t) i (by simpa using P.contDiff_aeval (𝕜 := ℝ) 1)
      have happrox_err : ∀ (c : ConstSpeedCurve d) (hcL : 0 < c.length) (hcH2 : c.MemH2)
          (hc_le : Real.sqrt c.curvatureSqIntegral ≤ M_κ),
          |(∫ t in Ioo (0 : ℝ) 1, f (projIcc 0 1 zero_le_one t) i * (c.curvatureVec t i)) -
            ∫ t in Ioo (0 : ℝ) 1, P.eval t * (c.curvatureVec t i)| ≤
            (ε / (3 * M_κ)) * M_κ := fun c hcL hcH2 hc_le ↦ by
        have hint_c := integrableOn_curvatureVec_constSpeed c hcL hcH2
        have hint_mul : ∀ (g : ℝ → ℝ) (Kg : ℝ), Continuous g →
            (∀ t ∈ Ioo (0 : ℝ) 1, |g t| ≤ Kg) → 0 ≤ Kg →
            IntegrableOn (fun t ↦ g t * (c.curvatureVec t i)) (Ioo (0 : ℝ) 1) volume :=
          fun g Kg hg hgb hK0 ↦ (hint_c.norm.const_mul Kg).mono'
            (hg.aestronglyMeasurable.mul
              ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
                hint_c.aestronglyMeasurable))
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (hgb t ht) (hcoord_le _ i) (abs_nonneg _) hK0)
        have hint_f : IntegrableOn (fun t ↦ f (projIcc 0 1 zero_le_one t) i * (c.curvatureVec t i))
            (Ioo (0 : ℝ) 1) volume := hint_mul (fun t ↦ fi (projIcc 0 1 zero_le_one t)) ‖fi‖
          (fi.continuous.comp continuous_projIcc)
          (fun _ _ ↦ ContinuousMap.norm_coe_le_norm fi _) (norm_nonneg _)
        obtain ⟨CP, hCP_nn, hCP⟩ := bdd_of_continuousOn_Icc (a := (0 : ℝ)) (b := 1)
          P.continuous.continuousOn
        have hint_P := hint_mul (fun t ↦ P.eval t) CP P.continuous
          (fun t ht ↦ by rw [← Real.norm_eq_abs]; exact hCP t (Ioo_subset_Icc_self ht)) hCP_nn
        rw [← integral_sub hint_f hint_P, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hint_f.sub hint_P).norm
          (hint_c.norm.const_mul (ε / (3 * M_κ)))
          ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_))).trans ?_)
        · change ‖f (projIcc 0 1 zero_le_one t) i * (c.curvatureVec t i) -
            P.eval t * (c.curvatureVec t i)‖ ≤ _
          rw [← sub_mul, Real.norm_eq_abs, abs_mul]
          have h2 : |P.eval t - f ⟨t, Ioo_subset_Icc_self ht⟩ i| ≤ ε / (3 * M_κ) :=
            (ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Icc 0 1) - fi)
              ⟨t, Ioo_subset_Icc_self ht⟩).trans hP.le
          have hdiff_le : |f (projIcc 0 1 zero_le_one t) i - P.eval t| ≤ ε / (3 * M_κ) := by
            rwa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht), abs_sub_comm]
          exact mul_le_mul hdiff_le (hcoord_le _ i) (abs_nonneg _) (by positivity)
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            ((integral_norm_curvatureVec_constSpeed_le c hcL hcH2).trans hc_le) (by positivity)
      filter_upwards [(Metric.tendsto_nhds.1 hP_lim) (ε / 3) (by positivity)] with k hk
      rw [Real.dist_eq] at hk ⊢
      have herr_k := happrox_err (γs (k + N₀)) (hpos_tail k) (hH2 (k + N₀))
        ((Real.sqrt_le_sqrt ((hcurv (k + N₀)).trans (le_max_left C 0))).trans
          ((le_max_left _ _).trans (by linarith)))
      have herr_γ := happrox_err γ hγ_pos hγ_H2 ((le_max_right _ _).trans (by linarith))
      have hmul_cancel : (ε / (3 * M_κ)) * M_κ = ε / 3 := by field_simp [hM_κ_pos.ne']
      rw [hmul_cancel] at herr_k herr_γ
      set X₁ := ∫ t in Ioo (0 : ℝ) 1,
        f (projIcc 0 1 zero_le_one t) i * ((γs (k + N₀)).curvatureVec t i)
      set X₂ := ∫ t in Ioo (0 : ℝ) 1, P.eval t * ((γs (k + N₀)).curvatureVec t i)
      set X₃ := ∫ t in Ioo (0 : ℝ) 1, P.eval t * (γ.curvatureVec t i)
      set X₄ := ∫ t in Ioo (0 : ℝ) 1, f (projIcc 0 1 zero_le_one t) i * (γ.curvatureVec t i)
      have h34 : |X₃ - X₄| ≤ ε / 3 := by rw [abs_sub_comm]; exact herr_γ
      linarith [abs_sub_le X₁ X₂ X₄, abs_sub_le X₂ X₃ X₄, herr_k, hk, h34]
  have hinner_eq : ∀ (c : ConstSpeedCurve d) (hcL : 0 < c.length) (hcH2 : c.MemH2),
      (∫ t in Ioo (0 : ℝ) 1, ⟪f (projIcc 0 1 zero_le_one t), c.curvatureVec t⟫_ℝ) =
        ∑ i : Fin d, ∫ t in Ioo (0 : ℝ) 1,
          f (projIcc 0 1 zero_le_one t) i * (c.curvatureVec t i) := fun c hcL hcH2 ↦ by
    rw [show (fun t ↦ ⟪f (projIcc 0 1 zero_le_one t), c.curvatureVec t⟫_ℝ) =
        fun t ↦ ∑ i : Fin d, f (projIcc 0 1 zero_le_one t) i * (c.curvatureVec t i) from
      funext fun _ ↦ by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm],
      integral_sum_finset _ fun i _ ↦ ?_]
    refine ((integrableOn_curvatureVec_constSpeed c hcL hcH2).norm.const_mul ‖f‖).mono'
      (((EuclideanSpace.proj i).continuous.comp (f.continuous.comp
        continuous_projIcc)).aestronglyMeasurable.mul
        ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
          (integrableOn_curvatureVec_constSpeed c hcL hcH2).aestronglyMeasurable))
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((PiLp.norm_apply_le _ i).trans (ContinuousMap.norm_coe_le_norm f _))
      (hcoord_le _ i) (abs_nonneg _) (norm_nonneg _)
  simp_rw [fun k ↦ hinner_eq (γs (k + N₀)) (hpos_tail k) (hH2 (k + N₀)), hinner_eq γ hγ_pos hγ_H2]
  exact tendsto_sum_finset _ fun i _ ↦ hcoord_cont i

end Papers.arxiv_2012_14532
