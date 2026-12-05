module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Speleers, Deepesh Toshniwal, "A
   general class of $C^1$ smooth rational splines: Application to construction of exact ellipses
   and ellipsoids", arXiv:2012.03229, https://arxiv.org/abs/2012.03229. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03229.PolarPushforwardCore
public import Mathlib.Analysis.InnerProductSpace.LinearMap

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Generic Polar Pushforward At-Pole Regularity and `ContDiffOn ℝ 1`

Proves the at-pole Fréchet differentiability (`HasFDerivWithinAt ... (innerSL ℝ !₂[β, γ])`),
at-pole derivative continuity via pole MVT decay and radial determinant cancellation
(`pole_hasFDerivWithinAt_and_continuous`), and full `ContDiffOn ℝ 1` assembly
(`contDiffOn_genPushforward`) for `genPushforward` in `arXiv:2012.03229v1`.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.1–3.2 (`conics_3d.tex:90-265`):
  `pole_hasFDerivWithinAt_and_continuous`, `contDiffOn_genPushforward`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Filter Set
open scoped Topology

/-! ### 1. At-Pole Derivative, Continuity, and Unified `ContDiffOn ℝ 1` -/

private lemma abs_euclidean2_le (x : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) : |x r| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, sq_abs]
  fin_cases r
  · exact le_add_of_nonneg_right (sq_nonneg (x 1))
  · exact le_add_of_nonneg_left (sq_nonneg (x 0))

private lemma abs_polarDet_le (u v : EuclideanSpace ℝ (Fin 2)) :
    |polarDet u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [polarDet_def]
  have h00 := mul_le_mul (abs_euclidean2_le u 0) (abs_euclidean2_le v 1)
    (abs_nonneg _) (norm_nonneg _)
  have h10 := mul_le_mul (abs_euclidean2_le u 1) (abs_euclidean2_le v 0)
    (abs_nonneg _) (norm_nonneg _)
  rw [← abs_mul] at h00 h10
  calc
    |u 0 * v 1 - u 1 * v 0| ≤ |u 0 * v 1| + |u 1 * v 0| := abs_sub _ _
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add h00 h10
    _ = 2 * ‖u‖ * ‖v‖ := by ring

private lemma polarDet_sub_polarDet (u u' v v' : EuclideanSpace ℝ (Fin 2)) :
    polarDet u v - polarDet u' v' = polarDet (u - u') v + polarDet u' (v - v') := by
  simp only [polarDet_def, PiLp.sub_apply]
  ring

private lemma polarDet_smul_left (a : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    polarDet (a • u) v = a * polarDet u v := by
  simp only [polarDet_def, PiLp.smul_apply, smul_eq_mul]
  ring

theorem pole_hasFDerivWithinAt_and_continuous {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (Fctrl : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin 2))
    (tPole : ℝ) (htPole : tPole = 0 ∨ tPole = composedEnd segT 0)
    (hF0 : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms Fctrl (s, tPole) = 0)
    (hseam : ∀ st₁ ∈ tpDomain segS segT, ∀ st₂ ∈ tpDomain segS segT,
      tpCombExt segS segT hms Fctrl st₁ = tpCombExt segS segT hms Fctrl st₂ →
        (st₁.2 = tPole ∧ st₂.2 = tPole) ∨
          (st₁.2 = st₂.2 ∧ (st₁.1 = st₂.1 ∨
            (st₁.1 = 0 ∧ st₂.1 = composedEnd segS 0) ∨
            (st₁.1 = composedEnd segS 0 ∧ st₂.1 = 0))))
    (hrlb : ∃ c_lb : ℝ, 0 < c_lb ∧
      ∀ st ∈ tpDomain segS segT, c_lb * |st.2 - tPole| ≤ ‖tpCombExt segS segT hms Fctrl st‖)
    (hdet_pos : ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0, t ≠ tPole →
      polarDet (tpCombDerivS segS segT hms Fctrl (s, t))
        (tpCombDerivT segS segT hms Fctrl (s, t)) ≠ 0)
    (hdet_pole : ∀ s ∈ composedDomain segS 0,
      polarDet (tpCombDerivST segS segT hms Fctrl (s, tPole))
        (tpCombDerivT segS segT hms Fctrl (s, tPole)) ≠ 0)
    (hUd : UniqueDiffOn ℝ (tpCombExt segS segT hms Fctrl '' tpDomain segS segT))
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) {α β γ : ℝ}
    (hc_pole : ∀ s ∈ composedDomain segS 0,
      tpCombExt segS segT hms c (s, tPole) = α ∧
        tpCombDerivT segS segT hms c (s, tPole) =
          inner ℝ (tpCombDerivT segS segT hms Fctrl (s, tPole)) !₂[β, γ])
    (haway : ∀ s₀ ∈ composedDomain segS 0, ∀ t₀ ∈ composedDomain segT 0, t₀ ≠ tPole →
      HasFDerivWithinAt (genPushforward segS segT hms Fctrl tPole c)
        ((polarJacobianMap (tpCombDerivS segS segT hms c (s₀, t₀))
            (tpCombDerivT segS segT hms c (s₀, t₀))).comp
          (polarJacobianInv (tpCombDerivS segS segT hms Fctrl (s₀, t₀))
            (tpCombDerivT segS segT hms Fctrl (s₀, t₀))))
        (tpCombExt segS segT hms Fctrl '' tpDomain segS segT)
        (tpCombExt segS segT hms Fctrl (s₀, t₀))) :
    HasFDerivWithinAt (genPushforward segS segT hms Fctrl tPole c)
        (innerSL ℝ !₂[β, γ])
        (tpCombExt segS segT hms Fctrl '' tpDomain segS segT) 0 ∧
      ContinuousWithinAt
        (fderivWithin ℝ (genPushforward segS segT hms Fctrl tPole c)
          (tpCombExt segS segT hms Fctrl '' tpDomain segS segT))
        (tpCombExt segS segT hms Fctrl '' tpDomain segS segT) 0 := by
  have hLs := origin_lt_composedEnd segS 0 hms hsegS
  have hLt := origin_lt_composedEnd segT 0 hmt hsegT
  have h0S : (0 : ℝ) ∈ composedDomain segS 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, hLs.le⟩
  have htPole_mem : tPole ∈ composedDomain segT 0 := by
    rcases htPole with rfl | rfl
    · exact (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, hLt.le⟩
    · exact (mem_composedDomain_iff _ _ _).mpr ⟨hLt.le, le_rfl⟩
  let F := tpCombExt segS segT hms Fctrl
  let Ωhat := F '' tpDomain segS segT
  have h0_mem_Ω : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ωhat :=
    ⟨(0, tPole), (mem_tpDomain_iff _ _ _).mpr ⟨h0S, htPole_mem⟩, hF0 0 h0S⟩
  let v : EuclideanSpace ℝ (Fin 2) := !₂[β, γ]
  let c_err : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ :=
    fun p ↦ c p - α - inner ℝ (Fctrl p) v
  have htpComb_err : ∀ st : ℝ × ℝ,
      st.1 ∈ Set.Icc (-(composedEnd segS 0)) (2 * composedEnd segS 0) →
      st.2 ∈ composedDomain segT 0 →
      tpCombExt segS segT hms c_err st =
        tpCombExt segS segT hms c st - α - inner ℝ (F st) v := by
    intro ⟨s, t⟩ hs ht
    have hS_pou := sum_mdbPeriodicBasisExt_eq_one segS hms hsegS hs
    have hT_pou := (thm_univariate_dta_compatibility segT 0 hmt hsegT).2.2.2.1 t ht
    have h1 : tpCombExt segS segT hms (fun _ ↦ α) (s, t) = α := by
      calc
        tpCombExt segS segT hms (fun _ ↦ α) (s, t)
            = ∑ i, ∑ j, (mdbPeriodicBasisExt segS hms i s * mdbSplineBasis segT 0 j t) * α := by
              rw [tpCombExt_apply, Fintype.sum_prod_type]
              simp only [smul_eq_mul]
        _ = ∑ i, (mdbPeriodicBasisExt segS hms i s * ∑ j, mdbSplineBasis segT 0 j t) * α :=
              Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = (∑ i, mdbPeriodicBasisExt segS hms i s * ∑ j, mdbSplineBasis segT 0 j t) * α := by
              rw [← Finset.sum_mul]
        _ = (∑ i, mdbPeriodicBasisExt segS hms i s) * (∑ j, mdbSplineBasis segT 0 j t) * α := by
              rw [← Finset.sum_mul]
        _ = α := by rw [hS_pou, hT_pou, one_mul, one_mul]
    have h2 : tpCombExt segS segT hms (fun p ↦ inner ℝ (Fctrl p) v) (s, t) =
        inner ℝ (F (s, t)) v := by
      dsimp only [F]
      simp only [tpCombExt_apply, sum_inner, real_inner_smul_left, smul_eq_mul]
    calc
      tpCombExt segS segT hms c_err (s, t)
          = tpCombExt segS segT hms c (s, t) -
              tpCombExt segS segT hms (fun _ ↦ α) (s, t) -
              tpCombExt segS segT hms (fun p ↦ inner ℝ (Fctrl p) v) (s, t) := by
            simp only [tpCombExt_apply, c_err, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      _ = tpCombExt segS segT hms c (s, t) - α - inner ℝ (F (s, t)) v := by rw [h1, h2]
  have hderivS_err : ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0,
      tpCombDerivS segS segT hms c_err (s, t) =
        tpCombDerivS segS segT hms c (s, t) -
          inner ℝ (tpCombDerivS segS segT hms Fctrl (s, t)) v := by
    intro s hs t ht
    have hs_ioo : s ∈ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) := by
      rw [mem_composedDomain_iff] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hconst := tpCombExt_const_derivS segS segT hms hmt hsegS hsegT α hs_ioo ht
    have hlin : tpCombDerivS segS segT hms (fun p ↦ inner ℝ (Fctrl p) v) (s, t) =
        inner ℝ (tpCombDerivS segS segT hms Fctrl (s, t)) v := by
      simp only [tpCombDerivS_apply, sum_inner, real_inner_smul_left, smul_eq_mul]
    calc
      tpCombDerivS segS segT hms c_err (s, t)
          = tpCombDerivS segS segT hms c (s, t) -
              tpCombDerivS segS segT hms (fun _ ↦ α) (s, t) -
              tpCombDerivS segS segT hms (fun p ↦ inner ℝ (Fctrl p) v) (s, t) := by
            simp only [tpCombDerivS_apply, c_err, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      _ = tpCombDerivS segS segT hms c (s, t) -
            inner ℝ (tpCombDerivS segS segT hms Fctrl (s, t)) v := by rw [hconst, sub_zero, hlin]
  have hderivT_err : ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0,
      tpCombDerivT segS segT hms c_err (s, t) =
        tpCombDerivT segS segT hms c (s, t) -
          inner ℝ (tpCombDerivT segS segT hms Fctrl (s, t)) v := by
    intro s hs t ht
    have hs_icc : s ∈ Set.Icc (-(composedEnd segS 0)) (2 * composedEnd segS 0) := by
      rw [mem_composedDomain_iff] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hconst := tpCombExt_const_derivT segS segT hms hmt hsegS hsegT α hs_icc ht
    have hlin : tpCombDerivT segS segT hms (fun p ↦ inner ℝ (Fctrl p) v) (s, t) =
        inner ℝ (tpCombDerivT segS segT hms Fctrl (s, t)) v := by
      simp only [tpCombDerivT_apply, sum_inner, real_inner_smul_left, smul_eq_mul]
    calc
      tpCombDerivT segS segT hms c_err (s, t)
          = tpCombDerivT segS segT hms c (s, t) -
              tpCombDerivT segS segT hms (fun _ ↦ α) (s, t) -
              tpCombDerivT segS segT hms (fun p ↦ inner ℝ (Fctrl p) v) (s, t) := by
            simp only [tpCombDerivT_apply, c_err, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      _ = tpCombDerivT segS segT hms c (s, t) -
            inner ℝ (tpCombDerivT segS segT hms Fctrl (s, t)) v := by rw [hconst, sub_zero, hlin]
  have hE0 : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms c_err (s, tPole) = 0 := by
    intro s hs
    have hs_icc : s ∈ Set.Icc (-(composedEnd segS 0)) (2 * composedEnd segS 0) := by
      rw [mem_composedDomain_iff] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [htpComb_err (s, tPole) hs_icc htPole_mem]
    dsimp only [F]
    rw [(hc_pole s hs).1, hF0 s hs, inner_zero_left, sub_self, sub_zero]
  have hET0 : ∀ s ∈ composedDomain segS 0, tpCombDerivT segS segT hms c_err (s, tPole) = 0 := by
    intro s hs
    rw [hderivT_err s hs tPole htPole_mem, (hc_pole s hs).2, sub_self]
  have hmvt_err : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0,
      |t - tPole| ≤ δ →
      ‖tpCombExt segS segT hms c_err (s, t)‖ ≤ ε * |t - tPole| ∧
        ‖tpCombDerivS segS segT hms c_err (s, t)‖ ≤ ε * |t - tPole| ∧
        ‖tpCombDerivT segS segT hms c_err (s, t)‖ ≤ ε := by
    intro ε hε
    rcases htPole with rfl | rfl
    · obtain ⟨δ, hδ, hbd⟩ := tpCombExt_pole_mvt_bounds segS segT hms hmt hsegS hsegT c_err hE0
        hET0 hε
      refine ⟨δ, hδ, fun s hs t ht hle ↦ ?_⟩
      have h0 : 0 ≤ t := ((mem_composedDomain_iff _ _ _).mp ht).1
      simpa only [sub_zero, abs_of_nonneg h0] using hbd s hs t ht (by
        simpa only [sub_zero, abs_of_nonneg h0] using hle)
    · obtain ⟨δ, hδ, hbd⟩ := tpCombExt_top_pole_mvt_bounds segS segT hms hmt hsegS hsegT c_err hE0
        hET0 hε
      refine ⟨δ, hδ, fun s hs t ht hle ↦ ?_⟩
      have hT : t ≤ composedEnd segT 0 := ((mem_composedDomain_iff _ _ _).mp ht).2
      have hab : |t - composedEnd segT 0| = composedEnd segT 0 - t := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hT)]
      rw [hab] at hle ⊢
      exact hbd s hs t ht hle
  obtain ⟨c_lb, hc_lb_pos, hrlb_bd⟩ := hrlb
  have hpush_0 : genPushforward segS segT hms Fctrl tPole c 0 = α := by
    conv_lhs => rw [← hF0 0 h0S]
    rw [genPushforward_eq_tpCombExt segS segT hms hsegS Fctrl tPole htPole_mem hF0
      hseam c (fun s hs ↦ (hc_pole s hs).1) ⟨by linarith, by linarith⟩ htPole_mem]
    exact (hc_pole 0 h0S).1
  have hf_pole : HasFDerivWithinAt (genPushforward segS segT hms Fctrl tPole c)
      (innerSL ℝ v) Ωhat 0 := by
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbd⟩ := hmvt_err (ε * c_lb) (mul_pos hε hc_lb_pos)
    rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff]
    refine ⟨c_lb * δ, mul_pos hc_lb_pos hδ, fun y ⟨hyB, hyΩ⟩ ↦ ?_⟩
    rw [Set.mem_ofPred_eq, sub_zero, hpush_0, innerSL_apply_apply, real_inner_comm]
    rcases eq_or_ne y 0 with rfl | hy_ne
    · simp [hpush_0]
    · obtain ⟨⟨s, t⟩, hst, rfl⟩ := hyΩ
      rw [mem_tpDomain_iff] at hst
      have hs_ioo : s ∈ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) := by
        rw [mem_composedDomain_iff] at hst; exact ⟨by linarith [hst.1.1], by linarith [hst.1.2]⟩
      have hs_icc : s ∈ Set.Icc (-(composedEnd segS 0)) (2 * composedEnd segS 0) :=
        ⟨hs_ioo.1.le, hs_ioo.2.le⟩
      have hpush_y := genPushforward_eq_tpCombExt segS segT hms hsegS Fctrl tPole
        htPole_mem hF0 hseam c (fun s' hs' ↦ (hc_pole s' hs').1) hs_ioo hst.2
      change genPushforward segS segT hms Fctrl tPole c (F (s, t)) =
        tpCombExt segS segT hms c (s, t) at hpush_y
      rw [hpush_y, ← htpComb_err (s, t) hs_icc hst.2]
      have hdist_le : c_lb * |t - tPole| ≤ ‖F (s, t)‖ :=
        hrlb_bd (s, t) ((mem_tpDomain_iff _ _ _).mpr hst)
      have hnorm_lt : ‖F (s, t)‖ < c_lb * δ := by simpa [Metric.mem_ball, dist_zero_right] using hyB
      have ht_le_δ : |t - tPole| ≤ δ := (lt_of_mul_lt_mul_left (hdist_le.trans_lt hnorm_lt)
        hc_lb_pos.le).le
      calc
        ‖tpCombExt segS segT hms c_err (s, t)‖
            ≤ (ε * c_lb) * |t - tPole| := (hbd s hst.1 t hst.2 ht_le_δ).1
        _ = ε * (c_lb * |t - tPole|) := by ring
        _ ≤ ε * ‖F (s, t)‖ := mul_le_mul_of_nonneg_left hdist_le hε.le
  refine ⟨hf_pole, ?_⟩
  have hs_sub : composedDomain segS 0 ⊆ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) :=
    fun s hs ↦ by rw [mem_composedDomain_iff] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcS_cp : IsCompact (composedDomain segS 0) := by
    rw [composedDomain_def]; exact isCompact_Icc
  have hcS_ne : (composedDomain segS 0).Nonempty := ⟨0, h0S⟩
  have hcont_T_S : ContinuousOn (fun s ↦ tpCombDerivT segS segT hms Fctrl (s, tPole))
      (composedDomain segS 0) :=
    (continuousOn_tpCombDerivT segS segT hms hmt hsegS hsegT Fctrl).comp
      (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs_sub hs, htPole_mem⟩
  have hcont_ST_S : ContinuousOn (fun s ↦ tpCombDerivST segS segT hms Fctrl (s, tPole))
      (composedDomain segS 0) :=
    (continuousOn_tpCombDerivST segS segT hms hmt hsegS hsegT Fctrl).comp
      (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs_sub hs, htPole_mem⟩
  have hcont_det : ContinuousOn (fun s ↦ |polarDet (tpCombDerivST segS segT hms Fctrl (s, tPole))
      (tpCombDerivT segS segT hms Fctrl (s, tPole))|) (composedDomain segS 0) := by
    have h0a : ContinuousOn (fun s ↦ tpCombDerivST segS segT hms Fctrl (s, tPole) 0)
        (composedDomain segS 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hcont_ST_S
    have h0b : ContinuousOn (fun s ↦ tpCombDerivST segS segT hms Fctrl (s, tPole) 1)
        (composedDomain segS 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hcont_ST_S
    have h1a : ContinuousOn (fun s ↦ tpCombDerivT segS segT hms Fctrl (s, tPole) 0)
        (composedDomain segS 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hcont_T_S
    have h1b : ContinuousOn (fun s ↦ tpCombDerivT segS segT hms Fctrl (s, tPole) 1)
        (composedDomain segS 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hcont_T_S
    simp_rw [polarDet_def]
    exact ((h0a.mul h1b).sub (h0b.mul h1a)).abs
  obtain ⟨s_det, hs_det, hmin_det⟩ := hcS_cp.exists_isMinOn hcS_ne hcont_det
  let c_det := |polarDet (tpCombDerivST segS segT hms Fctrl (s_det, tPole))
    (tpCombDerivT segS segT hms Fctrl (s_det, tPole))|
  have hc_det_pos : 0 < c_det := abs_pos.mpr (hdet_pole s_det hs_det)
  obtain ⟨s_T, _, hmax_T⟩ := hcS_cp.exists_isMaxOn hcS_ne hcont_T_S.norm
  let C_T := ‖tpCombDerivT segS segT hms Fctrl (s_T, tPole)‖ + 1
  have hC_T_pos : 0 < C_T := by positivity
  obtain ⟨s_ST, _, hmax_ST⟩ := hcS_cp.exists_isMaxOn hcS_ne hcont_ST_S.norm
  let C_ST := ‖tpCombDerivST segS segT hms Fctrl (s_ST, tPole)‖ + 1
  have hC_ST_pos : 0 < C_ST := by positivity
  let ε_F := min 1 (c_det / (4 * (C_T + C_ST)))
  have hε_F_pos : 0 < ε_F := by positivity
  have htp_cp : IsCompact (tpDomain segS segT) := by
    rw [tpDomain_def, composedDomain_def, composedDomain_def]
    exact isCompact_Icc.prod isCompact_Icc
  have hucT_F : UniformContinuousOn (tpCombDerivT segS segT hms Fctrl) (tpDomain segS segT) :=
    htp_cp.uniformContinuousOn_of_continuous
      ((continuousOn_tpCombDerivT segS segT hms hmt hsegS hsegT Fctrl).mono
        (tpDomain_def segS segT ▸ Set.prod_mono hs_sub Set.Subset.rfl))
  have hucST_F : UniformContinuousOn (tpCombDerivST segS segT hms Fctrl) (tpDomain segS segT) :=
    htp_cp.uniformContinuousOn_of_continuous
      ((continuousOn_tpCombDerivST segS segT hms hmt hsegS hsegT Fctrl).mono
        (tpDomain_def segS segT ▸ Set.prod_mono hs_sub Set.Subset.rfl))
  rw [Metric.uniformContinuousOn_iff] at hucT_F hucST_F
  obtain ⟨δ₁, hδ₁, hTbound_F⟩ := hucT_F ε_F hε_F_pos
  obtain ⟨δ₂, hδ₂, hSTbound_F⟩ := hucST_F ε_F hε_F_pos
  let δ_F := min δ₁ δ₂ / 2
  have hδ_F_pos : 0 < δ_F := by positivity
  have hs_F0 : ∀ s ∈ composedDomain segS 0, tpCombDerivS segS segT hms Fctrl (s, tPole) = 0 := by
    intro s hs
    have hd := tpCombExt_hasDerivAt_S segS segT hms hsegS Fctrl (hs_sub hs) tPole
    have hconst : (fun s' ↦ F (s', tPole)) =ᶠ[𝓝 s] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hs_sub hs)] with s' hs'
      dsimp only [F]
      by_cases hneg : s' < 0
      · have hs1 : s' + composedEnd segS 0 ∈ composedDomain segS 0 := by
          rw [mem_composedDomain_iff]; exact ⟨by linarith [hs'.1], by linarith⟩
        rw [← tpCombExt_add_period segS segT hms hsegS Fctrl
          ⟨hs'.1.le, by linarith [hneg, hLs]⟩ tPole]
        exact hF0 _ hs1
      · by_cases hle : s' ≤ composedEnd segS 0
        · exact hF0 s' ((mem_composedDomain_iff _ _ _).mpr ⟨not_lt.mp hneg, hle⟩)
        · have hs'_gt : composedEnd segS 0 < s' := not_le.mp hle
          have hs1 : s' - composedEnd segS 0 ∈ composedDomain segS 0 := by
            rw [mem_composedDomain_iff]; exact ⟨by linarith, by linarith [hs'.2]⟩
          rw [← sub_add_cancel s' (composedEnd segS 0),
            tpCombExt_add_period segS segT hms hsegS Fctrl
              ⟨by linarith [hs'_gt, hLs], by linarith [hs'.2]⟩ tPole]
          exact hF0 _ hs1
    exact (hd.congr_of_eventuallyEq hconst.symm).deriv.symm.trans (by simp)
  have hF_approx : ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0, |t - tPole| ≤ δ_F →
      ‖tpCombDerivT segS segT hms Fctrl (s, t) - tpCombDerivT segS segT hms Fctrl (s, tPole)‖ ≤
          ε_F ∧
        ‖tpCombDerivS segS segT hms Fctrl (s, t) -
          (t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole)‖ ≤ ε_F * |t - tPole| := by
    intro s hs t ht htd
    have hdist_T : ∀ τ ∈ composedDomain segT 0, |τ - tPole| ≤ δ_F →
        ‖tpCombDerivT segS segT hms Fctrl (s, τ) - tpCombDerivT segS segT hms Fctrl (s, tPole)‖ ≤
          ε_F := by
      intro τ hτ hτd
      have hdist : dist (s, τ) (s, tPole) < δ₁ := by
        have h1 : |τ - tPole| < δ₁ := by
          dsimp [δ_F] at hτd; linarith [min_le_left δ₁ δ₂, hδ₁, hδ₂]
        simp only [Prod.dist_eq, Real.dist_eq, dist_self, max_lt_iff]
        exact ⟨hδ₁, h1⟩
      have h := hTbound_F (s, τ) ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hτ⟩)
        (s, tPole) ((mem_tpDomain_iff _ _ _).mpr ⟨hs, htPole_mem⟩) hdist
      rw [dist_eq_norm] at h
      exact h.le
    have hdist_ST : ∀ τ ∈ composedDomain segT 0, |τ - tPole| ≤ δ_F →
        ‖tpCombDerivST segS segT hms Fctrl (s, τ) -
          tpCombDerivST segS segT hms Fctrl (s, tPole)‖ ≤ ε_F := by
      intro τ hτ hτd
      have hdist : dist (s, τ) (s, tPole) < δ₂ := by
        have h1 : |τ - tPole| < δ₂ := by
          dsimp [δ_F] at hτd; linarith [min_le_right δ₁ δ₂, hδ₁, hδ₂]
        simp only [Prod.dist_eq, Real.dist_eq, dist_self, max_lt_iff]
        exact ⟨hδ₂, h1⟩
      have h := hSTbound_F (s, τ) ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hτ⟩)
        (s, tPole) ((mem_tpDomain_iff _ _ _).mpr ⟨hs, htPole_mem⟩) hdist
      rw [dist_eq_norm] at h
      exact h.le
    refine ⟨hdist_T t ht htd, ?_⟩
    rcases htPole with rfl | rfl
    · have ht_nonneg : 0 ≤ t := ((mem_composedDomain_iff _ _ _).mp ht).1
      have hIcc_sub : Set.Icc 0 t ⊆ composedDomain segT 0 := fun τ hτ ↦
        (mem_composedDomain_iff _ _ _).mpr
          ⟨hτ.1, hτ.2.trans ((mem_composedDomain_iff _ _ _).mp ht).2⟩
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
        (f := fun τ ↦ tpCombDerivS segS segT hms Fctrl (s, τ) -
          τ • tpCombDerivST segS segT hms Fctrl (s, 0))
        (f' := fun τ ↦ tpCombDerivST segS segT hms Fctrl (s, τ) -
          tpCombDerivST segS segT hms Fctrl (s, 0))
        (fun τ hτ ↦ by
          have hd1 := (tpCombDerivS_hasDerivWithinAt_T segS segT hmt hsegT hms Fctrl s
            (hIcc_sub hτ)).mono hIcc_sub
          have hd2 := ((hasDerivWithinAt_id τ (Set.Icc 0 t)).smul_const
            (tpCombDerivST segS segT hms Fctrl (s, 0)))
          simpa only [Pi.sub_def, id_eq, one_smul] using hd1.sub hd2)
        (fun τ hτ ↦ hdist_ST τ (hIcc_sub ⟨hτ.1, hτ.2.le⟩) (by
          rw [sub_zero, abs_of_nonneg hτ.1]
          exact hτ.2.le.trans (by simpa [sub_zero, abs_of_nonneg ht_nonneg] using htd)))
        t ⟨ht_nonneg, le_rfl⟩
      simpa [hs_F0 s hs, sub_zero, abs_of_nonneg ht_nonneg] using hmvt
    · have ht_le : t ≤ composedEnd segT 0 := ((mem_composedDomain_iff _ _ _).mp ht).2
      have ht_nonneg : 0 ≤ t := ((mem_composedDomain_iff _ _ _).mp ht).1
      let T := composedEnd segT 0
      have hIcc_sub : Set.Icc 0 (T - t) ⊆ (fun u ↦ T - u) ⁻¹' composedDomain segT 0 :=
        fun u hu ↦ (mem_composedDomain_iff _ _ _).mpr
          ⟨by linarith [hu.2], by linarith [hu.1, ht_nonneg]⟩
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := T - t)
        (f := fun u ↦ tpCombDerivS segS segT hms Fctrl (s, T - u) +
          u • tpCombDerivST segS segT hms Fctrl (s, T))
        (f' := fun u ↦ -tpCombDerivST segS segT hms Fctrl (s, T - u) +
          tpCombDerivST segS segT hms Fctrl (s, T))
        (fun u hu ↦ by
          have hu' : T - u ∈ composedDomain segT 0 := hIcc_sub hu
          have hg : HasDerivWithinAt (fun t' ↦ tpCombDerivS segS segT hms Fctrl (s, t'))
              (tpCombDerivST segS segT hms Fctrl (s, T - u)) (composedDomain segT 0) (T - u) :=
            tpCombDerivS_hasDerivWithinAt_T segS segT hmt hsegT hms Fctrl s hu'
          have hh : HasDerivWithinAt (fun x ↦ T - x) (-1) (Set.Icc 0 (T - t)) u :=
            (hasDerivWithinAt_id u (Set.Icc 0 (T - t))).const_sub T
          have hd1 := hg.scomp u hh hIcc_sub
          have hd2 := (hasDerivWithinAt_id u (Set.Icc 0 (T - t))).smul_const
            (tpCombDerivST segS segT hms Fctrl (s, T))
          simpa only [Pi.add_def, Function.comp_def, id_eq, neg_one_smul, one_smul]
            using hd1.add hd2)
        (fun u hu ↦ by
          have hrw : -tpCombDerivST segS segT hms Fctrl (s, T - u) +
              tpCombDerivST segS segT hms Fctrl (s, T) =
              -(tpCombDerivST segS segT hms Fctrl (s, T - u) -
                tpCombDerivST segS segT hms Fctrl (s, T)) := by abel
          rw [hrw, norm_neg]
          refine hdist_ST (T - u) (hIcc_sub ⟨hu.1, hu.2.le⟩) ?_
          rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hu.1]
          have hab : |t - T| = T - t := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_le)]
          have htd' : T - t ≤ δ_F := by
            dsimp only [T] at hab ⊢
            rwa [← hab]
          exact hu.2.le.trans htd')
        (T - t) ⟨sub_nonneg.mpr ht_le, le_rfl⟩
      have h0_eq : tpCombDerivS segS segT hms Fctrl (s, T - 0) +
          (0 : ℝ) • tpCombDerivST segS segT hms Fctrl (s, T) = 0 := by
        rw [sub_zero, zero_smul, add_zero]
        exact hs_F0 s hs
      have h1_eq : tpCombDerivS segS segT hms Fctrl (s, T - (T - t)) +
          (T - t) • tpCombDerivST segS segT hms Fctrl (s, T) =
          tpCombDerivS segS segT hms Fctrl (s, t) -
            (t - T) • tpCombDerivST segS segT hms Fctrl (s, T) := by
        rw [sub_sub_cancel, show (T - t) • tpCombDerivST segS segT hms Fctrl (s, T) =
          -((t - T) • tpCombDerivST segS segT hms Fctrl (s, T)) by rw [← neg_smul, neg_sub],
          ← sub_eq_add_neg]
      rw [h0_eq, h1_eq, sub_zero, sub_zero] at hmvt
      have hab : |t - T| = T - t := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_le)]
      change _ ≤ ε_F * |t - T|
      rw [hab]
      exact hmvt
  let K_s := 4 * C_T / c_det
  let K_t := 4 * C_ST / c_det
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let ε_E := ε / (K_s + K_t + 1)
  have hK_nonneg : 0 ≤ K_s + K_t := by positivity
  have hε_E_pos : 0 < ε_E := div_pos hε (by linarith)
  obtain ⟨δ_E, hδ_E_pos, hbd_E⟩ := hmvt_err ε_E hε_E_pos
  refine ⟨c_lb * min δ_F δ_E, mul_pos hc_lb_pos (lt_min hδ_F_pos hδ_E_pos), fun y hyΩ hy_dist ↦ ?_⟩
  rw [hf_pole.fderivWithin (hUd 0 h0_mem_Ω)]
  rcases eq_or_ne y 0 with rfl | hy_ne
  · rw [hf_pole.fderivWithin (hUd 0 h0_mem_Ω), dist_self]; exact hε
  · obtain ⟨⟨s, t⟩, hst, rfl⟩ := hyΩ
    rw [mem_tpDomain_iff] at hst
    have ht_ne : t ≠ tPole := by
      intro heq; apply hy_ne; rw [heq]; exact hF0 s hst.1
    have hdist_le : c_lb * |t - tPole| ≤ ‖F (s, t)‖ :=
      hrlb_bd (s, t) ((mem_tpDomain_iff _ _ _).mpr hst)
    have hnorm_lt : ‖F (s, t)‖ < c_lb * min δ_F δ_E := by
      simpa [dist_zero_right] using hy_dist
    have ht_lt : |t - tPole| ≤ min δ_F δ_E :=
      (lt_of_mul_lt_mul_left (hdist_le.trans_lt hnorm_lt) hc_lb_pos.le).le
    have ht_F := ht_lt.trans (min_le_left _ _)
    have ht_E := ht_lt.trans (min_le_right _ _)
    have ht_pos : 0 < |t - tPole| := abs_pos.mpr (sub_ne_zero.mpr ht_ne)
    obtain ⟨hbdT_F, hbdS_F⟩ := hF_approx s hst.1 t hst.2 ht_F
    obtain ⟨_, hbdS_E, hbdT_E⟩ := hbd_E s hst.1 t hst.2 ht_E
    have hT_le_CT : ‖tpCombDerivT segS segT hms Fctrl (s, t)‖ ≤ C_T := by
      have hbase : ‖tpCombDerivT segS segT hms Fctrl (s, tPole)‖ ≤
          ‖tpCombDerivT segS segT hms Fctrl (s_T, tPole)‖ := hmax_T hst.1
      have htri := norm_le_norm_add_norm_sub' (tpCombDerivT segS segT hms Fctrl (s, t))
        (tpCombDerivT segS segT hms Fctrl (s, tPole))
      linarith [min_le_left (1 : ℝ) (c_det / (4 * (C_T + C_ST)))]
    have hS_le_CST : ‖tpCombDerivS segS segT hms Fctrl (s, t)‖ ≤ C_ST * |t - tPole| := by
      have hbase : ‖tpCombDerivST segS segT hms Fctrl (s, tPole)‖ ≤
          ‖tpCombDerivST segS segT hms Fctrl (s_ST, tPole)‖ := hmax_ST hst.1
      have htri : ‖tpCombDerivS segS segT hms Fctrl (s, t)‖ ≤
          ‖tpCombDerivS segS segT hms Fctrl (s, t) -
            (t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole)‖ +
          ‖(t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole)‖ :=
        norm_le_norm_sub_add _ _
      rw [norm_smul, Real.norm_eq_abs] at htri
      have hm1 : |t - tPole| * ‖tpCombDerivST segS segT hms Fctrl (s, tPole)‖ ≤
          |t - tPole| * ‖tpCombDerivST segS segT hms Fctrl (s_ST, tPole)‖ :=
        mul_le_mul_of_nonneg_left hbase (abs_nonneg _)
      have hm2 : ε_F * |t - tPole| ≤ 1 * |t - tPole| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      nlinarith
    have hdet_lb : (c_det / 2) * |t - tPole| ≤
        |polarDet (tpCombDerivS segS segT hms Fctrl (s, t))
          (tpCombDerivT segS segT hms Fctrl (s, t))| := by
      have h0det : c_det ≤ |polarDet (tpCombDerivST segS segT hms Fctrl (s, tPole))
          (tpCombDerivT segS segT hms Fctrl (s, tPole))| := hmin_det hst.1
      have hdiff_det :
          |polarDet (tpCombDerivS segS segT hms Fctrl (s, t))
              (tpCombDerivT segS segT hms Fctrl (s, t)) -
            (t - tPole) * polarDet (tpCombDerivST segS segT hms Fctrl (s, tPole))
              (tpCombDerivT segS segT hms Fctrl (s, tPole))| ≤ (c_det / 2) * |t - tPole| := by
        rw [← polarDet_smul_left, polarDet_sub_polarDet]
        have h1 := abs_polarDet_le
          (tpCombDerivS segS segT hms Fctrl (s, t) -
            (t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole))
          (tpCombDerivT segS segT hms Fctrl (s, t))
        have h2 := abs_polarDet_le
          ((t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole))
          (tpCombDerivT segS segT hms Fctrl (s, t) - tpCombDerivT segS segT hms Fctrl (s, tPole))
        rw [norm_smul, Real.norm_eq_abs] at h2
        have h1' : 2 * ‖tpCombDerivS segS segT hms Fctrl (s, t) -
            (t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole)‖ *
            ‖tpCombDerivT segS segT hms Fctrl (s, t)‖ ≤ 2 * ε_F * C_T * |t - tPole| := by
          have hm := mul_le_mul hbdS_F hT_le_CT (norm_nonneg _) (by positivity)
          have hm2 := mul_le_mul_of_nonneg_left hm zero_le_two
          calc
            2 * ‖tpCombDerivS segS segT hms Fctrl (s, t) -
                  (t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole)‖ *
                ‖tpCombDerivT segS segT hms Fctrl (s, t)‖
                = 2 * (‖tpCombDerivS segS segT hms Fctrl (s, t) -
                    (t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole)‖ *
                  ‖tpCombDerivT segS segT hms Fctrl (s, t)‖) := mul_assoc _ _ _
            _ ≤ 2 * (ε_F * |t - tPole| * C_T) := hm2
            _ = 2 * ε_F * C_T * |t - tPole| := by ring
        have h2' : 2 * (|t - tPole| * ‖tpCombDerivST segS segT hms Fctrl (s, tPole)‖) *
            ‖tpCombDerivT segS segT hms Fctrl (s, t) -
              tpCombDerivT segS segT hms Fctrl (s, tPole)‖ ≤
            2 * ε_F * C_ST * |t - tPole| := by
          have hst_le : ‖tpCombDerivST segS segT hms Fctrl (s, tPole)‖ ≤ C_ST :=
            (hmax_ST hst.1).trans (le_add_of_nonneg_right zero_le_one)
          have hm1 : |t - tPole| * ‖tpCombDerivST segS segT hms Fctrl (s, tPole)‖ ≤
              |t - tPole| * C_ST := mul_le_mul_of_nonneg_left hst_le (abs_nonneg _)
          have hm2 := mul_le_mul hm1 hbdT_F (norm_nonneg _) (by positivity)
          have hm3 := mul_le_mul_of_nonneg_left hm2 zero_le_two
          calc
            2 * (|t - tPole| * ‖tpCombDerivST segS segT hms Fctrl (s, tPole)‖) *
                ‖tpCombDerivT segS segT hms Fctrl (s, t) -
                  tpCombDerivT segS segT hms Fctrl (s, tPole)‖
                = 2 * ((|t - tPole| * ‖tpCombDerivST segS segT hms Fctrl (s, tPole)‖) *
                  ‖tpCombDerivT segS segT hms Fctrl (s, t) -
                    tpCombDerivT segS segT hms Fctrl (s, tPole)‖) := mul_assoc _ _ _
            _ ≤ 2 * (|t - tPole| * C_ST * ε_F) := hm3
            _ = 2 * ε_F * C_ST * |t - tPole| := by ring
        have hε_mul : 2 * ε_F * (C_T + C_ST) ≤ c_det / 2 := by
          have hdiv : ε_F ≤ c_det / (4 * (C_T + C_ST)) := min_le_right _ _
          have hpos_sum : 0 < C_T + C_ST := by positivity
          calc
            2 * ε_F * (C_T + C_ST) ≤ 2 * (c_det / (4 * (C_T + C_ST))) * (C_T + C_ST) := by
              gcongr
            _ = c_det / 2 := by
              have hne : C_T + C_ST ≠ 0 := hpos_sum.ne'
              field_simp [hne]; norm_num
        calc
          |polarDet (tpCombDerivS segS segT hms Fctrl (s, t) -
                (t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole))
              (tpCombDerivT segS segT hms Fctrl (s, t)) +
            polarDet ((t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole))
              (tpCombDerivT segS segT hms Fctrl (s, t) -
                tpCombDerivT segS segT hms Fctrl (s, tPole))|
              ≤ |polarDet (tpCombDerivS segS segT hms Fctrl (s, t) -
                    (t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole))
                  (tpCombDerivT segS segT hms Fctrl (s, t))| +
                |polarDet ((t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole))
                  (tpCombDerivT segS segT hms Fctrl (s, t) -
                    tpCombDerivT segS segT hms Fctrl (s, tPole))| := abs_add_le _ _
          _ ≤ 2 * ‖tpCombDerivS segS segT hms Fctrl (s, t) -
                  (t - tPole) • tpCombDerivST segS segT hms Fctrl (s, tPole)‖ *
                ‖tpCombDerivT segS segT hms Fctrl (s, t)‖ +
              2 * (|t - tPole| * ‖tpCombDerivST segS segT hms Fctrl (s, tPole)‖) *
                ‖tpCombDerivT segS segT hms Fctrl (s, t) -
                  tpCombDerivT segS segT hms Fctrl (s, tPole)‖ := add_le_add h1 h2
          _ ≤ 2 * ε_F * C_T * |t - tPole| + 2 * ε_F * C_ST * |t - tPole| := add_le_add h1' h2'
          _ = 2 * ε_F * (C_T + C_ST) * |t - tPole| := by ring
          _ ≤ (c_det / 2) * |t - tPole| := mul_le_mul_of_nonneg_right hε_mul (abs_nonneg _)
      have hmul_c : c_det * |t - tPole| ≤ |t - tPole| *
          |polarDet (tpCombDerivST segS segT hms Fctrl (s, tPole))
            (tpCombDerivT segS segT hms Fctrl (s, tPole))| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left h0det (abs_nonneg _)
      have hsub : c_det * |t - tPole| -
          |polarDet (tpCombDerivS segS segT hms Fctrl (s, t))
            (tpCombDerivT segS segT hms Fctrl (s, t))| ≤ (c_det / 2) * |t - tPole| := by
        have hrev := abs_sub_abs_le_abs_sub
          ((t - tPole) * polarDet (tpCombDerivST segS segT hms Fctrl (s, tPole))
            (tpCombDerivT segS segT hms Fctrl (s, tPole)))
          (polarDet (tpCombDerivS segS segT hms Fctrl (s, t))
            (tpCombDerivT segS segT hms Fctrl (s, t)))
        rw [abs_sub_comm] at hrev
        have hstep := hrev.trans hdiff_det
        rw [abs_mul] at hstep
        exact (sub_le_sub_right hmul_c _).trans hstep
      calc
        (c_det / 2) * |t - tPole| = c_det * |t - tPole| - (c_det / 2) * |t - tPole| := by ring
        _ ≤ |polarDet (tpCombDerivS segS segT hms Fctrl (s, t))
              (tpCombDerivT segS segT hms Fctrl (s, t))| := sub_le_comm.mp hsub
    have hD_pos : 0 < |polarDet (tpCombDerivS segS segT hms Fctrl (s, t))
        (tpCombDerivT segS segT hms Fctrl (s, t))| :=
      lt_of_lt_of_le (by positivity) hdet_lb
    have hD_ne : polarDet (tpCombDerivS segS segT hms Fctrl (s, t))
        (tpCombDerivT segS segT hms Fctrl (s, t)) ≠ 0 := hdet_pos s hst.1 t hst.2 ht_ne
    have hfderiv_y : fderivWithin ℝ (genPushforward segS segT hms Fctrl tPole c) Ωhat (F (s, t)) =
        (polarJacobianMap (tpCombDerivS segS segT hms c (s, t))
            (tpCombDerivT segS segT hms c (s, t))).comp
          (polarJacobianInv (tpCombDerivS segS segT hms Fctrl (s, t))
            (tpCombDerivT segS segT hms Fctrl (s, t))) :=
      (haway s hst.1 t hst.2 ht_ne).fderivWithin
        (hUd (F (s, t)) ⟨(s, t), (mem_tpDomain_iff _ _ _).mpr hst, rfl⟩)
    rw [dist_eq_norm, hfderiv_y]
    have hnorm_diff : ‖(polarJacobianMap (tpCombDerivS segS segT hms c (s, t))
            (tpCombDerivT segS segT hms c (s, t))).comp
          (polarJacobianInv (tpCombDerivS segS segT hms Fctrl (s, t))
            (tpCombDerivT segS segT hms Fctrl (s, t))) - innerSL ℝ v‖ ≤
        (K_s + K_t) * ε_E := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      let uF := tpCombDerivS segS segT hms Fctrl (s, t)
      let vF := tpCombDerivT segS segT hms Fctrl (s, t)
      let dsdt := polarJacobianInv uF vF w
      let ds := dsdt.1
      let dt := dsdt.2
      have hw_eq : ds • uF + dt • vF = w := by
        have hcomp := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
          f w) (polarJacobianMap_comp_inv hD_ne)
        simpa [polarJacobianMap_apply, dsdt, ds, dt] using hcomp
      have hval_diff :
          ((polarJacobianMap (tpCombDerivS segS segT hms c (s, t))
              (tpCombDerivT segS segT hms c (s, t))).comp
            (polarJacobianInv uF vF) - innerSL ℝ v) w =
          ds * tpCombDerivS segS segT hms c_err (s, t) +
            dt * tpCombDerivT segS segT hms c_err (s, t) := by
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          polarJacobianMap_apply, smul_eq_mul, innerSL_apply_apply]
        change ds * tpCombDerivS segS segT hms c (s, t) +
            dt * tpCombDerivT segS segT hms c (s, t) - inner ℝ v w = _
        rw [← hw_eq, real_inner_comm, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hderivS_err s hst.1 t hst.2, hderivT_err s hst.1 t hst.2]
        ring
      have hds_bd : |ds| ≤ K_s * ‖w‖ / |t - tPole| := by
        have hds_eq : ds = (vF 1 * w 0 - vF 0 * w 1) / polarDet uF vF := by
          dsimp [ds, dsdt]; rw [polarJacobianInv_apply]
        rw [hds_eq, abs_div]
        have hnum : |vF 1 * w 0 - vF 0 * w 1| ≤ 2 * C_T * ‖w‖ := by
          have h1 := mul_le_mul ((abs_euclidean2_le vF 1).trans hT_le_CT)
            (abs_euclidean2_le w 0) (abs_nonneg _) hC_T_pos.le
          have h2 := mul_le_mul ((abs_euclidean2_le vF 0).trans hT_le_CT)
            (abs_euclidean2_le w 1) (abs_nonneg _) hC_T_pos.le
          rw [← abs_mul] at h1 h2
          calc
            |vF 1 * w 0 - vF 0 * w 1| ≤ |vF 1 * w 0| + |vF 0 * w 1| := abs_sub _ _
            _ ≤ C_T * ‖w‖ + C_T * ‖w‖ := add_le_add h1 h2
            _ = 2 * C_T * ‖w‖ := by ring
        calc
          |vF 1 * w 0 - vF 0 * w 1| / |polarDet uF vF|
              ≤ (2 * C_T * ‖w‖) / ((c_det / 2) * |t - tPole|) :=
                div_le_div₀ (by positivity) hnum (by positivity) hdet_lb
          _ = K_s * ‖w‖ / |t - tPole| := by
                dsimp [K_s]; field_simp [hc_det_pos.ne', ht_pos.ne']; norm_num; ring
      have hdt_bd : |dt| ≤ K_t * ‖w‖ := by
        have hdt_eq : dt = (-uF 1 * w 0 + uF 0 * w 1) / polarDet uF vF := by
          dsimp [dt, dsdt]; rw [polarJacobianInv_apply]
        rw [hdt_eq, abs_div]
        have hnum : |-uF 1 * w 0 + uF 0 * w 1| ≤ 2 * (C_ST * |t - tPole|) * ‖w‖ := by
          have h1 := mul_le_mul ((abs_euclidean2_le uF 1).trans hS_le_CST)
            (abs_euclidean2_le w 0) (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul ((abs_euclidean2_le uF 0).trans hS_le_CST)
            (abs_euclidean2_le w 1) (abs_nonneg _) (by positivity)
          rw [← abs_mul] at h1 h2
          calc
            |-uF 1 * w 0 + uF 0 * w 1| ≤ |-uF 1 * w 0| + |uF 0 * w 1| := abs_add_le _ _
            _ = |-(uF 1 * w 0)| + |uF 0 * w 1| := by rw [neg_mul]
            _ = |uF 1 * w 0| + |uF 0 * w 1| := by rw [abs_neg]
            _ ≤ C_ST * |t - tPole| * ‖w‖ + C_ST * |t - tPole| * ‖w‖ := add_le_add h1 h2
            _ = 2 * (C_ST * |t - tPole|) * ‖w‖ := by ring
        calc
          |-uF 1 * w 0 + uF 0 * w 1| / |polarDet uF vF|
              ≤ (2 * (C_ST * |t - tPole|) * ‖w‖) / ((c_det / 2) * |t - tPole|) :=
                div_le_div₀ (by positivity) hnum (by positivity) hdet_lb
          _ = K_t * ‖w‖ := by
                dsimp [K_t]; field_simp [hc_det_pos.ne', ht_pos.ne']; norm_num; ring
      rw [hval_diff, Real.norm_eq_abs]
      have hS_term : |ds * tpCombDerivS segS segT hms c_err (s, t)| ≤ K_s * ε_E * ‖w‖ := by
        rw [abs_mul]
        calc
          |ds| * |tpCombDerivS segS segT hms c_err (s, t)|
              ≤ (K_s * ‖w‖ / |t - tPole|) * (ε_E * |t - tPole|) :=
                mul_le_mul hds_bd (by simpa [Real.norm_eq_abs] using hbdS_E)
                  (abs_nonneg _) (by positivity)
          _ = K_s * ε_E * ‖w‖ := by field_simp [ht_pos.ne']
      have hT_term : |dt * tpCombDerivT segS segT hms c_err (s, t)| ≤ K_t * ε_E * ‖w‖ := by
        rw [abs_mul]
        calc
          |dt| * |tpCombDerivT segS segT hms c_err (s, t)|
              ≤ (K_t * ‖w‖) * ε_E :=
                mul_le_mul hdt_bd (by simpa [Real.norm_eq_abs] using hbdT_E)
                  (abs_nonneg _) (by positivity)
          _ = K_t * ε_E * ‖w‖ := by ring
      calc
        |ds * tpCombDerivS segS segT hms c_err (s, t) +
            dt * tpCombDerivT segS segT hms c_err (s, t)|
            ≤ |ds * tpCombDerivS segS segT hms c_err (s, t)| +
              |dt * tpCombDerivT segS segT hms c_err (s, t)| := abs_add_le _ _
        _ ≤ K_s * ε_E * ‖w‖ + K_t * ε_E * ‖w‖ := add_le_add hS_term hT_term
        _ = (K_s + K_t) * ε_E * ‖w‖ := by ring
    refine lt_of_le_of_lt hnorm_diff ?_
    calc
      (K_s + K_t) * ε_E = ((K_s + K_t) / (K_s + K_t + 1)) * ε := by
        dsimp [ε_E]; ring
      _ < 1 * ε := by
        refine mul_lt_mul_of_pos_right ?_ hε
        rw [div_lt_one (by linarith)]
        linarith
      _ = ε := one_mul ε

theorem contDiffOn_genPushforward {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (Fctrl : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin 2))
    (tPole : ℝ) (htPole : tPole = 0 ∨ tPole = composedEnd segT 0)
    (hF0 : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms Fctrl (s, tPole) = 0)
    (hseam : ∀ st₁ ∈ tpDomain segS segT, ∀ st₂ ∈ tpDomain segS segT,
      tpCombExt segS segT hms Fctrl st₁ = tpCombExt segS segT hms Fctrl st₂ →
        (st₁.2 = tPole ∧ st₂.2 = tPole) ∨
          (st₁.2 = st₂.2 ∧ (st₁.1 = st₂.1 ∨
            (st₁.1 = 0 ∧ st₂.1 = composedEnd segS 0) ∨
            (st₁.1 = composedEnd segS 0 ∧ st₂.1 = 0))))
    (hrlb : ∃ c_lb : ℝ, 0 < c_lb ∧
      ∀ st ∈ tpDomain segS segT, c_lb * |st.2 - tPole| ≤ ‖tpCombExt segS segT hms Fctrl st‖)
    (hdet_pos : ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0, t ≠ tPole →
      polarDet (tpCombDerivS segS segT hms Fctrl (s, t))
        (tpCombDerivT segS segT hms Fctrl (s, t)) ≠ 0)
    (hdet_pole : ∀ s ∈ composedDomain segS 0,
      polarDet (tpCombDerivST segS segT hms Fctrl (s, tPole))
        (tpCombDerivT segS segT hms Fctrl (s, tPole)) ≠ 0)
    (hUd : UniqueDiffOn ℝ (tpCombExt segS segT hms Fctrl '' tpDomain segS segT))
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) {α β γ : ℝ}
    (hc_pole : ∀ s ∈ composedDomain segS 0,
      tpCombExt segS segT hms c (s, tPole) = α ∧
        tpCombDerivT segS segT hms c (s, tPole) =
          inner ℝ (tpCombDerivT segS segT hms Fctrl (s, tPole)) !₂[β, γ]) :
    ContDiffOn ℝ 1 (genPushforward segS segT hms Fctrl tPole c)
        (tpCombExt segS segT hms Fctrl '' tpDomain segS segT) ∧
      HasFDerivWithinAt (genPushforward segS segT hms Fctrl tPole c)
        (innerSL ℝ !₂[β, γ])
        (tpCombExt segS segT hms Fctrl '' tpDomain segS segT) 0 := by
  have hLt := origin_lt_composedEnd segT 0 hmt hsegT
  have htPole_mem : tPole ∈ composedDomain segT 0 := by
    rcases htPole with rfl | rfl
    · exact (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, hLt.le⟩
    · exact (mem_composedDomain_iff _ _ _).mpr ⟨hLt.le, le_rfl⟩
  let F := tpCombExt segS segT hms Fctrl
  let Ωhat := F '' tpDomain segS segT
  have haway_both : ∀ s₀ ∈ composedDomain segS 0, ∀ t₀ ∈ composedDomain segT 0, t₀ ≠ tPole →
      HasFDerivWithinAt (genPushforward segS segT hms Fctrl tPole c)
        ((polarJacobianMap (tpCombDerivS segS segT hms c (s₀, t₀))
            (tpCombDerivT segS segT hms c (s₀, t₀))).comp
          (polarJacobianInv (tpCombDerivS segS segT hms Fctrl (s₀, t₀))
            (tpCombDerivT segS segT hms Fctrl (s₀, t₀))))
        Ωhat (F (s₀, t₀)) ∧
      ContinuousWithinAt
        (fderivWithin ℝ (genPushforward segS segT hms Fctrl tPole c) Ωhat) Ωhat (F (s₀, t₀)) := by
    intro s₀ hs₀ t₀ ht₀ ht₀_ne
    have ht₀_bounds := (mem_composedDomain_iff _ _ _).mp ht₀
    rcases htPole with rfl | rfl
    · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_bounds.1 ht₀_ne.symm
      exact away_from_pole_hasFDerivWithinAt_and_continuous segS segT hms hmt hsegS hsegT
        Fctrl 0 htPole_mem hF0 hseam hdet_pos hUd c (fun s hs ↦ (hc_pole s hs).1) hs₀ ht₀
        (Set.Icc (t₀ / 2) (composedEnd segT 0)) (Set.Ioi (t₀ / 2))
        (fun t ht ↦ (mem_composedDomain_iff _ _ _).mpr ⟨by linarith [ht.1], ht.2⟩)
        isCompact_Icc isOpen_Ioi (show t₀ / 2 < t₀ by linarith)
        (fun t ⟨ht1, ht2⟩ ↦ ⟨ht2.le, ((mem_composedDomain_iff _ _ _).mp ht1).2⟩)
        (fun t ht ↦ by linarith [ht.1])
    · have ht₀_lt : t₀ < composedEnd segT 0 := lt_of_le_of_ne ht₀_bounds.2 ht₀_ne
      exact away_from_pole_hasFDerivWithinAt_and_continuous segS segT hms hmt hsegS hsegT
        Fctrl (composedEnd segT 0) htPole_mem hF0 hseam hdet_pos hUd c
        (fun s hs ↦ (hc_pole s hs).1) hs₀ ht₀
        (Set.Icc 0 ((t₀ + composedEnd segT 0) / 2)) (Set.Iio ((t₀ + composedEnd segT 0) / 2))
        (fun t ht ↦ (mem_composedDomain_iff _ _ _).mpr ⟨ht.1, by linarith [ht.2]⟩)
        isCompact_Icc isOpen_Iio (show t₀ < (t₀ + composedEnd segT 0) / 2 by linarith)
        (fun t ⟨ht1, ht2⟩ ↦ ⟨((mem_composedDomain_iff _ _ _).mp ht1).1, ht2.le⟩)
        (fun t ht ↦ by linarith [ht.2])
  obtain ⟨hf_pole, hcont_pole⟩ := pole_hasFDerivWithinAt_and_continuous segS segT hms hmt hsegS
    hsegT Fctrl tPole htPole hF0 hseam hrlb hdet_pos hdet_pole hUd c hc_pole
    (fun s₀ hs₀ t₀ ht₀ ht₀_ne ↦ (haway_both s₀ hs₀ t₀ ht₀ ht₀_ne).1)
  have hdiff : DifferentiableOn ℝ (genPushforward segS segT hms Fctrl tPole c) Ωhat := by
    rintro y ⟨⟨s, t⟩, hst, rfl⟩
    rw [mem_tpDomain_iff] at hst
    by_cases ht_eq : t = tPole
    · dsimp only [F]
      rw [ht_eq, hF0 s hst.1]
      exact hf_pole.differentiableWithinAt
    · exact (haway_both s hst.1 t hst.2 ht_eq).1.differentiableWithinAt
  have hcont_fd : ContinuousOn (fderivWithin ℝ (genPushforward segS segT hms Fctrl tPole c) Ωhat)
      Ωhat := by
    rintro y ⟨⟨s, t⟩, hst, rfl⟩
    rw [mem_tpDomain_iff] at hst
    by_cases ht_eq : t = tPole
    · dsimp only [F]
      rw [ht_eq, hF0 s hst.1]
      exact hcont_pole
    · exact (haway_both s hst.1 t hst.2 ht_eq).2
  refine ⟨contDiffOn_succ_of_fderivWithin (n := (0 : ℕ)) hdiff (by simp) ?_, hf_pole⟩
  exact contDiffOn_zero.mpr hcont_fd

end Papers.arxiv_2012_03229
