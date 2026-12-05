module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaid Laadjal, Nacer Adjeroud, "Sharp
   estimates for the unique solution of the Hadamard-type two-point fractional boundary value
   problems", arXiv:2008.05301 (v1), https://arxiv.org/abs/2008.05301. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.DirichletGreen
public import Papers.arxiv_2008_05301.Defs

import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Introductory Existence and Uniqueness Theorems for Classical, RL, and Caputo BVPs

Formalizes the three introductory two-point boundary value problem existence and uniqueness
theorems cited in Section 1 of Laadjal and Adjeroud (`arXiv:2008.05301v1`), using standard Lean
axioms:

- **Theorem 1** (Kelley--Peterson, Theorem 7.7, Eq. (1), `main.tex:107-118`): unique solvability of
  the classical two-point BVP $u''(x) = \mathcal{F}(x, u(x))$ on $(a, b)$, $u(a) = A$, $u(b) = B$,
  under $(H_1)$ and $b - a < 2\sqrt{2 / K}$.
- **Theorem 2** (Ferreira 2016, Eq. (2), `main.tex:134-139`): unique solvability of the
  Riemann--Liouville fractional two-point BVP
  ${}^{\mathcal{R}}\mathfrak{D}_{a^+}^\sigma u(x) = -\mathcal{F}(x, u(x))$ ($1 < \sigma \le 2$),
  $u(a) = 0$, $u(b) = B$, under $(H_1)$ and the sharp interval-length bound.
- **Repaired Theorem 3** (Ferreira 2019, Eq. (3), `main.tex:155-166`): exact evaluation and upper
  bound of $\int_a^b |G_C(x, \tau)|\,\mathrm{d}\tau$ using the repaired sign-change point
  `caputoZeroPoint` and `ferreiraCaputoBound`, linear Caputo Green equivalence, and unique
  solvability of the Caputo fractional two-point BVP under $(H_1)$ and $M(\sigma, a, b) < 1 / K$.

## Main declarations

- `Papers.arxiv_2008_05301.isClassicalBVP_iff_green_integral`
- `Papers.arxiv_2008_05301.theorem_1_kelley_peterson`
- `Papers.arxiv_2008_05301.isRLBVP_iff_green_integral`
- `Papers.arxiv_2008_05301.theorem_2_ferreira_rl`
- `Papers.arxiv_2008_05301.caputoGreen`
- `Papers.arxiv_2008_05301.integral_abs_caputoGreen_eq`
- `Papers.arxiv_2008_05301.integral_abs_caputoGreen_le_ferreiraCaputoBound`
- `Papers.arxiv_2008_05301.isCaputoBVP_iff_green_integral`
- `Papers.arxiv_2008_05301.theorem_3_ferreira_caputo`
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Real Topology

namespace Papers.arxiv_2008_05301

/-! ### Shared Integral-Operator Continuity and Banach Contraction Infrastructure -/

private lemma continuousOn_kernel_integral {a b : ℝ} {G : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (fun x ↦ ∫ τ in a..b, G x τ) (Icc a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  have hcont_set : ContinuousOn (fun x ↦ ∫ τ in Ioc a b, G x τ) (Icc a b) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_
      (integrableOn_const (by simp)) ?_
    · intro x hx
      exact ((hG.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hx, hτ⟩).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact hC (x, τ) ⟨hx, Ioc_subset_Icc_self hτ⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact hG.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, Ioc_subset_Icc_self hτ⟩
  exact hcont_set.congr fun x _ ↦ intervalIntegral.integral_of_le hab

private lemma exists_unique_fredholm {a b K M : ℝ} {G : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} (hab : a < b)
    (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b))
    (hh : ContinuousOn h (Icc a b))
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hH1 : SatisfiesH1 a b K F) (hM_nn : 0 ≤ M)
    (hG_bound : ∀ x ∈ Icc a b, (∫ τ in a..b, |G x τ|) ≤ M) (hKM : K * M < 1) :
    (∃ u : ℝ → ℝ, ContinuousOn u (Icc a b) ∧
      ∀ x ∈ Icc a b, u x = (∫ τ in a..b, G x τ * F τ (u τ)) + h x) ∧
    ∀ u₁ u₂ : ℝ → ℝ,
      (ContinuousOn u₁ (Icc a b) ∧
        ∀ x ∈ Icc a b, u₁ x = (∫ τ in a..b, G x τ * F τ (u₁ τ)) + h x) →
      (ContinuousOn u₂ (Icc a b) ∧
        ∀ x ∈ Icc a b, u₂ x = (∫ τ in a..b, G x τ * F τ (u₂ τ)) + h x) →
      EqOn u₁ u₂ (Icc a b) := by
  rcases (satisfiesH1_iff ..).mp hH1 with ⟨hK, hLip⟩
  let q : ℝ≥0 := ⟨K * M, mul_nonneg hK.le hM_nn⟩
  have hq : q < 1 := by exact_mod_cast hKM
  let clamp : ℝ → Icc a b := fun x ↦
    ⟨max a (min x b), le_max_left a _, max_le hab.le (min_le_right x b)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  have hclamp_eq : ∀ {x : ℝ} (hx : x ∈ Icc a b), clamp x = ⟨x, hx⟩ := fun hx ↦ by
    ext; simp only [clamp, min_eq_left hx.2, max_eq_right hx.1]
  let extFun : C(Icc a b, ℝ) → ℝ → ℝ := fun u x ↦ u (clamp x)
  have hext_cont : ∀ u : C(Icc a b, ℝ), Continuous (extFun u) := fun u ↦
    u.continuous.comp hclamp_cont
  have hy_cont : ∀ u : C(Icc a b, ℝ), ContinuousOn (fun τ ↦ F τ (extFun u τ)) (Icc a b) :=
    fun u ↦ hF.comp (continuousOn_id.prodMk (hext_cont u).continuousOn) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hR_cont : ∀ u : C(Icc a b, ℝ),
      ContinuousOn (fun x ↦ (∫ τ in a..b, G x τ * F τ (extFun u τ)) + h x) (Icc a b) := fun u ↦ by
    refine (continuousOn_kernel_integral hab.le ?_).add hh
    have hF_snd : ContinuousOn (fun p : ℝ × ℝ ↦ F p.2 (extFun u p.2)) (Icc a b ×ˢ Icc a b) :=
      (hy_cont u).comp continuousOn_snd fun _ hp ↦ hp.2
    exact hG.mul hF_snd
  let R : C(Icc a b, ℝ) → C(Icc a b, ℝ) := fun u ↦
    ⟨fun x ↦ (∫ τ in a..b, G x.1 τ * F τ (extFun u τ)) + h x.1,
      continuousOn_iff_continuous_domRestrict.mp (hR_cont u)⟩
  have hcontract : ContractingWith q R := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (mul_nonneg q.coe_nonneg (norm_nonneg _))).mpr fun x ↦ ?_
    rw [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    have hGx : ContinuousOn (G x.1) (Icc a b) :=
      hG.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨x.2, hτ⟩
    have hi1 : IntervalIntegrable (fun τ ↦ G x.1 τ * F τ (extFun u τ)) volume a b :=
      (hGx.mul (hy_cont u)).intervalIntegrable_of_Icc hab.le
    have hi2 : IntervalIntegrable (fun τ ↦ G x.1 τ * F τ (extFun v τ)) volume a b :=
      (hGx.mul (hy_cont v)).intervalIntegrable_of_Icc hab.le
    have hdiff : R u x - R v x =
        ∫ τ in a..b, G x.1 τ * (F τ (extFun u τ) - F τ (extFun v τ)) := by
      change ((∫ τ in a..b, G x.1 τ * F τ (extFun u τ)) + h x.1) -
        ((∫ τ in a..b, G x.1 τ * F τ (extFun v τ)) + h x.1) = _
      rw [add_sub_add_right_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hdiff]
    calc |∫ τ in a..b, G x.1 τ * (F τ (extFun u τ) - F τ (extFun v τ))|
        ≤ ∫ τ in a..b, |G x.1 τ * (F τ (extFun u τ) - F τ (extFun v τ))| :=
          intervalIntegral.abs_integral_le_integral_abs hab.le
      _ ≤ ∫ τ in a..b, |G x.1 τ| * (K * ‖u - v‖) := by
          refine intervalIntegral.integral_mono_on hab.le
            ((hGx.mul ((hy_cont u).sub (hy_cont v))).abs.intervalIntegrable_of_Icc hab.le)
            ((hGx.abs.mul continuousOn_const).intervalIntegrable_of_Icc hab.le) fun τ hτ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |F τ (extFun u τ) - F τ (extFun v τ)|
              ≤ K * |extFun u τ - extFun v τ| := hLip τ hτ _ _
            _ = K * ‖(u - v) (clamp τ)‖ := by
                simp only [extFun, ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
            _ ≤ K * ‖u - v‖ :=
                mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (u - v) _) hK.le
      _ = (∫ τ in a..b, |G x.1 τ|) * (K * ‖u - v‖) := intervalIntegral.integral_mul_const _ _
      _ ≤ M * (K * ‖u - v‖) :=
          mul_le_mul_of_nonneg_right (hG_bound x.1 x.2) (mul_nonneg hK.le (norm_nonneg _))
      _ = (q : ℝ) * ‖u - v‖ := by change _ = (K * M) * ‖u - v‖; ring
  obtain ⟨u₀, hfix, _, _⟩ := hcontract.exists_fixedPoint (0 : C(Icc a b, ℝ))
    (by rw [edist_dist]; exact ENNReal.ofReal_ne_top)
  constructor
  · refine ⟨extFun u₀, (hext_cont u₀).continuousOn, fun x hx ↦ ?_⟩
    have hx_eq : R u₀ ⟨x, hx⟩ = u₀ ⟨x, hx⟩ := DFunLike.congr_fun hfix ⟨x, hx⟩
    have hlhs : extFun u₀ x = u₀ ⟨x, hx⟩ := by simp only [extFun, hclamp_eq hx]
    rw [hlhs, ← hx_eq]; rfl
  · intro u₁ u₂ ⟨hu₁_c, hu₁_eq⟩ ⟨hu₂_c, hu₂_eq⟩
    have hfixed : ∀ u : ℝ → ℝ, ContinuousOn u (Icc a b) →
        (∀ x ∈ Icc a b, u x = (∫ τ in a..b, G x τ * F τ (u τ)) + h x) →
        ∃ v : C(Icc a b, ℝ), Function.IsFixedPt R v ∧
          ∀ x (hx : x ∈ Icc a b), v ⟨x, hx⟩ = u x := fun u hu_c hu_eq ↦ by
      let v : C(Icc a b, ℝ) := ⟨fun x ↦ u x.1, continuousOn_iff_continuous_domRestrict.mp hu_c⟩
      refine ⟨v, ?_, fun _ _ ↦ rfl⟩
      ext ⟨x, hx⟩
      change (∫ τ in a..b, G x τ * F τ (extFun v τ)) + h x = u x
      rw [hu_eq x hx]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hab.le] at hτ
      simp only [extFun, hclamp_eq hτ, v]; rfl
    obtain ⟨v₁, hv₁_fix, hv₁_eq⟩ := hfixed u₁ hu₁_c hu₁_eq
    obtain ⟨v₂, hv₂_fix, hv₂_eq⟩ := hfixed u₂ hu₂_c hu₂_eq
    have hv_eq : v₁ = v₂ :=
      (hcontract.fixedPoint_unique hv₁_fix).trans (hcontract.fixedPoint_unique hv₂_fix).symm
    intro x hx; rw [← hv₁_eq x hx, hv_eq, hv₂_eq x hx]

/-! ### Shared Calculus and Fractional-Integral Helpers -/

private lemma gamma_two : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]

private lemma rpow_eq_mul_rpow_sub_one {x σ : ℝ} (hx : 0 < x) :
    x ^ σ = x * x ^ (σ - 1) := by
  conv_lhs => rw [show σ = 1 + (σ - 1) by ring]
  rw [Real.rpow_add hx, Real.rpow_one]

private lemma rlIntegral_two_props {a b : ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hy : ContinuousOn y (Icc a b)) :
    ContinuousOn (riemannLiouvilleIntegral 2 a y) (Icc a b) ∧
      ContDiffOn ℝ 2 (riemannLiouvilleIntegral 2 a y) (Ioo a b) ∧
      ∀ x ∈ Ioo a b, iteratedDeriv 2 (riemannLiouvilleIntegral 2 a y) x = y x :=
  ⟨continuousOn_riemannLiouvilleIntegral two_pos hab.le hy,
   by simpa only [Nat.cast_ofNat] using
     contDiffOn_riemannLiouvilleIntegral_nat (n := 2) (by norm_num) hy,
   fun x hx ↦ by
     simpa only [Nat.cast_ofNat] using
       iteratedDeriv_riemannLiouvilleIntegral_nat (n := 2) (by norm_num) hy hx⟩

private lemma iteratedDeriv_two_affine (A c a x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ A + c * (t - a)) x = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t : ℝ ↦ A + c * (t - a)) = fun _ ↦ c by ext t; simp, deriv_const]

private lemma eq_affine_of_iteratedDeriv_two_eq_zero {a b : ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hw_cont : ContinuousOn w (Icc a b))
    (hw_cd : ContDiffOn ℝ 2 w (Ioo a b))
    (hw2 : ∀ x ∈ Ioo a b, iteratedDeriv 2 w x = 0) :
    ∃ c : ℝ, ∀ x ∈ Icc a b, w x = w a + c * (x - a) := by
  have hw_d1 : ContDiffOn ℝ 1 (deriv w) (Ioo a b) :=
    hw_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  let c : ℝ := deriv w ((a + b) / 2)
  have hdw : ∀ x ∈ Ioo a b, deriv w x = c := by
    intro x hx
    have h_mvt : ∀ {p q : ℝ}, p < q → p ∈ Ioo a b → q ∈ Ioo a b → deriv w p = deriv w q := by
      intro p q hpq hp hq
      have hcd : ContinuousOn (deriv w) (Icc p q) :=
        hw_d1.continuousOn.mono fun t ht ↦ ⟨hp.1.trans_le ht.1, ht.2.trans_lt hq.2⟩
      have hd0 : ∀ t ∈ Ioo p q, HasDerivAt (deriv w) 0 t := fun t ht ↦ by
        have ht_ab : t ∈ Ioo a b := ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩
        have h := ((hw_d1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioo.mem_nhds ht_ab)).hasDerivAt
        have h0 : deriv (deriv w) t = 0 := by
          simpa [iteratedDeriv_succ, iteratedDeriv_one] using hw2 t ht_ab
        rwa [h0] at h
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (deriv w) (fun _ ↦ 0) hpq hcd hd0
      have hsub : (deriv w q - deriv w p) / (q - p) = 0 := hslope.symm
      rw [div_eq_zero_iff] at hsub
      rcases hsub with h | h
      · linarith
      · exact absurd h (sub_pos.mpr hpq).ne'
    rcases lt_trichotomy x ((a + b) / 2) with hlt | rfl | hgt
    · exact h_mvt hlt hx hm
    · rfl
    · exact (h_mvt hgt hm hx).symm
  refine ⟨c, fun x hx ↦ ?_⟩
  rcases hx.1.eq_or_lt with rfl | hax
  · simp
  · let g : ℝ → ℝ := fun t ↦ w t - c * (t - a)
    have hg_cont : ContinuousOn g (Icc a x) :=
      (hw_cont.mono (Icc_subset_Icc_right hx.2)).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hg_deriv : ∀ t ∈ Ioo a x, HasDerivAt g 0 t := fun t ht ↦ by
      have ht_ab : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_le hx.2⟩
      have hw_t : HasDerivAt w c t := by
        rw [← hdw t ht_ab]
        exact ((hw_cd.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Ioo.mem_nhds ht_ab)).hasDerivAt
      have hlin : HasDerivAt (fun s ↦ c * (s - a)) c t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul c
      have hsub : HasDerivAt g (c - c) t := hw_t.sub hlin
      simpa [sub_self] using hsub
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hax hg_cont hg_deriv
    have hsub : (g x - g a) / (x - a) = 0 := hslope.symm
    rw [div_eq_zero_iff] at hsub
    rcases hsub with h | h
    · dsimp only [g] at h; linarith
    · exact absurd h (sub_pos.mpr hax).ne'

private lemma rlIntegral_eq_intervalIntegral {α a t : ℝ} {g : ℝ → ℝ} (hat : a ≤ t) :
    riemannLiouvilleIntegral α a g t =
      ∫ u in a..t, ((t - u) ^ (α - 1) / Real.Gamma α) * g u := by
  rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hat,
    integral_Ioc_eq_integral_Ioo]
  simp_rw [smul_eq_mul]

private lemma rlIntegral_two_eq_intervalIntegral {a t : ℝ} {g : ℝ → ℝ} (hat : a ≤ t) :
    riemannLiouvilleIntegral 2 a g t = ∫ u in a..t, (t - u) * g u := by
  rw [rlIntegral_eq_intervalIntegral hat]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, gamma_two, div_one]

private lemma eq_zero_of_riemannLiouvilleIntegral_eq_zero {β a b : ℝ} {w : ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hab : a < b) (hw : ContinuousOn w (Icc a b))
    (hzero : ∀ t ∈ Icc a b, riemannLiouvilleIntegral β a w t = 0) :
    ∀ t ∈ Icc a b, w t = 0 := by
  have hint0 : ∀ t ∈ Icc a b, riemannLiouvilleIntegral 1 a w t = 0 := fun t ht ↦ by
    have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hβ1) hβ0 hw ht
    rw [sub_add_cancel] at hsemi
    rw [← hsemi, riemannLiouvilleIntegral_congr (g := (0 : ℝ → ℝ))
      (fun s hs ↦ hzero s ⟨hs.1.le, hs.2.le.trans ht.2⟩), riemannLiouvilleIntegral_zero]
  have hsub : Icc a b ⊆ {t ∈ Icc a b | w t = 0} := by
    conv_lhs => rw [← closure_Ioo hab.ne]
    refine closure_minimal (fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ?_⟩)
      (hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    have h1 := iteratedDeriv_riemannLiouvilleIntegral_nat (n := 1) le_rfl hw ht
    rw [Nat.cast_one, iteratedDeriv_one] at h1
    have h2 : deriv (riemannLiouvilleIntegral 1 a w) t = 0 := by
      rw [← deriv_const t (0 : ℝ)]
      exact Filter.EventuallyEq.deriv_eq <| by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hint0 s (Ioo_subset_Icc_self hs)
    linarith
  exact fun t ht ↦ (hsub ht).2

private lemma riemannLiouvilleIntegral_two_sub_mul_rpow {σ a t c : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ < 2) (hat : a ≤ t) :
    riemannLiouvilleIntegral (2 - σ) a (fun s ↦ c * (s - a) ^ (σ - 1)) t =
      c * Real.Gamma σ * (t - a) := by
  rcases hat.eq_or_lt with rfl | hlt
  · simp
  · rw [show (fun s : ℝ ↦ c * (s - a) ^ (σ - 1)) = c • fun s ↦ (s - a) ^ (σ - 1) from rfl,
      riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hσ2) (by linarith) hlt,
      show σ - 1 + 1 = σ by ring, show 2 - σ + (σ - 1) + 1 = 2 by ring,
      show 2 - σ + (σ - 1) = 1 by ring, Real.rpow_one, gamma_two, div_one]
    ring

private lemma hasDerivWithinAt_rlIntegral_zero_of_gt_one {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 1 < α) (hf : ContinuousOn f (Icc a b)) :
    HasDerivWithinAt (riemannLiouvilleIntegral α a f) 0 (Icc a b) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hlim : Tendsto (fun x : ℝ ↦ (M / Real.Gamma (α + 1)) * (x - a) ^ (α - 1))
      (𝓝[Icc a b \ {a}] a) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (M / Real.Gamma (α + 1)) * (x - a) ^ (α - 1)) a :=
      continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).rpow_const
        (Or.inr (sub_nonneg.mpr hα.le)))
    have h0 : (M / Real.Gamma (α + 1)) * (a - a) ^ (α - 1) = 0 := by
      rw [sub_self, Real.zero_rpow (sub_pos.mpr hα).ne', mul_zero]
    exact h0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hax : a < x := lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
  have hxa : 0 < x - a := sub_pos.mpr hax
  rw [slope_def_field, riemannLiouvilleIntegral_same, sub_zero, norm_div, Real.norm_eq_abs (x - a),
    abs_of_pos hxa]
  have hbd : ‖riemannLiouvilleIntegral α a f x‖ ≤ M * (x - a) ^ α / Real.Gamma (α + 1) :=
    norm_riemannLiouvilleIntegral_le (by linarith) hax.le fun t ht ↦
      hM t ⟨ht.1.le, ht.2.le.trans hx.1.2⟩
  calc ‖riemannLiouvilleIntegral α a f x‖ / (x - a)
      ≤ (M * (x - a) ^ α / Real.Gamma (α + 1)) / (x - a) := div_le_div_of_nonneg_right hbd hxa.le
    _ = (M / Real.Gamma (α + 1)) * (x - a) ^ (α - 1) := by
        rw [rpow_eq_mul_rpow_sub_one hxa]; field_simp [hxa.ne']

private lemma hasDerivWithinAt_rlIntegral_zero_of_hasDerivWithinAt_zero
    {β a b : ℝ} {w : ℝ → ℝ} (hβ : 0 < β)
    (hwa : w a = 0) (hw_deriv : HasDerivWithinAt w 0 (Icc a b) a) :
    HasDerivWithinAt (riemannLiouvilleIntegral β a w) 0 (Icc a b) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hw_deriv ⊢
  have hG : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hball : ∀ᶠ t in 𝓝[Icc a b \ {a}] a, ‖slope w a t‖ < 1 :=
    (Metric.tendsto_nhds.mp hw_deriv 1 one_pos).mono fun t ht ↦ by simpa [Real.dist_eq] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
  obtain ⟨δ, hδ, hδ_prop⟩ := hball
  have hlim : Tendsto (fun x : ℝ ↦ (x - a) ^ β / Real.Gamma (β + 1))
      (𝓝[Icc a b \ {a}] a) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (x - a) ^ β / Real.Gamma (β + 1)) a :=
      ((continuousAt_id.sub continuousAt_const).rpow_const (Or.inr hβ.le)).div_const _
    have h0 : (a - a) ^ β / Real.Gamma (β + 1) = 0 := by
      rw [sub_self, Real.zero_rpow hβ.ne', zero_div]
    exact h0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  have hnhds : Iio (a + δ) ∈ 𝓝[Icc a b \ {a}] a :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hnhds] with x hx hxδ
  have hax : a < x := lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
  have hxa : 0 < x - a := sub_pos.mpr hax
  rw [slope_def_field, riemannLiouvilleIntegral_same, sub_zero, norm_div, Real.norm_eq_abs (x - a),
    abs_of_pos hxa]
  have hbd : ‖riemannLiouvilleIntegral β a w x‖ ≤ (x - a) * (x - a) ^ β / Real.Gamma (β + 1) := by
    refine norm_riemannLiouvilleIntegral_le hβ hax.le fun t ht ↦ ?_
    have ht_dist : dist t a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      have hxδ' : x < a + δ := hxδ
      linarith [ht.2]
    have hsl := hδ_prop ht_dist ⟨⟨ht.1.le, ht.2.le.trans hx.1.2⟩, ne_of_gt ht.1⟩
    rw [slope_def_field, hwa, sub_zero, norm_div, Real.norm_eq_abs (t - a),
      abs_of_pos (sub_pos.mpr ht.1), div_lt_one (sub_pos.mpr ht.1)] at hsl
    exact hsl.le.trans (sub_le_sub_right ht.2.le a)
  calc ‖riemannLiouvilleIntegral β a w x‖ / (x - a)
      ≤ ((x - a) * (x - a) ^ β / Real.Gamma (β + 1)) / (x - a) :=
        div_le_div_of_nonneg_right hbd hxa.le
    _ = (x - a) ^ β / Real.Gamma (β + 1) := by field_simp [hxa.ne']

/-! ### Theorem 1: Kelley--Peterson Classical Two-Point BVP -/

private lemma integral_abs_classicalGreen_le {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    (∫ τ in a..b, |-ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b x τ|) ≤
      (b - a) ^ 2 / 8 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have heq : (∫ τ in a..b, |-ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b x τ|) =
      ∫ τ in a..b, ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b x τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hab.le] at hτ
    rw [abs_neg, abs_of_nonneg (ODE.profileGreenKernel_nonneg
      (ODE.fractionalPowerProfile_zero one_lt_two)
      (ODE.strictMonoOn_fractionalPowerProfile one_lt_two (b - a)).monotoneOn
      (ODE.concaveOn_fractionalPowerProfile one_le_two le_rfl (b - a))
      (by rw [ODE.fractionalPowerProfile_two]; exact hba) hx hτ)]
  have h := ODE.integral_profileGreenKernel_mul_eq_sub (ODE.fractionalPowerProfile_zero one_lt_two)
    (ODE.continuousOn_fractionalPowerProfile one_le_two (b - a)) hx
    (intervalIntegrable_const (c := (1 : ℝ)))
  simp only [mul_one, ODE.fractionalPowerProfile_two] at h
  have h1 : ∫ τ in a..b, (b - τ) = (b - a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ u) b, sub_self]; simp
  have h2 : ∫ τ in a..x, (x - τ) = (x - a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ u) x, sub_self]; simp
  have hval : ∫ τ in a..b, ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b x τ =
      (x - a) * (b - x) / 2 := by
    rw [h, h1, h2]; field_simp [hba.ne']; ring
  rw [heq, hval]
  nlinarith [sq_nonneg ((x - a) - (b - x))]

/-- Equivalence between the linear classical two-point BVP $u'' = y$ on $(a, b)$ with
$u(a) = A$, $u(b) = B$ and the Fredholm integral equation with the negated Dirichlet Green's
kernel $-G_2(x, \tau)$. -/
theorem isClassicalBVP_iff_green_integral {a b A B : ℝ} {y u : ℝ → ℝ}
    (hab : a < b) (hy : ContinuousOn y (Icc a b)) :
    IsClassicalBVP a b A B (fun x _ ↦ y x) u ↔
      ContinuousOn u (Icc a b) ∧
        ∀ x ∈ Icc a b, u x =
          (∫ τ in a..b, (-ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b x τ) * y τ) +
            (A + (B - A) * ((x - a) / (b - a))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨hI2_cont, hI2_cd, hI2_d2⟩ := rlIntegral_two_props hab hy
  have hgreen_eq : ∀ x ∈ Icc a b,
      (∫ τ in a..b, (-ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b x τ) * y τ) =
        riemannLiouvilleIntegral 2 a y x -
          ((x - a) / (b - a)) * riemannLiouvilleIntegral 2 a y b := fun x hx ↦ by
    have hmul : (∫ τ in a..b,
          (-ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b x τ) * y τ) =
        -(∫ τ in a..b, ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b x τ * y τ) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hmul, ODE.integral_profileGreenKernel_mul_eq_sub
      (ODE.fractionalPowerProfile_zero one_lt_two)
      (ODE.continuousOn_fractionalPowerProfile one_le_two (b - a)) hx
      (hy.intervalIntegrable_of_Icc hab.le)]
    simp only [ODE.fractionalPowerProfile_two]
    rw [← rlIntegral_two_eq_intervalIntegral hab.le, ← rlIntegral_two_eq_intervalIntegral hx.1]
    ring
  constructor
  · intro hsol
    rcases (isClassicalBVP_iff ..).mp hsol with ⟨hu_cont, hu_cd, hua, hub, heq⟩
    refine ⟨hu_cont, ?_⟩
    obtain ⟨c, hc⟩ := eq_affine_of_iteratedDeriv_two_eq_zero hab (hu_cont.sub hI2_cont)
      (hu_cd.sub hI2_cd) fun x hx ↦ by
        rw [iteratedDeriv_sub (hu_cd.contDiffAt (isOpen_Ioo.mem_nhds hx))
          (hI2_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)), heq x hx, hI2_d2 x hx, sub_self]
    have hwa : (u - riemannLiouvilleIntegral 2 a y) a = A := by
      simp [hua, riemannLiouvilleIntegral_same]
    have hcb : c = (B - A - riemannLiouvilleIntegral 2 a y b) / (b - a) := by
      have hb := hc b ⟨hab.le, le_rfl⟩
      rw [hwa] at hb; dsimp only [Pi.sub_apply] at hb; rw [hub] at hb
      rw [eq_div_iff hba.ne']; linarith
    intro x hx
    rw [hgreen_eq x hx]
    have hx' := hc x hx
    rw [hwa] at hx'; dsimp only [Pi.sub_apply] at hx'; rw [hcb] at hx'
    field_simp [hba.ne'] at hx' ⊢; linarith
  · rintro ⟨hu_cont, hu_eq⟩
    let c : ℝ := (B - A - riemannLiouvilleIntegral 2 a y b) / (b - a)
    let rhs : ℝ → ℝ := fun x ↦ riemannLiouvilleIntegral 2 a y x + (A + c * (x - a))
    have hu_rhs : EqOn u rhs (Icc a b) := fun x hx ↦ by
      rw [hu_eq x hx, hgreen_eq x hx]; dsimp only [rhs, c]; field_simp [hba.ne']; ring
    have haff_cd : ContDiffOn ℝ 2 (fun t : ℝ ↦ A + c * (t - a)) (Ioo a b) :=
      contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))
    rw [isClassicalBVP_iff]
    refine ⟨hu_cont, (hI2_cd.add haff_cd).congr (hu_rhs.mono Ioo_subset_Icc_self), ?_, ?_, ?_⟩
    · rw [hu_rhs ⟨le_rfl, hab.le⟩]; simp [rhs, riemannLiouvilleIntegral_same]
    · rw [hu_rhs ⟨hab.le, le_rfl⟩]; dsimp only [rhs, c]; field_simp [hba.ne']; ring
    · intro x hx
      rw [EqOn.iteratedDeriv_of_isOpen (hu_rhs.mono Ioo_subset_Icc_self) isOpen_Ioo 2 hx,
        iteratedDeriv_fun_add (hI2_cd.contDiffAt (isOpen_Ioo.mem_nhds hx))
          (haff_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)),
        hI2_d2 x hx, iteratedDeriv_two_affine, add_zero]

/-- Kelley--Peterson unique solvability for the classical two-point BVP
$u''(x) = \mathcal{F}(x, u(x))$ on $(a, b)$, $u(a) = A$, $u(b) = B$, under Lipschitz assumption
$(H_1)$ and the sharp interval-length condition $b - a < 2\sqrt{2 / K}$. -/
theorem theorem_1_kelley_peterson {a b A B K : ℝ} {F : ℝ → ℝ → ℝ}
    (hab : a < b) (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hH1 : SatisfiesH1 a b K F) (hbound : b - a < 2 * Real.sqrt (2 / K)) :
    (∃ u : ℝ → ℝ, IsClassicalBVP a b A B F u) ∧
      ∀ u₁ u₂ : ℝ → ℝ, IsClassicalBVP a b A B F u₁ → IsClassicalBVP a b A B F u₂ →
        EqOn u₁ u₂ (Icc a b) := by
  have hK : 0 < K := (satisfiesH1_iff ..).mp hH1 |>.1
  have hba : 0 < b - a := sub_pos.mpr hab
  have hKM : K * ((b - a) ^ 2 / 8) < 1 := by
    have hsq : (b - a) ^ 2 < (2 * Real.sqrt (2 / K)) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 / K)]) hbound
    rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_two hK.le)] at hsq
    have hmul : K * (b - a) ^ 2 < K * (2 ^ 2 * (2 / K)) := mul_lt_mul_of_pos_left hsq hK
    have hrhs : K * (2 ^ 2 * (2 / K)) = 8 := by field_simp [hK.ne']; norm_num
    linarith
  have hG_cont : ContinuousOn
      (Function.uncurry fun x τ ↦ -ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b x τ)
      (Icc a b ×ˢ Icc a b) :=
    (ODE.continuousOn_profileGreenKernel (ODE.fractionalPowerProfile_zero one_lt_two)
      (ODE.continuousOn_fractionalPowerProfile one_le_two (b - a))).neg
  have hh_cont : ContinuousOn (fun x ↦ A + (B - A) * ((x - a) / (b - a))) (Icc a b) :=
    continuousOn_const.add
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div_const _))
  obtain ⟨⟨u₀, hu₀_c, hu₀_eq⟩, huniq⟩ := exists_unique_fredholm hab hG_cont hh_cont hF hH1
    (by positivity) (fun x hx ↦ integral_abs_classicalGreen_le hab hx) hKM
  have hy_cont : ∀ u : ℝ → ℝ, ContinuousOn u (Icc a b) →
      ContinuousOn (fun τ ↦ F τ (u τ)) (Icc a b) := fun u hu ↦
    hF.comp (continuousOn_id.prodMk hu) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  constructor
  · exact ⟨u₀, by
      simpa only [isClassicalBVP_iff] using
        (isClassicalBVP_iff_green_integral hab (hy_cont u₀ hu₀_c)).mpr ⟨hu₀_c, hu₀_eq⟩⟩
  · intro u₁ u₂ h₁ h₂
    exact huniq u₁ u₂
      ((isClassicalBVP_iff_green_integral hab (hy_cont u₁ ((isClassicalBVP_iff ..).mp h₁).1)).mp
        (by simpa only [isClassicalBVP_iff] using h₁))
      ((isClassicalBVP_iff_green_integral hab (hy_cont u₂ ((isClassicalBVP_iff ..).mp h₂).1)).mp
        (by simpa only [isClassicalBVP_iff] using h₂))

/-! ### Theorem 2: Ferreira (2016) Riemann--Liouville Fractional Two-Point BVP -/

private lemma rpow_sub_one_mul_one_sub_le {σ t : ℝ} (hσ : 1 < σ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ (σ - 1) * (1 - t) ≤ (σ - 1) ^ (σ - 1) / σ ^ σ := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  let w₁ : ℝ := (σ - 1) / σ; let w₂ : ℝ := 1 / σ
  let p₁ : ℝ := (σ / (σ - 1)) * t; let p₂ : ℝ := σ * (1 - t)
  have hw₁ : 0 ≤ w₁ := div_nonneg hσ1.le hσ0.le
  have hw₂ : 0 ≤ w₂ := div_nonneg zero_le_one hσ0.le
  have hp₁ : 0 ≤ p₁ := mul_nonneg (div_nonneg hσ0.le hσ1.le) ht0
  have hp₂ : 0 ≤ p₂ := mul_nonneg hσ0.le (sub_nonneg.mpr ht1)
  have hamgm : p₁ ^ w₁ * p₂ ^ w₂ ≤ 1 :=
    (Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ hp₂
      (by dsimp only [w₁, w₂]; field_simp [hσ0.ne']; ring)).trans_eq
      (by dsimp only [w₁, w₂, p₁, p₂]; field_simp [hσ0.ne', hσ1.ne']; ring)
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hp₁ _) (Real.rpow_nonneg hp₂ _)) hamgm hσ0.le
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hp₁ _) (Real.rpow_nonneg hp₂ _),
    ← Real.rpow_mul hp₁, ← Real.rpow_mul hp₂,
    show w₁ * σ = σ - 1 by dsimp only [w₁]; field_simp [hσ0.ne'],
    show w₂ * σ = 1 by dsimp only [w₂]; field_simp [hσ0.ne'], Real.rpow_one] at hrpow
  dsimp only [p₁, p₂] at hrpow
  rw [Real.mul_rpow (div_nonneg hσ0.le hσ1.le) ht0, Real.div_rpow hσ0.le hσ1.le] at hrpow
  have hσ1pow_pos : 0 < (σ - 1) ^ (σ - 1) := Real.rpow_pos_of_pos hσ1 _
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hσ0 _), rpow_eq_mul_rpow_sub_one hσ0]
  have hmul := mul_le_mul_of_nonneg_right hrpow hσ1pow_pos.le
  rw [one_mul] at hmul
  have hlhs : σ ^ (σ - 1) / (σ - 1) ^ (σ - 1) * t ^ (σ - 1) * (σ * (1 - t)) *
      (σ - 1) ^ (σ - 1) = (σ * σ ^ (σ - 1)) * (t ^ (σ - 1) * (1 - t)) := by
    field_simp [hσ1pow_pos.ne']
  linarith

private lemma integral_abs_rlGreen_le {σ a b x : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hab : a < b) (hx : x ∈ Icc a b) :
    (∫ τ in a..b, |ODE.profileGreenKernel (ODE.fractionalPowerProfile σ) a b x τ|) ≤
      (σ - 1) ^ (σ - 1) * (b - a) ^ σ / (σ ^ (σ + 1) * Real.Gamma σ) := by
  have hσ0 : 0 < σ := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hGσ : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  have heq : (∫ τ in a..b, |ODE.profileGreenKernel (ODE.fractionalPowerProfile σ) a b x τ|) =
      ∫ τ in a..b, ODE.profileGreenKernel (ODE.fractionalPowerProfile σ) a b x τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ abs_of_nonneg ?_
    rw [uIcc_of_le hab.le] at hτ
    refine ODE.profileGreenKernel_nonneg (ODE.fractionalPowerProfile_zero hσ1)
      (ODE.strictMonoOn_fractionalPowerProfile hσ1 (b - a)).monotoneOn
      (ODE.concaveOn_fractionalPowerProfile hσ1.le hσ2 (b - a)) ?_ hx hτ
    rw [ODE.fractionalPowerProfile_def]; positivity
  have hval : ∫ τ in a..b, ODE.profileGreenKernel (ODE.fractionalPowerProfile σ) a b x τ =
      ((b - a) * (x - a) ^ (σ - 1) - (x - a) ^ σ) / Real.Gamma (σ + 1) := by
    have h := ODE.integral_profileGreenKernel_mul_eq_sub (ODE.fractionalPowerProfile_zero hσ1)
      (ODE.continuousOn_fractionalPowerProfile hσ1.le (b - a)) hx
      (intervalIntegrable_const (c := (1 : ℝ)))
    simp only [mul_one, ODE.fractionalPowerProfile_def] at h
    have hc : ∀ {u : ℝ}, a ≤ u →
        ∫ τ in a..u, (u - τ) ^ (σ - 1) / Real.Gamma σ = (u - a) ^ σ / Real.Gamma (σ + 1) :=
      fun hau ↦ by
        have hr := riemannLiouvilleIntegral_const hσ0 hau (1 : ℝ)
        rw [rlIntegral_eq_intervalIntegral hau] at hr
        simpa [smul_eq_mul, mul_one] using hr
    rw [h, hc hab.le, hc hx.1, rpow_eq_mul_rpow_sub_one (σ := σ) hba]
    have hba_ne : (b - a) ^ (σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
    field_simp [hGσ.ne', hba_ne]
  rw [heq, hval]
  have hG : Real.Gamma (σ + 1) = σ * Real.Gamma σ := Real.Gamma_add_one hσ0.ne'
  have hσ_succ : σ ^ (σ + 1) = σ ^ σ * σ := by rw [Real.rpow_add hσ0, Real.rpow_one]
  have hGpos : 0 < Real.Gamma (σ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hgoal_eq : (σ - 1) ^ (σ - 1) * (b - a) ^ σ / (σ ^ (σ + 1) * Real.Gamma σ) =
      ((σ - 1) ^ (σ - 1) / σ ^ σ * (b - a) ^ σ) / Real.Gamma (σ + 1) := by
    rw [hG, hσ_succ]
    field_simp [(Real.rpow_pos_of_pos hσ0 _).ne', hGσ.ne', hσ0.ne']
  rw [hgoal_eq]
  refine div_le_div_of_nonneg_right ?_ hGpos.le
  set t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hx.2 a)
  have hnum : (b - a) * (x - a) ^ (σ - 1) - (x - a) ^ σ = t ^ (σ - 1) * (1 - t) * (b - a) ^ σ := by
    rw [show x - a = t * (b - a) from (div_mul_cancel₀ _ hba.ne').symm,
      Real.mul_rpow ht0 hba.le, Real.mul_rpow ht0 hba.le, rpow_eq_mul_rpow_sub_one (σ := σ) hba]
    have ht_pow : t ^ σ = t * t ^ (σ - 1) := by
      rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
      · rw [← ht0', Real.zero_rpow hσ0.ne', zero_mul]
      · exact rpow_eq_mul_rpow_sub_one ht_pos
    rw [ht_pow]; ring
  rw [hnum]
  exact mul_le_mul_of_nonneg_right (rpow_sub_one_mul_one_sub_le hσ1 ht0 ht1)
    (Real.rpow_nonneg hba.le _)

/-- Equivalence between the linear Riemann--Liouville fractional two-point BVP
${}^{\mathcal{R}}\mathfrak{D}_{a^+}^\sigma u = -y$ on $(a, b)$ ($1 < \sigma \le 2$), $u(a) = 0$,
$u(b) = B$, and the Fredholm integral equation with the RL Green's kernel $G_\sigma(x, \tau)$. -/
theorem isRLBVP_iff_green_integral {σ a b B : ℝ} {y u : ℝ → ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hab : a < b) (hy : ContinuousOn y (Icc a b)) :
    IsRLBVP σ a b B (fun x _ ↦ y x) u ↔
      ContinuousOn u (Icc a b) ∧
        ∀ x ∈ Icc a b, u x =
          (∫ τ in a..b, ODE.profileGreenKernel (ODE.fractionalPowerProfile σ) a b x τ * y τ) +
            B * ((x - a) / (b - a)) ^ (σ - 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases hσ2.eq_or_lt with rfl | hσ2_lt
  · have hcl := isClassicalBVP_iff_green_integral (A := 0) (B := B) (y := fun x ↦ -y x) (u := u)
      hab hy.neg
    have h1 : IsRLBVP 2 a b B (fun x _ ↦ y x) u ↔
        IsClassicalBVP a b 0 B (fun x _ ↦ -y x) u := by simp [isRLBVP_iff, isClassicalBVP_iff]
    rw [h1, hcl]
    refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
    have hint : (∫ τ in a..b,
          (-ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b x τ) * (-y τ)) =
        ∫ τ in a..b, ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b x τ * y τ :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hint, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    constructor <;> intro h <;> linarith
  · have hσ0 : 0 < σ := by linarith
    have h2σ : 0 < 2 - σ := sub_pos.mpr hσ2_lt
    have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
    have hba_pow_ne : (b - a) ^ (σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
    obtain ⟨hI2_cont, hI2_cd, hI2_d2⟩ := rlIntegral_two_props hab hy
    have hIσ_cont : ContinuousOn (riemannLiouvilleIntegral σ a y) (Icc a b) :=
      continuousOn_riemannLiouvilleIntegral hσ0 hab.le hy
    have hgreen_eq : ∀ x ∈ Icc a b,
        (∫ τ in a..b, ODE.profileGreenKernel (ODE.fractionalPowerProfile σ) a b x τ * y τ) +
          B * ((x - a) / (b - a)) ^ (σ - 1) =
        ((riemannLiouvilleIntegral σ a y b + B) / (b - a) ^ (σ - 1)) * (x - a) ^ (σ - 1) -
          riemannLiouvilleIntegral σ a y x := fun x hx ↦ by
      rw [ODE.integral_profileGreenKernel_mul_eq_sub (ODE.fractionalPowerProfile_zero hσ1)
        (ODE.continuousOn_fractionalPowerProfile hσ1.le (b - a)) hx
        (hy.intervalIntegrable_of_Icc hab.le)]
      simp only [ODE.fractionalPowerProfile_def]
      rw [← rlIntegral_eq_intervalIntegral hab.le, ← rlIntegral_eq_intervalIntegral hx.1,
        Real.div_rpow (sub_nonneg.mpr hx.1) hba.le]
      field_simp [hG.ne', hba_pow_ne]; ring
    constructor
    · intro hsol
      rcases (isRLBVP_iff ..).mp hsol with ⟨hu_cont, hI_cd, _, hub, heq⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ2_lt.ne)] at hI_cd
      refine ⟨hu_cont, ?_⟩
      have hI_cont := continuousOn_riemannLiouvilleIntegral h2σ hab.le hu_cont
      obtain ⟨c, hc⟩ := eq_affine_of_iteratedDeriv_two_eq_zero hab (hI_cont.add hI2_cont)
        (hI_cd.add hI2_cd) fun x hx ↦ by
          have heqx := heq x hx
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ2_lt.ne),
            riemannLiouvilleDerivOrder_def, Nat.cast_ofNat] at heqx
          rw [iteratedDeriv_add (hI_cd.contDiffAt (isOpen_Ioo.mem_nhds hx))
            (hI2_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)), heqx, hI2_d2 x hx, neg_add_cancel]
      have hwa : (riemannLiouvilleIntegral (2 - σ) a u + riemannLiouvilleIntegral 2 a y) a = 0 := by
        simp [riemannLiouvilleIntegral_same]
      let c₁ : ℝ := c / Real.Gamma σ
      have hpow_cont : ContinuousOn (fun s : ℝ ↦ c₁ * (s - a) ^ (σ - 1)) (Icc a b) :=
        continuousOn_const.mul ((continuous_id.sub continuous_const).rpow_const
          fun _ ↦ Or.inr (sub_nonneg.mpr hσ1.le)).continuousOn
      have hw_zero := eq_zero_of_riemannLiouvilleIntegral_eq_zero h2σ (by linarith) hab
        ((hu_cont.sub hpow_cont).add hIσ_cont) fun t ht ↦ by
          have hI {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :=
            ContinuousOn.riemannLiouvilleIntegrable h2σ (hf.mono (Icc_subset_Icc_right ht.2))
          have hsp := riemannLiouvilleIntegral_add ((hI hu_cont).sub (hI hpow_cont)) (hI hIσ_cont)
          rw [riemannLiouvilleIntegral_sub (hI hu_cont) (hI hpow_cont)] at hsp
          have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral h2σ hσ0 hy ht
          rw [show 2 - σ + σ = 2 by ring] at hsemi
          have hct := hc t ht
          rw [hwa, zero_add] at hct; dsimp only [Pi.add_apply] at hct
          rw [hsp, hsemi, riemannLiouvilleIntegral_two_sub_mul_rpow hσ1 hσ2_lt ht.1 (c := c₁),
            div_mul_cancel₀ c hG.ne']
          linarith
      have hu_repr : ∀ t ∈ Icc a b, u t = c₁ * (t - a) ^ (σ - 1) -
          riemannLiouvilleIntegral σ a y t := fun t ht ↦ by
        have h0 := hw_zero t ht; dsimp only [Pi.add_apply, Pi.sub_apply] at h0; linarith
      have hc₁_val : c₁ = (riemannLiouvilleIntegral σ a y b + B) / (b - a) ^ (σ - 1) := by
        rw [eq_div_iff hba_pow_ne]; linarith [hu_repr b ⟨hab.le, le_rfl⟩, hub]
      intro x hx; rw [hgreen_eq x hx, hu_repr x hx, hc₁_val]
    · rintro ⟨hu_cont, hu_eq⟩
      let c₁ : ℝ := (riemannLiouvilleIntegral σ a y b + B) / (b - a) ^ (σ - 1)
      have hu_repr : EqOn u (fun x ↦ c₁ * (x - a) ^ (σ - 1) - riemannLiouvilleIntegral σ a y x)
          (Icc a b) := fun x hx ↦ by rw [hu_eq x hx, hgreen_eq x hx]
      have hpow_cont : ContinuousOn (fun s : ℝ ↦ c₁ * (s - a) ^ (σ - 1)) (Icc a b) :=
        continuousOn_const.mul ((continuous_id.sub continuous_const).rpow_const
          fun _ ↦ Or.inr (sub_nonneg.mpr hσ1.le)).continuousOn
      have hI_eq : EqOn (riemannLiouvilleIntegral (2 - σ) a u)
          (fun x ↦ 0 + (c₁ * Real.Gamma σ) * (x - a) - riemannLiouvilleIntegral 2 a y x)
          (Ioo a b) := fun x hx ↦ by
        rw [riemannLiouvilleIntegral_congr (hu_repr.mono (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc_right hx.2.le)))]
        have hI1 := ContinuousOn.riemannLiouvilleIntegrable h2σ
          (hpow_cont.mono (Icc_subset_Icc_right hx.2.le))
        have hI2 := ContinuousOn.riemannLiouvilleIntegrable h2σ
          (hIσ_cont.mono (Icc_subset_Icc_right hx.2.le))
        have hsub : (fun s ↦ c₁ * (s - a) ^ (σ - 1) - riemannLiouvilleIntegral σ a y s) =
            (fun s ↦ c₁ * (s - a) ^ (σ - 1)) - riemannLiouvilleIntegral σ a y := rfl
        rw [hsub, riemannLiouvilleIntegral_sub hI1 hI2,
          riemannLiouvilleIntegral_two_sub_mul_rpow hσ1 hσ2_lt hx.1.le,
          riemannLiouvilleIntegral_riemannLiouvilleIntegral h2σ hσ0 hy (Ioo_subset_Icc_self hx),
          show 2 - σ + σ = 2 by ring]
        simp only [zero_add]
      have hlin_cd : ContDiffOn ℝ 2 (fun t : ℝ ↦ 0 + (c₁ * Real.Gamma σ) * (t - a)) (Ioo a b) :=
        contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))
      rw [isRLBVP_iff]
      refine ⟨hu_cont, ?_, ?_, ?_, ?_⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ2_lt.ne)]
        exact (hlin_cd.sub hI2_cd).congr hI_eq
      · rw [hu_repr ⟨le_rfl, hab.le⟩]; dsimp only
        rw [sub_self, Real.zero_rpow (sub_pos.mpr hσ1).ne', riemannLiouvilleIntegral_same,
          mul_zero, sub_zero]
      · rw [hu_repr ⟨hab.le, le_rfl⟩]; dsimp only [c₁]; rw [div_mul_cancel₀ _ hba_pow_ne]; ring
      · intro x hx
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ2_lt.ne), riemannLiouvilleDerivOrder_def,
          Nat.cast_ofNat, EqOn.iteratedDeriv_of_isOpen hI_eq isOpen_Ioo 2 hx,
          iteratedDeriv_fun_sub (hlin_cd.contDiffAt (isOpen_Ioo.mem_nhds hx))
            (hI2_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)),
          iteratedDeriv_two_affine, hI2_d2 x hx, zero_sub]

/-- Ferreira's unique solvability theorem for the Riemann--Liouville fractional two-point BVP
${}^{\mathcal{R}}\mathfrak{D}_{a^+}^\sigma u(x) = -\mathcal{F}(x, u(x))$ ($1 < \sigma \le 2$),
$u(a) = 0$, $u(b) = B$, under $(H_1)$ and the sharp interval-length bound. -/
theorem theorem_2_ferreira_rl {σ a b B K : ℝ} {F : ℝ → ℝ → ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hab : a < b)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hH1 : SatisfiesH1 a b K F)
    (hbound : b - a < σ ^ ((σ + 1) / σ) * (Real.Gamma σ) ^ (1 / σ) /
      (K ^ (1 / σ) * (σ - 1) ^ ((σ - 1) / σ))) :
    (∃ u : ℝ → ℝ, IsRLBVP σ a b B F u) ∧
      ∀ u₁ u₂ : ℝ → ℝ, IsRLBVP σ a b B F u₁ → IsRLBVP σ a b B F u₂ →
        EqOn u₁ u₂ (Icc a b) := by
  have hσ0 : 0 < σ := by linarith
  have hσ1_pos : 0 < σ - 1 := sub_pos.mpr hσ1
  have hba : 0 < b - a := sub_pos.mpr hab
  have hK : 0 < K := (satisfiesH1_iff ..).mp hH1 |>.1
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  let M : ℝ := (σ - 1) ^ (σ - 1) * (b - a) ^ σ / (σ ^ (σ + 1) * Real.Gamma σ)
  have hKM : K * M < 1 := by
    let R : ℝ := σ ^ ((σ + 1) / σ) * (Real.Gamma σ) ^ (1 / σ) /
      (K ^ (1 / σ) * (σ - 1) ^ ((σ - 1) / σ))
    have hR_pow : R ^ σ = σ ^ (σ + 1) * Real.Gamma σ / (K * (σ - 1) ^ (σ - 1)) := by
      dsimp only [R]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hσ0.le, ← Real.rpow_mul hG.le,
        ← Real.rpow_mul hK.le, ← Real.rpow_mul hσ1_pos.le,
        div_mul_cancel₀ _ hσ0.ne', div_mul_cancel₀ _ hσ0.ne',
        div_mul_cancel₀ _ hσ0.ne', Real.rpow_one, Real.rpow_one]
    have hlt : (b - a) ^ σ < R ^ σ := Real.rpow_lt_rpow hba.le hbound hσ0
    rw [hR_pow, lt_div_iff₀ (by positivity)] at hlt
    dsimp only [M]
    rw [← mul_div_assoc, div_lt_one (by positivity)]; linarith
  have hG_cont : ContinuousOn
      (Function.uncurry (ODE.profileGreenKernel (ODE.fractionalPowerProfile σ) a b))
      (Icc a b ×ˢ Icc a b) :=
    ODE.continuousOn_profileGreenKernel (ODE.fractionalPowerProfile_zero hσ1)
      (ODE.continuousOn_fractionalPowerProfile hσ1.le (b - a))
  have hh_cont : ContinuousOn (fun x ↦ B * ((x - a) / (b - a)) ^ (σ - 1)) (Icc a b) :=
    continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).div_const _).rpow_const fun _ _ ↦
        Or.inr hσ1_pos.le)
  obtain ⟨⟨u₀, hu₀_c, hu₀_eq⟩, huniq⟩ := exists_unique_fredholm hab hG_cont hh_cont hF hH1
    (by positivity) (fun x hx ↦ integral_abs_rlGreen_le hσ1 hσ2 hab hx) hKM
  have hy_cont : ∀ u : ℝ → ℝ, ContinuousOn u (Icc a b) →
      ContinuousOn (fun τ ↦ F τ (u τ)) (Icc a b) := fun u hu ↦
    hF.comp (continuousOn_id.prodMk hu) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  constructor
  · exact ⟨u₀, by
      simpa only [isRLBVP_iff] using
        (isRLBVP_iff_green_integral hσ1 hσ2 hab (hy_cont u₀ hu₀_c)).mpr ⟨hu₀_c, hu₀_eq⟩⟩
  · intro u₁ u₂ h₁ h₂
    exact huniq u₁ u₂
      ((isRLBVP_iff_green_integral hσ1 hσ2 hab (hy_cont u₁ ((isRLBVP_iff ..).mp h₁).1)).mp
        (by simpa only [isRLBVP_iff] using h₁))
      ((isRLBVP_iff_green_integral hσ1 hσ2 hab (hy_cont u₂ ((isRLBVP_iff ..).mp h₂).1)).mp
        (by simpa only [isRLBVP_iff] using h₂))

/-! ### Repaired Theorem 3: Ferreira (2019) Caputo Fractional Two-Point BVP -/

/-- Ferreira's two-point Dirichlet Green's kernel for the Caputo fractional BVP:
$G_C(x, \tau) = \frac{x - a}{b - a} \frac{(b - \tau)^{\sigma - 1}}{\Gamma(\sigma)} -
\mathbf{1}_{\tau \le x} \frac{(x - \tau)^{\sigma - 1}}{\Gamma(\sigma)}$. -/
noncomputable def caputoGreen (σ a b x τ : ℝ) : ℝ :=
  if τ ≤ x then
    ((x - a) / (b - a)) * ((b - τ) ^ (σ - 1) / Real.Gamma σ) -
      (x - τ) ^ (σ - 1) / Real.Gamma σ
  else
    ((x - a) / (b - a)) * ((b - τ) ^ (σ - 1) / Real.Gamma σ)

/-- Definitional unfolding of `caputoGreen`. -/
lemma caputoGreen_def (σ a b x τ : ℝ) :
    caputoGreen σ a b x τ =
      if τ ≤ x then
        ((x - a) / (b - a)) * ((b - τ) ^ (σ - 1) / Real.Gamma σ) -
          (x - τ) ^ (σ - 1) / Real.Gamma σ
      else
        ((x - a) / (b - a)) * ((b - τ) ^ (σ - 1) / Real.Gamma σ) := by rfl

private lemma caputoGreen_of_le (σ a b : ℝ) {x τ : ℝ} (hτx : τ ≤ x) :
    caputoGreen σ a b x τ =
      ((x - a) / (b - a)) * ((b - τ) ^ (σ - 1) / Real.Gamma σ) -
        (x - τ) ^ (σ - 1) / Real.Gamma σ := by
  rw [caputoGreen_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hτx hn)]

private lemma caputoGreen_of_ge {σ : ℝ} (hσ : 1 < σ) (a b : ℝ) {x τ : ℝ} (hxτ : x ≤ τ) :
    caputoGreen σ a b x τ = ((x - a) / (b - a)) * ((b - τ) ^ (σ - 1) / Real.Gamma σ) := by
  rcases hxτ.eq_or_lt with rfl | hlt
  · rw [caputoGreen_of_le σ a b le_rfl, sub_self,
      Real.zero_rpow (sub_ne_zero.mpr hσ.ne'), zero_div, sub_zero]
  · rw [caputoGreen_def, ite_eq_right_iff.mpr (fun hle ↦ absurd hle hlt.not_ge)]

private lemma continuousOn_caputoGreen {σ a b : ℝ} (hσ : 1 < σ) :
    ContinuousOn (Function.uncurry (caputoGreen σ a b)) (Icc a b ×ˢ Icc a b) := by
  have hc : Continuous fun p : ℝ × ℝ ↦
      ((p.1 - a) / (b - a)) * ((b - p.2) ^ (σ - 1) / Real.Gamma σ) -
        (max (p.1 - p.2) 0) ^ (σ - 1) / Real.Gamma σ :=
    (((continuous_fst.sub continuous_const).div_const _).mul
      (((continuous_const.sub continuous_snd).rpow_const
        fun _ ↦ Or.inr (sub_nonneg.mpr hσ.le)).div_const _)).sub
      ((((continuous_fst.sub continuous_snd).max continuous_const).rpow_const
        fun _ ↦ Or.inr (sub_nonneg.mpr hσ.le)).div_const _)
  refine hc.continuousOn.congr fun p _ ↦ ?_
  dsimp only [Function.uncurry]
  by_cases hle : p.2 ≤ p.1
  · simp [caputoGreen_of_le σ a b hle, max_eq_left (sub_nonneg.mpr hle)]
  · have hlt := lt_of_not_ge hle
    simp [caputoGreen_of_ge hσ a b hlt.le, max_eq_right (sub_nonpos.mpr hlt.le),
      Real.zero_rpow (sub_ne_zero.mpr hσ.ne')]

private lemma integral_caputoGreen_mul_eq_sub {σ a b x : ℝ} {g : ℝ → ℝ}
    (hσ : 1 < σ) (hx : x ∈ Icc a b) (hg : IntervalIntegrable g volume a b) :
    ∫ τ in a..b, caputoGreen σ a b x τ * g τ =
      ((x - a) / (b - a)) * (∫ τ in a..b, ((b - τ) ^ (σ - 1) / Real.Gamma σ) * g τ) -
        ∫ τ in a..x, ((x - τ) ^ (σ - 1) / Real.Gamma σ) * g τ := by
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hab
  · rw [show x = a by linarith [hx.1, hx.2]]; simp
  · let φ := ODE.fractionalPowerProfile σ
    let d : ℝ := (x - a) / (b - a) - φ (x - a) / φ (b - a)
    have hφ_cont := ODE.continuousOn_fractionalPowerProfile hσ.le (b - a)
    have hG_c : ContinuousOn (fun τ ↦ ODE.profileGreenKernel φ a b x τ) (uIcc a b) :=
      uIcc_of_le hab.le ▸ (ODE.continuousOn_profileGreenKernel (ODE.fractionalPowerProfile_zero hσ)
        hφ_cont).comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hx, hτ⟩
    have hφb_c : ContinuousOn (fun τ ↦ φ (b - τ)) (uIcc a b) :=
      uIcc_of_le hab.le ▸ hφ_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun _ hτ ↦ ⟨sub_nonneg.mpr hτ.2, sub_le_sub_left hτ.1 b⟩
    rw [intervalIntegral.integral_congr fun τ _ ↦ show caputoGreen σ a b x τ * g τ =
        ODE.profileGreenKernel φ a b x τ * g τ + d * (φ (b - τ) * g τ) by
        by_cases hτx : τ ≤ x <;> simp only [caputoGreen_def, ODE.profileGreenKernel_def,
          hτx, ↓reduceIte, φ, d, ODE.fractionalPowerProfile_def] <;> ring,
      intervalIntegral.integral_add (hg.continuousOn_mul hG_c)
        ((hg.continuousOn_mul hφb_c).const_mul d), intervalIntegral.integral_const_mul,
      ODE.integral_profileGreenKernel_mul_eq_sub (ODE.fractionalPowerProfile_zero hσ) hφ_cont hx hg]
    dsimp only [d, φ, ODE.fractionalPowerProfile_def]; ring

private lemma integral_sub_rpow_of_le {σ c d k : ℝ} (hσ1 : 1 < σ) :
    ∫ τ in c..d, (k - τ) ^ (σ - 1) = ((k - c) ^ σ - (k - d) ^ σ) / σ := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ u ^ (σ - 1)) k,
    integral_rpow (Or.inl (by linarith : -1 < σ - 1)), show σ - 1 + 1 = σ by ring]

/-- Exact evaluation of $\int_a^b |G_C(x, \tau)|\,\mathrm{d}\tau$ for $1 < \sigma \le 2$ and
$x \in [a, b]$ in terms of the repaired zero-point function `caputoZeroPoint` and
`ferreiraCaputoProfile`. -/
theorem integral_abs_caputoGreen_eq {σ a b x : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hab : a < b) (hx : x ∈ Icc a b) :
    (∫ τ in a..b, |caputoGreen σ a b x τ|) =
      ferreiraCaputoProfile (caputoZeroPoint σ a b) σ a b x := by
  have hσ0 : 0 < σ := by linarith
  have hσ1_pos : 0 < σ - 1 := sub_pos.mpr hσ1
  have hba : 0 < b - a := sub_pos.mpr hab
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  have hG1 : Real.Gamma (σ + 1) = σ * Real.Gamma σ := Real.Gamma_add_one hσ0.ne'
  rw [ferreiraCaputoProfile_def]
  rcases hx.1.eq_or_lt with hxa_eq | hax
  · rw [← hxa_eq]
    have hzero : ∫ τ in a..b, |caputoGreen σ a b a τ| = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun τ hτ ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le hab.le] at hτ
      rw [caputoGreen_of_ge hσ1 a b hτ.1, sub_self, zero_div, zero_mul, abs_zero]
    have hphi : caputoZeroPoint σ a b a = a := by
      rw [caputoZeroPoint_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hab.ne),
        sub_self, zero_div, Real.zero_rpow (div_pos one_pos hσ1_pos).ne']; ring
    rw [hzero, hphi, sub_self, Real.zero_rpow hσ0.ne']; ring
  · rcases hx.2.eq_or_lt with hxb_eq | hxb
    · rw [hxb_eq]
      have hzero : ∫ τ in a..b, |caputoGreen σ a b b τ| = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun τ hτ ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hab.le] at hτ
        rw [caputoGreen_of_le σ a b hτ.2, div_self hba.ne', one_mul, sub_self, abs_zero]
      rw [hzero, caputoZeroPoint_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        sub_self, Real.zero_rpow hσ0.ne', rpow_eq_mul_rpow_sub_one hba]; ring
    · set s : ℝ := (x - a) / (b - a)
      have hs0 : 0 < s := div_pos (sub_pos.mpr hax) hba
      have hs1 : s < 1 := (div_lt_one hba).mpr (sub_lt_sub_right hxb a)
      set r : ℝ := s ^ (1 / (σ - 1))
      have hr0 : 0 < r := Real.rpow_pos_of_pos hs0 _
      have hr1 : r < 1 := Real.rpow_lt_one hs0.le hs1 (div_pos one_pos hσ1_pos)
      have hr_le_s : r ≤ s := by
        have h := Real.rpow_le_rpow_of_exponent_ge hs0 hs1.le
          ((one_le_div hσ1_pos).mpr (by linarith) : 1 ≤ 1 / (σ - 1))
        rwa [Real.rpow_one] at h
      have hr_pow : r ^ (σ - 1) = s := by
        dsimp only [r]; rw [← Real.rpow_mul hs0.le, one_div_mul_cancel hσ1_pos.ne', Real.rpow_one]
      set φ : ℝ := caputoZeroPoint σ a b x
      have hφ_eq : φ = (x - r * b) / (1 - r) := by
        dsimp only [φ]
        rw [caputoZeroPoint_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hxb.ne)]
        change (r * b - x) / (r - 1) = (x - r * b) / (1 - r)
        field_simp [(sub_pos.mpr hr1).ne', (sub_neg.mpr hr1).ne]; ring
      have hφ_ge_a : a ≤ φ := by
        rw [hφ_eq, le_div_iff₀ (sub_pos.mpr hr1)]
        have hs_eq : s * (b - a) = x - a := div_mul_cancel₀ _ hba.ne'
        nlinarith [mul_le_mul_of_nonneg_right hr_le_s hba.le]
      have hφ_le_x : φ ≤ x := by rw [hφ_eq, div_le_iff₀ (sub_pos.mpr hr1)]; nlinarith [hr0, hxb]
      have hφ_le_b : φ ≤ b := hφ_le_x.trans hxb.le
      have hlin_id : ∀ τ : ℝ, r * (b - τ) - (x - τ) = (1 - r) * (τ - φ) := fun τ ↦ by
        rw [hφ_eq]; field_simp [(sub_pos.mpr hr1).ne']; ring
      have hG_sign_le : ∀ τ ∈ Icc a φ, caputoGreen σ a b x τ ≤ 0 := fun τ hτ ↦ by
        rw [caputoGreen_of_le σ a b (hτ.2.trans hφ_le_x), sub_nonpos]
        have hbτ : 0 ≤ b - τ := by linarith [hτ.2, hφ_le_b]
        have hcmp : r * (b - τ) ≤ x - τ := by have := hlin_id τ; nlinarith [sub_pos.mpr hr1, hτ.2]
        have hrp := Real.rpow_le_rpow (mul_nonneg hr0.le hbτ) hcmp hσ1_pos.le
        rw [Real.mul_rpow hr0.le hbτ, hr_pow] at hrp
        simpa [s, mul_div_assoc] using div_le_div_of_nonneg_right hrp hG.le
      have hG_sign_ge : ∀ τ ∈ Icc φ b, 0 ≤ caputoGreen σ a b x τ := fun τ hτ ↦ by
        rcases le_or_gt τ x with hτx | hxτ
        · rw [caputoGreen_of_le σ a b hτx, sub_nonneg]
          have hbτ : 0 ≤ b - τ := sub_nonneg.mpr hτ.2
          have hcmp : x - τ ≤ r * (b - τ) := by
            have := hlin_id τ; nlinarith [sub_pos.mpr hr1, hτ.1]
          have hrp := Real.rpow_le_rpow (sub_nonneg.mpr hτx) hcmp hσ1_pos.le
          rw [Real.mul_rpow hr0.le hbτ, hr_pow] at hrp
          simpa [s, mul_div_assoc] using div_le_div_of_nonneg_right hrp hG.le
        · rw [caputoGreen_of_ge hσ1 a b hxτ.le]
          have := sub_nonneg.mpr hτ.2; positivity
      have hGx_cont : ContinuousOn (caputoGreen σ a b x) (Icc a b) :=
        (continuousOn_caputoGreen hσ1).comp
          (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hx, hτ⟩
      have hsplit : (∫ τ in a..b, |caputoGreen σ a b x τ|) =
          (∫ τ in a..b, caputoGreen σ a b x τ) - 2 * (∫ τ in a..φ, caputoGreen σ a b x τ) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
            ((hGx_cont.abs.mono (Icc_subset_Icc_right hφ_le_b)).intervalIntegrable_of_Icc hφ_ge_a)
            ((hGx_cont.abs.mono (Icc_subset_Icc_left hφ_ge_a)).intervalIntegrable_of_Icc hφ_le_b),
          ← intervalIntegral.integral_add_adjacent_intervals
            ((hGx_cont.mono (Icc_subset_Icc_right hφ_le_b)).intervalIntegrable_of_Icc hφ_ge_a)
            ((hGx_cont.mono (Icc_subset_Icc_left hφ_ge_a)).intervalIntegrable_of_Icc hφ_le_b)]
        have hp1 : (∫ τ in a..φ, |caputoGreen σ a b x τ|) = -(∫ τ in a..φ, caputoGreen σ a b x τ) :=
          by rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun τ hτ ↦
            by rw [uIcc_of_le hφ_ge_a] at hτ; exact abs_of_nonpos (hG_sign_le τ hτ)
        have hp2 : (∫ τ in φ..b, |caputoGreen σ a b x τ|) = ∫ τ in φ..b, caputoGreen σ a b x τ :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [uIcc_of_le hφ_le_b] at hτ; exact abs_of_nonneg (hG_sign_ge τ hτ)
        rw [hp1, hp2]; ring
      have hfull : ∫ τ in a..b, caputoGreen σ a b x τ =
          (1 / Real.Gamma (σ + 1)) * ((x - a) * (b - a) ^ (σ - 1) - (x - a) ^ σ) := by
        have h := integral_caputoGreen_mul_eq_sub (g := fun _ ↦ 1) hσ1 hx intervalIntegrable_const
        simp only [mul_one] at h
        rw [h, intervalIntegral.integral_div, intervalIntegral.integral_div,
          integral_sub_rpow_of_le hσ1, integral_sub_rpow_of_le hσ1, sub_self, sub_self,
          Real.zero_rpow hσ0.ne', sub_zero, sub_zero, rpow_eq_mul_rpow_sub_one (σ := σ) hba, hG1]
        field_simp [hba.ne', hσ0.ne', hG.ne']
      have hleft : ∫ τ in a..φ, caputoGreen σ a b x τ =
          (1 / Real.Gamma (σ + 1)) *
            ((x - a) * (b - a) ^ (σ - 1) - (x - a) * (b - φ) ^ σ / (b - a) -
              (x - a) ^ σ + (x - φ) ^ σ) := by
        have hcongr : ∫ τ in a..φ, caputoGreen σ a b x τ =
            ∫ τ in a..φ, (((x - a) / (b - a)) * ((b - τ) ^ (σ - 1) / Real.Gamma σ) -
              (x - τ) ^ (σ - 1) / Real.Gamma σ) :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [uIcc_of_le hφ_ge_a] at hτ
            exact caputoGreen_of_le σ a b (hτ.2.trans hφ_le_x)
        have hrc : ∀ k : ℝ, ContinuousOn (fun τ : ℝ ↦ (k - τ) ^ (σ - 1) / Real.Gamma σ) (Icc a φ) :=
          fun k ↦ ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
            Or.inr hσ1_pos.le).div_const _
        rw [hcongr,
          intervalIntegral.integral_sub (((hrc b).intervalIntegrable_of_Icc hφ_ge_a).const_mul _)
            ((hrc x).intervalIntegrable_of_Icc hφ_ge_a),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
          intervalIntegral.integral_div, integral_sub_rpow_of_le hσ1, integral_sub_rpow_of_le hσ1,
          hG1, rpow_eq_mul_rpow_sub_one (σ := σ) hba]
        field_simp [hba.ne', hσ0.ne', hG.ne']; ring
      rw [hsplit, hfull, hleft]; ring

/-- Upper bound on $\int_a^b |G_C(x, \tau)|\,\mathrm{d}\tau$ by the repaired Ferreira Caputo
supremum constant `ferreiraCaputoBound σ a b`. -/
theorem integral_abs_caputoGreen_le_ferreiraCaputoBound {σ a b x : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hab : a < b) (hx : x ∈ Icc a b) :
    (∫ τ in a..b, |caputoGreen σ a b x τ|) ≤ ferreiraCaputoBound σ a b := by
  have hcont : ContinuousOn (fun t ↦ ∫ τ in a..b, |caputoGreen σ a b t τ|) (Icc a b) :=
    continuousOn_kernel_integral hab.le (continuousOn_caputoGreen hσ1).abs
  have himg : ferreiraCaputoProfile (caputoZeroPoint σ a b) σ a b '' Icc a b =
      (fun t ↦ ∫ τ in a..b, |caputoGreen σ a b t τ|) '' Icc a b := by
    ext z; simp only [mem_image]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h ▸ integral_abs_caputoGreen_eq hσ1 hσ2 hab ht⟩,
      fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h ▸ (integral_abs_caputoGreen_eq hσ1 hσ2 hab ht).symm⟩⟩
  rw [ferreiraCaputoBound_def, himg]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨x, hx, rfl⟩

/-- Equivalence between the linear Caputo fractional two-point BVP
${}^{\mathcal{C}}\mathfrak{D}_{a^+}^\sigma u = -y$ on $(a, b)$ ($1 < \sigma \le 2$), $u(a) = A$,
$u(b) = B$, and the Fredholm integral equation with Ferreira's Caputo Dirichlet Green's kernel
$G_C(x, \tau)$. -/
theorem isCaputoBVP_iff_green_integral {σ a b A B : ℝ} {y u : ℝ → ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hab : a < b) (hy : ContinuousOn y (Icc a b)) :
    IsCaputoBVP σ a b A B (fun x _ ↦ y x) u ↔
      ContinuousOn u (Icc a b) ∧
        ∀ x ∈ Icc a b, u x =
          (∫ τ in a..b, caputoGreen σ a b x τ * y τ) +
            (A + (B - A) * ((x - a) / (b - a))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases hσ2.eq_or_lt with rfl | hσ2_lt
  · have hcl := isClassicalBVP_iff_green_integral (A := A) (B := B) (y := fun x ↦ -y x) (u := u)
      hab hy.neg
    have h1 : IsCaputoBVP 2 a b A B (fun x _ ↦ y x) u ↔
        IsClassicalBVP a b A B (fun x _ ↦ -y x) u := by
      simp [isCaputoBVP_iff, isClassicalBVP_iff, caputoDerivReg_def]
    rw [h1, hcl]
    refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
    have hint : (∫ τ in a..b,
          (-ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) a b x τ) * (-y τ)) =
        ∫ τ in a..b, caputoGreen 2 a b x τ * y τ :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        rw [caputoGreen_def, ODE.profileGreenKernel_def]
        simp only [ODE.fractionalPowerProfile_two, show (2 : ℝ) - 1 = 1 by norm_num,
          Real.rpow_one, gamma_two, div_one, div_mul_eq_mul_div]; ring
    rw [hint]
  · have hσ0 : 0 < σ := by linarith
    have h2σ : 0 < 2 - σ := sub_pos.mpr hσ2_lt
    obtain ⟨hI2_cont, hI2_cd, hI2_d2⟩ := rlIntegral_two_props hab hy
    have hIσ_cont := continuousOn_riemannLiouvilleIntegral hσ0 hab.le hy
    have hgreen_eq : ∀ x ∈ Icc a b,
        (∫ τ in a..b, caputoGreen σ a b x τ * y τ) + (A + (B - A) * ((x - a) / (b - a))) =
        A + ((B - A + riemannLiouvilleIntegral σ a y b) / (b - a)) * (x - a) -
          riemannLiouvilleIntegral σ a y x := fun x hx ↦ by
      rw [integral_caputoGreen_mul_eq_sub hσ1 hx (hy.intervalIntegrable_of_Icc hab.le),
        ← rlIntegral_eq_intervalIntegral hab.le, ← rlIntegral_eq_intervalIntegral hx.1]
      field_simp [hba.ne']; ring
    constructor
    · intro hsol
      rcases (isCaputoBVP_iff ..).mp hsol with ⟨hu_cont, hreg, hua, hub, heq⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ2_lt.ne)] at hreg
      rcases hreg with ⟨hu_diff, hIw_cd⟩
      refine ⟨hu_cont, ?_⟩
      let c : ℝ := derivWithin u (Icc a b) a
      let w : ℝ → ℝ := fun t ↦ u t - u a - c * (t - a)
      have hw_cont : ContinuousOn w (Icc a b) :=
        (hu_cont.sub continuousOn_const).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      have hw_a : w a = 0 := by simp [w]
      have hw_deriv : HasDerivWithinAt w 0 (Icc a b) a := by
        have hlin : HasDerivWithinAt (fun t : ℝ ↦ c * (t - a)) c (Icc a b) a := by
          simpa using ((hasDerivWithinAt_id a (Icc a b)).sub_const a).const_mul c
        have hsub : HasDerivWithinAt w (c - c) (Icc a b) a :=
          (hu_diff.hasDerivWithinAt.sub_const (u a)).sub hlin
        simpa [sub_self] using hsub
      have hIw_cont := continuousOn_riemannLiouvilleIntegral h2σ hab.le hw_cont
      obtain ⟨d, hd⟩ := eq_affine_of_iteratedDeriv_two_eq_zero hab (hIw_cont.add hI2_cont)
        (hIw_cd.add hI2_cd) fun x hx ↦ by
          have heqx := heq x hx
          rw [caputoDerivReg_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ2_lt.ne),
            riemannLiouvilleDerivOrder_def, Nat.cast_ofNat] at heqx
          rw [iteratedDeriv_add (hIw_cd.contDiffAt (isOpen_Ioo.mem_nhds hx))
            (hI2_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)), heqx, hI2_d2 x hx, neg_add_cancel]
      have hsum_a : (riemannLiouvilleIntegral (2 - σ) a w + riemannLiouvilleIntegral 2 a y) a = 0 :=
        by simp [riemannLiouvilleIntegral_same]
      have hd_zero : d = 0 := by
        have h1 : HasDerivWithinAt
            (riemannLiouvilleIntegral (2 - σ) a w + riemannLiouvilleIntegral 2 a y) 0 (Icc a b) a :=
          by simpa using (hasDerivWithinAt_rlIntegral_zero_of_hasDerivWithinAt_zero h2σ hw_a
            hw_deriv).add (hasDerivWithinAt_rlIntegral_zero_of_gt_one one_lt_two hy)
        have h2 : HasDerivWithinAt
            (riemannLiouvilleIntegral (2 - σ) a w + riemannLiouvilleIntegral 2 a y) d (Icc a b) a :=
          by
            have hlin : HasDerivWithinAt (fun t : ℝ ↦ d * (t - a)) d (Icc a b) a := by
              simpa using ((hasDerivWithinAt_id a (Icc a b)).sub_const a).const_mul d
            exact hlin.congr (fun t ht ↦ by simpa [hsum_a] using hd t ht) (by simp [hsum_a])
        have huniq := uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩
        rw [← h2.derivWithin huniq, h1.derivWithin huniq]
      have hw_zero := eq_zero_of_riemannLiouvilleIntegral_eq_zero h2σ (by linarith) hab
        (hw_cont.add hIσ_cont) fun t ht ↦ by
          have hI1 := ContinuousOn.riemannLiouvilleIntegrable h2σ
            (hw_cont.mono (Icc_subset_Icc_right ht.2))
          have hI2 := ContinuousOn.riemannLiouvilleIntegrable h2σ
            (hIσ_cont.mono (Icc_subset_Icc_right ht.2))
          rw [riemannLiouvilleIntegral_add hI1 hI2,
            riemannLiouvilleIntegral_riemannLiouvilleIntegral h2σ hσ0 hy ht,
            show 2 - σ + σ = 2 by ring]
          have hdt := hd t ht
          rw [hsum_a, hd_zero, zero_mul, zero_add] at hdt; exact hdt
      have hu_repr : ∀ t ∈ Icc a b, u t = A + c * (t - a) - riemannLiouvilleIntegral σ a y t :=
        fun t ht ↦ by have h0 := hw_zero t ht; dsimp only [Pi.add_apply, w] at h0; linarith
      have hc_val : c = (B - A + riemannLiouvilleIntegral σ a y b) / (b - a) := by
        rw [eq_div_iff hba.ne']; linarith [hu_repr b ⟨hab.le, le_rfl⟩, hub]
      intro x hx; rw [hgreen_eq x hx, hu_repr x hx, hc_val]
    · rintro ⟨hu_cont, hu_eq⟩
      let c₀ : ℝ := (B - A + riemannLiouvilleIntegral σ a y b) / (b - a)
      have hu_repr : EqOn u (fun x ↦ A + c₀ * (x - a) - riemannLiouvilleIntegral σ a y x)
          (Icc a b) := fun x hx ↦ by rw [hu_eq x hx, hgreen_eq x hx]
      have hu_a : u a = A := by
        rw [hu_repr ⟨le_rfl, hab.le⟩]; dsimp only
        rw [sub_self, mul_zero, add_zero, riemannLiouvilleIntegral_same, sub_zero]
      have hu_b : u b = B := by
        rw [hu_repr ⟨hab.le, le_rfl⟩]; dsimp only [c₀]; rw [div_mul_cancel₀ _ hba.ne']; ring
      have hu_deriv : HasDerivWithinAt u c₀ (Icc a b) a := by
        have haff : HasDerivWithinAt (fun x : ℝ ↦ A + c₀ * (x - a)) c₀ (Icc a b) a := by
          simpa using (((hasDerivWithinAt_id a (Icc a b)).sub_const a).const_mul c₀).const_add A
        have hsub : HasDerivWithinAt
            (fun x ↦ A + c₀ * (x - a) - riemannLiouvilleIntegral σ a y x) (c₀ - 0) (Icc a b) a :=
          haff.sub (hasDerivWithinAt_rlIntegral_zero_of_gt_one hσ1 hy)
        rw [sub_zero] at hsub
        exact hsub.congr hu_repr (hu_repr ⟨le_rfl, hab.le⟩)
      have hc_eq : derivWithin u (Icc a b) a = c₀ :=
        hu_deriv.derivWithin (uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩)
      have hIw_eq : EqOn
          (riemannLiouvilleIntegral (2 - σ) a
            (fun t ↦ u t - u a - derivWithin u (Icc a b) a * (t - a)))
          (fun x ↦ -riemannLiouvilleIntegral 2 a y x) (Ioo a b) := fun x hx ↦ by
        have hcongr : EqOn (fun t ↦ u t - u a - derivWithin u (Icc a b) a * (t - a))
            (-riemannLiouvilleIntegral σ a y) (Ioo a x) := fun t ht ↦ by
          dsimp only [Pi.neg_apply]
          rw [hu_repr ⟨ht.1.le, ht.2.le.trans hx.2.le⟩, hu_a, hc_eq]; ring
        rw [riemannLiouvilleIntegral_congr hcongr, riemannLiouvilleIntegral_neg,
          riemannLiouvilleIntegral_riemannLiouvilleIntegral h2σ hσ0 hy (Ioo_subset_Icc_self hx),
          show 2 - σ + σ = 2 by ring]
      rw [isCaputoBVP_iff]
      refine ⟨hu_cont, ?_, hu_a, hu_b, ?_⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ2_lt.ne)]
        exact ⟨hu_deriv.differentiableWithinAt, hI2_cd.neg.congr hIw_eq⟩
      · intro x hx
        rw [caputoDerivReg_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ2_lt.ne),
          riemannLiouvilleDerivOrder_def, Nat.cast_ofNat,
          EqOn.iteratedDeriv_of_isOpen hIw_eq isOpen_Ioo 2 hx, iteratedDeriv_fun_neg, hI2_d2 x hx]

/-- Repaired Ferreira unique solvability theorem for the Caputo fractional two-point BVP
${}^{\mathcal{C}}\mathfrak{D}_{a^+}^\sigma u(x) = -\mathcal{F}(x, u(x))$ ($1 < \sigma \le 2$),
$u(a) = A$, $u(b) = B$, under $(H_1)$ and the repaired bound $M(\sigma, a, b) < 1 / K$ defined via
`caputoZeroPoint` and `ferreiraCaputoBound`. -/
theorem theorem_3_ferreira_caputo {σ a b A B K : ℝ} {F : ℝ → ℝ → ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hab : a < b)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hH1 : SatisfiesH1 a b K F) (hbound : ferreiraCaputoBound σ a b < 1 / K) :
    (∃ u : ℝ → ℝ, IsCaputoBVP σ a b A B F u) ∧
      ∀ u₁ u₂ : ℝ → ℝ, IsCaputoBVP σ a b A B F u₁ → IsCaputoBVP σ a b A B F u₂ →
        EqOn u₁ u₂ (Icc a b) := by
  have hK : 0 < K := (satisfiesH1_iff ..).mp hH1 |>.1
  have hM_nn : 0 ≤ ferreiraCaputoBound σ a b :=
    (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ abs_nonneg _).trans
      (integral_abs_caputoGreen_le_ferreiraCaputoBound hσ1 hσ2 hab ⟨le_rfl, hab.le⟩)
  have hKM : K * ferreiraCaputoBound σ a b < 1 := by rw [lt_div_iff₀ hK] at hbound; linarith
  have hh_cont : ContinuousOn (fun x ↦ A + (B - A) * ((x - a) / (b - a))) (Icc a b) :=
    continuousOn_const.add
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div_const _))
  obtain ⟨⟨u₀, hu₀_c, hu₀_eq⟩, huniq⟩ := exists_unique_fredholm hab (continuousOn_caputoGreen hσ1)
    hh_cont hF hH1 hM_nn
    (fun x hx ↦ integral_abs_caputoGreen_le_ferreiraCaputoBound hσ1 hσ2 hab hx) hKM
  have hy_cont : ∀ u : ℝ → ℝ, ContinuousOn u (Icc a b) →
      ContinuousOn (fun τ ↦ F τ (u τ)) (Icc a b) := fun u hu ↦
    hF.comp (continuousOn_id.prodMk hu) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  constructor
  · exact ⟨u₀, by
      simpa only [isCaputoBVP_iff] using
        (isCaputoBVP_iff_green_integral hσ1 hσ2 hab (hy_cont u₀ hu₀_c)).mpr ⟨hu₀_c, hu₀_eq⟩⟩
  · intro u₁ u₂ h₁ h₂
    exact huniq u₁ u₂
      ((isCaputoBVP_iff_green_integral hσ1 hσ2 hab (hy_cont u₁ ((isCaputoBVP_iff ..).mp h₁).1)).mp
        (by simpa only [isCaputoBVP_iff] using h₁))
      ((isCaputoBVP_iff_green_integral hσ1 hσ2 hab (hy_cont u₂ ((isCaputoBVP_iff ..).mp h₂).1)).mp
        (by simpa only [isCaputoBVP_iff] using h₂))

end Papers.arxiv_2008_05301
