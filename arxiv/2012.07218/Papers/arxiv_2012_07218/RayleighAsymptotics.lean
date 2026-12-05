module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunlong Cai, Ming-Min Zhao, Kaidi Xu, Rui
   Zhang, "Intelligent Reflecting Surface Aided Full-Duplex Communication: Passive Beamforming
   and Deployment Design", arXiv:2012.07218 (v1), https://arxiv.org/abs/2012.07218, DOI:
   https://doi.org/10.1109/TWC.2021.3095939. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07218.RayleighMoments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Rayleigh Fading Asymptotics for Distributed and Centralized IRS Deployments

Formalizes the asymptotic performance theorems of Section III and Appendices A–C of Cai, Zhao,
Xu, and Zhang (`arXiv:2012.07218v1`) under standard Lean axioms, building on `RayleighMoments`:

1. **Asymptotic superiority of FD over HD in Case 1 (Theorem 1)**: almost-sure limit
   `theorem1Limit` of the Case 1 comparison quantity
   $U(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**})$ as $N \to \infty$ with
   $N_1 / N \to \rho \in (0, 1)$, proving that full-duplex power consumption is eventually below
   half-duplex power consumption regardless of the direct co-channel interference $g$.
2. **Asymptotic superiority of FD over HD in Case 2 (Theorem 2) and Case 3 (Section III-A.3)**:
   almost-sure limit `theorem2Limit` of $U(\boldsymbol{\theta}_{DU}^{**})$ and `case3Limit` of
   $U_3(\tilde{\boldsymbol{\theta}}_{DU}^{**})$ as $N \to \infty$, proving eventual full-duplex
   superiority in centralized DL-side deployment whenever $h_{AU} \neq 0$ and centralized UL-side
   deployment whenever $h_{DA} \neq 0$.
3. **Quadratic power decay in Case 1 and deployment comparison (Theorem 3)**: almost-sure
   $O(1/N^2)$ quadratic decay of the Case 1 FD power upper bound
   $\tilde{U}(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**})$ with exact positive scaled
   limit, and eventual strict dominance of distributed IRS deployment (Case 1) over centralized
   deployments (Cases 2 and 3).

## Main declarations

- `Papers.arxiv_2012_07218.U1_seq`, `Papers.arxiv_2012_07218.theorem1Limit`,
  `Papers.arxiv_2012_07218.theorem1Limit_pos`,
  `Papers.arxiv_2012_07218.theorem1_asymptotic_limit`,
  `Papers.arxiv_2012_07218.theorem1_eventually_fd_le_hd`.
- `Papers.arxiv_2012_07218.U2_seq`, `Papers.arxiv_2012_07218.theorem2Limit`,
  `Papers.arxiv_2012_07218.theorem2Limit_pos`,
  `Papers.arxiv_2012_07218.theorem2_asymptotic_limit`,
  `Papers.arxiv_2012_07218.theorem2_eventually_fd_le_hd`.
- `Papers.arxiv_2012_07218.U3_seq`, `Papers.arxiv_2012_07218.case3Limit`,
  `Papers.arxiv_2012_07218.case3Limit_pos`,
  `Papers.arxiv_2012_07218.case3_asymptotic_limit`,
  `Papers.arxiv_2012_07218.case3_eventually_fd_le_hd`.
- `Papers.arxiv_2012_07218.tildeU1_seq`,
  `Papers.arxiv_2012_07218.theorem3_quadratic_decay`,
  `Papers.arxiv_2012_07218.distributed_outperforms_centralized_eventually`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2012.07218v1`):
- `\label{theorem_1}`, and Appendix A
  `\label{proof_of_The1}`: Case 1 Rayleigh fading limit and FD-vs-HD asymptotic dominance.
- `\label{theorem_2}`, and Appendix B
  `\label{appendixA}`: Case 2 Rayleigh fading limit and FD-vs-HD asymptotic dominance.
- Section III-A.3 (`:474-483`), `\label{powerconsumption2222}`: Case 3 Rayleigh fading limit and
  FD-vs-HD asymptotic dominance.
- `\label{Theorem_3}`, and Appendix C
  `\label{appendixBB}`: Case 1 $O(1/N^2)$ power decay and distributed-vs-centralized comparison.

## Formalization Notes

In Eq. (13) and Eqs. (43)–(45) of Appendix A, the subscript pairs
$(f_{IU}, f_{AI})$ (length $N_1 = \rho N$) and $(g_{IA}, g_{DI})$ (length $N_2 = (1 - \rho) N$)
are transposed relative to Appendix C Eq. (55); `theorem1_asymptotic_limit` proves the
true limit matching the channel definitions. In Eq. (22), the term
$16|h_{DA}|^2$ in the numerator is divided by $N^2$ in Eq. (21) and vanishes as $N \to \infty$;
`theorem2_asymptotic_limit` proves the exact limit without the vanishing $|h_{DA}|^2 / N^2$ term.
See `README.md#formalization-notes`.
-/

public section

open Filter Function Matrix MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ComplexOrder Topology

namespace Papers.arxiv_2012_07218

/-! ### Asymptotic & Norm Helpers for Element-Split Sequences -/

private theorem sub_norm_sq_le_norm_add_sq (a b : ℂ) :
    ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ ≤ ‖a + b‖ ^ 2 := by
  have h1 : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
    simpa using norm_add_le (a + b) (-b)
  have h2 : ‖b‖ ≤ ‖a + b‖ + ‖a‖ := by
    have := norm_add_le (-a) (a + b)
    simpa [add_comm] using this
  nlinarith [norm_nonneg (a + b)]

private theorem tendsto_atTop_of_div_tendsto_pos {N₁ N : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun k ↦ (N₁ k : ℝ) / (N k : ℝ)) atTop (𝓝 c)) :
    Tendsto N₁ atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have hhalf : ∀ᶠ k in atTop, c / 2 ≤ (N₁ k : ℝ) / (N k : ℝ) :=
    hratio.eventually (Ici_mem_nhds (by linarith))
  have hlarge : ∀ᶠ k in atTop, Nat.ceil ((b : ℝ) / (c / 2)) + 1 ≤ N k :=
    hN.eventually_ge_atTop _
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hhalf.and hlarge)
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hK k hk
  have hNk_pos : (0 : ℝ) < (N k : ℝ) := by
    have : 0 < N k := by omega
    exact Nat.cast_pos.mpr this
  have hmul : c / 2 * (N k : ℝ) ≤ (N₁ k : ℝ) := (le_div_iff₀ hNk_pos).mp h1
  have hceil : (b : ℝ) / (c / 2) ≤ (N k : ℝ) := by
    have hle : (Nat.ceil ((b : ℝ) / (c / 2)) : ℝ) ≤ (N k : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le h2
    exact (Nat.le_ceil _).trans hle
  have hb : (b : ℝ) ≤ (N₁ k : ℝ) := by
    have := (div_le_iff₀ (by positivity : 0 < c / 2)).mp hceil
    linarith
  exact_mod_cast hb

private theorem tendsto_N2_div_of_N1_div {N₁ N₂ : ℕ → ℕ} {ρ : ℝ}
    (hN : Tendsto (fun k ↦ N₁ k + N₂ k) atTop atTop)
    (hN₁ : Tendsto (fun k ↦ (N₁ k : ℝ) / ((N₁ k + N₂ k : ℕ) : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k ↦ (N₂ k : ℝ) / ((N₁ k + N₂ k : ℕ) : ℝ)) atTop (𝓝 (1 - ρ)) := by
  refine (tendsto_const_nhds.sub hN₁).congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with k hk
  have hpos : (N₁ k : ℝ) + (N₂ k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp [hpos]
  ring

private theorem tendsto_const_div_nat_sq (c : ℝ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun k ↦ c / (N k : ℝ) ^ 2) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k ↦ ((N k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp hN))
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv

private theorem tendsto_const_div_nat (c : ℝ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun k ↦ c / (N k : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k ↦ (N k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv

/-! ### Case 1 Asymptotic Channel Gain & Interference Convergence -/

private theorem sumElim_emb_injective {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    Function.Injective (Sum.elim (fun n : ℕ ↦ (a, n)) (fun n : ℕ ↦ (b, n))) := by
  rintro (m | m) (n | n) h
  · injection h with _ hmn
    exact congrArg Sum.inl hmn
  · simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, hab, false_and] at h
  · simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, hab.symm, false_and] at h
  · injection h with _ hmn
    exact congrArg Sum.inr hmn

private theorem cgm_case1_limits_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) {N₁ N₂ : ℕ → ℕ} {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hN : Tendsto (fun k ↦ N₁ k + N₂ k) atTop atTop)
    (hN₁ : Tendsto (fun k ↦ (N₁ k : ℝ) / ((N₁ k + N₂ k : ℕ) : ℝ)) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦
        ‖star (R.channels (N₁ k) (N₂ k) ω).fAU ⬝ᵥ cgmThetaU (R.channels (N₁ k) (N₂ k) ω)‖ /
          ((N₁ k + N₂ k : ℕ) : ℝ))
        atTop (𝓝 (Real.pi * R.ϱfIU * R.ϱfAI * ρ / 4)) ∧
      Tendsto (fun k ↦
        ‖star (R.channels (N₁ k) (N₂ k) ω).gDA ⬝ᵥ cgmThetaD (R.channels (N₁ k) (N₂ k) ω)‖ /
          ((N₁ k + N₂ k : ℕ) : ℝ))
        atTop (𝓝 (Real.pi * R.ϱgIA * R.ϱgDI * (1 - ρ) / 4)) ∧
      Tendsto (fun k ↦
        ‖star (R.channels (N₁ k) (N₂ k) ω).fDU ⬝ᵥ cgmThetaU (R.channels (N₁ k) (N₂ k) ω)‖ ^ 2 /
          ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦
        ‖star (R.channels (N₁ k) (N₂ k) ω).gDU ⬝ᵥ cgmThetaD (R.channels (N₁ k) (N₂ k) ω)‖ ^ 2 /
          ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2)
        atTop (𝓝 0) := by
  have hN₂ := tendsto_N2_div_of_N1_div hN hN₁
  have hN₁_top := tendsto_atTop_of_div_tendsto_pos hρ₀ hN hN₁
  have hN₂_top := tendsto_atTop_of_div_tendsto_pos (by linarith : 0 < 1 - ρ) hN hN₂
  have hind_f : iIndepFun (Sum.elim R.fIU R.fAI) μ :=
    (R.indepLinks.precomp (sumElim_emb_injective (by decide : (0 : Fin 6) ≠ 1))).congr
      fun s ↦ by cases s <;> rfl
  have hind_g : iIndepFun (Sum.elim R.gIA R.gDI) μ :=
    (R.indepLinks.precomp (sumElim_emb_injective (by decide : (3 : Fin 6) ≠ 4))).congr
      fun s ↦ by cases s <;> rfl
  let Ff : Fin 3 × ℕ → Ω → Unit → ℂ := fun p ↦
    match p.1 with | 0 => R.fIU p.2 | 1 => R.fAI p.2 | 2 => R.fDI p.2
  have hind_Ff : iIndepFun Ff μ := by
    let emb : Fin 3 × ℕ → Fin 6 × ℕ := fun p ↦
      (match p.1 with | 0 => 0 | 1 => 1 | 2 => 2, p.2)
    have hemb : Function.Injective emb := by
      rintro ⟨i, m⟩ ⟨j, n⟩ h
      have h1 := (Prod.ext_iff.mp h).1
      have h2 := (Prod.ext_iff.mp h).2
      subst h2
      fin_cases i <;> fin_cases j <;> simp [emb] at h1 ⊢
    refine (R.indepLinks.precomp hemb).congr fun ⟨i, n⟩ ↦ ?_
    fin_cases i <;> rfl
  let Fg : Fin 3 × ℕ → Ω → Unit → ℂ := fun p ↦
    match p.1 with | 0 => R.gDI p.2 | 1 => R.gIA p.2 | 2 => R.gIU p.2
  have hind_Fg : iIndepFun Fg μ := by
    let emb : Fin 3 × ℕ → Fin 6 × ℕ := fun p ↦
      (match p.1 with | 0 => 4 | 1 => 3 | 2 => 5, p.2)
    have hemb : Function.Injective emb := by
      rintro ⟨i, m⟩ ⟨j, n⟩ h
      have h1 := (Prod.ext_iff.mp h).1
      have h2 := (Prod.ext_iff.mp h).2
      subst h2
      fin_cases i <;> fin_cases j <;> simp [emb] at h1 ⊢
    refine (R.indepLinks.precomp hemb).congr fun ⟨i, n⟩ ↦ ?_
    fin_cases i <;> rfl
  have hfAU_ae := tendsto_avg_norm_mul_ae R.ϱfIU_pos R.ϱfAI_pos R.hasLaw_fIU R.hasLaw_fAI hind_f
  have hgDA_ae := tendsto_avg_norm_mul_ae R.ϱgIA_pos R.ϱgDI_pos R.hasLaw_gIA R.hasLaw_gDI hind_g
  have hfDU_int : ∫ ω, star (Ff (2, 0) ω ()) ∂μ = 0 := by
    have h0 := integral_eval_rayleigh_eq_zero (R.hasLaw_fDI 0)
    have hint0 := (R.hasLaw_fDI 0).integrable_fun_comp
      ((memLp_apply_properComplexGaussianMeasure 0 _ () 1 (by simp)).integrable le_rfl)
    have hconj := (Complex.conjCLE.toContinuousLinearMap).integral_comp_comm hint0
    simpa [Ff, h0] using hconj
  let βf : ℂ × ℂ → ℂ := fun p ↦ p.1 * unitPhase (star p.1 * p.2)
  have hβf_meas : Measurable βf :=
    measurable_fst.mul (measurable_unitPhase.comp
      ((continuous_star.measurable.comp measurable_fst).mul measurable_snd))
  let βg : ℂ × ℂ → ℂ := fun p ↦ star p.1 * unitPhase (star p.2 * p.1)
  have hβg_meas : Measurable βg :=
    (continuous_star.measurable.comp measurable_fst).mul (measurable_unitPhase.comp
      ((continuous_star.measurable.comp measurable_snd).mul measurable_fst))
  have hfDU_ae := tendsto_avg_zero_mean_triple_ae R.ϱfIU_pos R.ϱfDI_pos
    R.hasLaw_fIU R.hasLaw_fAI R.hasLaw_fDI hind_Ff
    star continuous_star.measurable norm_star hfDU_int
    βf hβf_meas (fun p ↦ by simp [βf, norm_unitPhase])
  have hgDU_ae := tendsto_avg_zero_mean_triple_ae R.ϱgDI_pos R.ϱgIU_pos
    R.hasLaw_gDI R.hasLaw_gIA R.hasLaw_gIU hind_Fg
    (fun z ↦ z) measurable_id (fun _ ↦ rfl) (integral_eval_rayleigh_eq_zero (R.hasLaw_gIU 0))
    βg hβg_meas (fun p ↦ by simp [βg, norm_unitPhase])
  filter_upwards [hfAU_ae, hgDA_ae, hfDU_ae, hgDU_ae] with ω hfAU hgDA hfDU hgDU
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcomp := (hfAU.comp hN₁_top).mul hN₁
    rw [show (Real.pi * R.ϱfIU * R.ϱfAI / 4) * ρ = Real.pi * R.ϱfIU * R.ϱfAI * ρ / 4 by ring]
      at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hN₁_top.eventually_gt_atTop 0] with k hk
    have hk' : (N₁ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    dsimp only [Function.comp_apply]
    rw [cgmThetaU_def, norm_star_dotProduct_phaseAlignVec]
    have hsum : (∑ i : Fin (N₁ k), ‖(R.channels (N₁ k) (N₂ k) ω).fAU i‖) =
        ∑ n ∈ Finset.range (N₁ k), ‖R.fIU n ω ()‖ * ‖R.fAI n ω ()‖ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Case1Channels.fAU_def, cascadedChannel_apply, R.channels_fIU, R.channels_fAI]
    rw [hsum]
    field_simp [hk']
  · have hcomp := (hgDA.comp hN₂_top).mul hN₂
    rw [show (Real.pi * R.ϱgIA * R.ϱgDI / 4) * (1 - ρ) =
        Real.pi * R.ϱgIA * R.ϱgDI * (1 - ρ) / 4 by ring] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hN₂_top.eventually_gt_atTop 0] with k hk
    have hk' : (N₂ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    dsimp only [Function.comp_apply]
    rw [cgmThetaD_def, norm_star_dotProduct_phaseAlignVec]
    have hsum : (∑ i : Fin (N₂ k), ‖(R.channels (N₁ k) (N₂ k) ω).gDA i‖) =
        ∑ n ∈ Finset.range (N₂ k), ‖R.gIA n ω ()‖ * ‖R.gDI n ω ()‖ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Case1Channels.gDA_def, cascadedChannel_apply, R.channels_gIA, R.channels_gDI]
    rw [hsum]
    field_simp [hk']
  · have hcomp := ((hfDU.comp hN₁_top).mul hN₁).pow 2
    simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0)] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hN₁_top.eventually_gt_atTop 0] with k hk
    have hk' : (N₁ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    dsimp only [Function.comp_apply, βf]
    have hdot : ‖star (R.channels (N₁ k) (N₂ k) ω).fDU ⬝ᵥ
        cgmThetaU (R.channels (N₁ k) (N₂ k) ω)‖ =
        ‖∑ n ∈ Finset.range (N₁ k), star (Ff (2, n) ω ()) *
          (Ff (0, n) ω () * unitPhase (star (Ff (0, n) ω ()) * Ff (1, n) ω ()))‖ := by
      have hfac : star (R.channels (N₁ k) (N₂ k) ω).fDU ⬝ᵥ
          cgmThetaU (R.channels (N₁ k) (N₂ k) ω) =
          unitPhase R.hAU * ∑ i : Fin (N₁ k), star (Ff (2, i.1) ω ()) *
            (Ff (0, i.1) ω () * unitPhase (star (Ff (0, i.1) ω ()) * Ff (1, i.1) ω ())) := by
        simp only [dotProduct, Pi.star_apply, cgmThetaU_def, phaseAlignVec_def, Finset.mul_sum,
          Case1Channels.fDU_def, Case1Channels.fAU_def, cascadedChannel_apply, star_mul',
          star_star, unitPhase_def, Ff, R.channels_fIU, R.channels_fAI, R.channels_fDI]
        have hhAU : (R.channels (N₁ k) (N₂ k) ω).hAU = R.hAU := rfl
        rw [hhAU]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hfac, norm_mul, norm_unitPhase, one_mul]
      congr 1
      exact Fin.sum_univ_eq_sum_range
        (fun n ↦ star (Ff (2, n) ω ()) *
          (Ff (0, n) ω () * unitPhase (star (Ff (0, n) ω ()) * Ff (1, n) ω ()))) (N₁ k)
    rw [hdot]
    field_simp [hk']
  · have hcomp := ((hgDU.comp hN₂_top).mul hN₂).pow 2
    simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0)] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hN₂_top.eventually_gt_atTop 0] with k hk
    have hk' : (N₂ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    dsimp only [Function.comp_apply, βg]
    have hdot : ‖star (R.channels (N₁ k) (N₂ k) ω).gDU ⬝ᵥ
        cgmThetaD (R.channels (N₁ k) (N₂ k) ω)‖ =
        ‖∑ n ∈ Finset.range (N₂ k), Fg (2, n) ω () *
          (star (Fg (0, n) ω ()) * unitPhase (star (Fg (1, n) ω ()) * Fg (0, n) ω ()))‖ := by
      have hfac : star (R.channels (N₁ k) (N₂ k) ω).gDU ⬝ᵥ
          cgmThetaD (R.channels (N₁ k) (N₂ k) ω) =
          unitPhase R.hDA * ∑ i : Fin (N₂ k), Fg (2, i.1) ω () *
            (star (Fg (0, i.1) ω ()) * unitPhase (star (Fg (1, i.1) ω ()) * Fg (0, i.1) ω ())) := by
        simp only [dotProduct, Pi.star_apply, cgmThetaD_def, phaseAlignVec_def, Finset.mul_sum,
          Case1Channels.gDU_def, Case1Channels.gDA_def, cascadedChannel_apply, star_mul',
          star_star, unitPhase_def, Fg, R.channels_gIA, R.channels_gDI, R.channels_gIU]
        have hhDA : (R.channels (N₁ k) (N₂ k) ω).hDA = R.hDA := rfl
        rw [hhDA]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hfac, norm_mul, norm_unitPhase, one_mul]
      congr 1
      exact Fin.sum_univ_eq_sum_range
        (fun n ↦ Fg (2, n) ω () *
          (star (Fg (0, n) ω ()) * unitPhase (star (Fg (1, n) ω ()) * Fg (0, n) ω ()))) (N₂ k)
    rw [hdot]
    field_simp [hk']

/-! ### Theorem 1: Case 1 Asymptotic Limit and Eventual FD Dominance -/

/-- Case 1 FD-vs-HD comparison quantity $U(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**})$
from Eq. (12) along an element-split sequence $(N_1(k), N_2(k))$
with total element count $N(k) = N_1(k) + N_2(k)$. -/
noncomputable def U1_seq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : RayleighChannelProcess Ω μ) (N₁ N₂ : ℕ → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  let C := R.channels (N₁ k) (N₂ k) ω
  let θU := cgmThetaU C
  let θD := cgmThetaD C
  let N : ℝ := ((N₁ k + N₂ k : ℕ) : ℝ)
  P.κU * (‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ θD‖ ^ 2 - 2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ θD‖) *
      ((2 : ℝ) ^ P.γA - 1) / (6 * ((2 : ℝ) ^ P.γD - 1) * N ^ 2) +
    P.κA * (‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ θU‖ ^ 2 - 2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ θU‖) *
      ((2 : ℝ) ^ P.γD - 1) * P.σDSq / (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * N ^ 2) -
    P.κA * (‖star C.fDU ⬝ᵥ θU‖ ^ 2 + ‖star C.gDU ⬝ᵥ θD‖ ^ 2) / N ^ 2

/-- Asymptotic limit of $U(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**})$ in Case 1
(repaired Eq. (13)). -/
noncomputable def theorem1Limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : RayleighChannelProcess Ω μ) (ρ : ℝ) : ℝ :=
  P.κU * ((2 : ℝ) ^ P.γA - 1) * (1 - ρ) ^ 2 * Real.pi ^ 2 * R.ϱgIA ^ 2 * R.ϱgDI ^ 2 /
      (96 * ((2 : ℝ) ^ P.γD - 1)) +
    γBar2 P * Real.pi ^ 2 * R.ϱfIU ^ 2 * R.ϱfAI ^ 2 * ρ ^ 2 /
      (96 * ((2 : ℝ) ^ P.γA - 1) * P.σASq)

theorem theorem1Limit_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : RayleighChannelProcess Ω μ) (ρ : ℝ) :
    theorem1Limit P R ρ =
      P.κU * ((2 : ℝ) ^ P.γA - 1) * (1 - ρ) ^ 2 * Real.pi ^ 2 * R.ϱgIA ^ 2 * R.ϱgDI ^ 2 /
          (96 * ((2 : ℝ) ^ P.γD - 1)) +
        γBar2 P * Real.pi ^ 2 * R.ϱfIU ^ 2 * R.ϱfAI ^ 2 * ρ ^ 2 /
          (96 * ((2 : ℝ) ^ P.γA - 1) * P.σASq) := by rfl

/-- Strict positivity of the Case 1 asymptotic limit for $0 < \rho < 1$. -/
theorem theorem1Limit_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : RayleighChannelProcess Ω μ) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    0 < theorem1Limit P R ρ := by
  rw [theorem1Limit]
  have h1 := P.κU_pos
  have h2 := two_rpow_γA_sub_one_pos P
  have h3 := two_rpow_γD_sub_one_pos P
  have h4 := γBar2_pos P
  have h5 := P.σASq_pos
  have h6 := R.ϱgIA_pos
  have h7 := R.ϱgDI_pos
  have h8 := R.ϱfIU_pos
  have h9 := R.ϱfAI_pos
  have h10 : 0 < 1 - ρ := by linarith
  have h11 := Real.pi_pos
  positivity

/-- **Theorem 1 asymptotic limit (`\label{theorem_1}`, Eq. (13) `\label{condition22}`).**
Along any element-split sequence $(N_1(k), N_2(k))$ with $N(k) = N_1(k) + N_2(k) \to \infty$ and
$N_1(k) / N(k) \to \rho \in (0, 1)$, $U(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**})$
converges almost surely to `theorem1Limit P R ρ > 0`. -/
theorem theorem1_asymptotic_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : RayleighChannelProcess Ω μ) {N₁ N₂ : ℕ → ℕ} {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hN : Tendsto (fun k ↦ N₁ k + N₂ k) atTop atTop)
    (hN₁ : Tendsto (fun k ↦ (N₁ k : ℝ) / ((N₁ k + N₂ k : ℕ) : ℝ)) atTop (𝓝 ρ)) :
    (∀ᵐ ω ∂μ, Tendsto (fun k ↦ U1_seq P R N₁ N₂ k ω) atTop (𝓝 (theorem1Limit P R ρ))) ∧
      0 < theorem1Limit P R ρ := by
  have h2D := (two_rpow_γD_sub_one_pos P).ne'
  have h2A := (two_rpow_γA_sub_one_pos P).ne'
  have hσA := P.σASq_pos.ne'
  refine ⟨?_, theorem1Limit_pos P R hρ₀ hρ₁⟩
  filter_upwards [cgm_case1_limits_ae R hρ₀ hρ₁ hN hN₁] with ω ⟨hfAU, hgDA, hfDU, hgDU⟩
  have hD_quad : Tendsto (fun k ↦
      (‖R.hDA‖ ^ 2 +
        ‖star (R.channels (N₁ k) (N₂ k) ω).gDA ⬝ᵥ cgmThetaD (R.channels (N₁ k) (N₂ k) ω)‖ ^ 2 -
        2 * ‖R.hDA‖ *
          ‖star (R.channels (N₁ k) (N₂ k) ω).gDA ⬝ᵥ cgmThetaD (R.channels (N₁ k) (N₂ k) ω)‖) /
        ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2)
      atTop (𝓝 ((Real.pi * R.ϱgIA * R.ϱgDI * (1 - ρ) / 4) ^ 2)) := by
    have hcomb := ((tendsto_const_div_nat_sq (‖R.hDA‖ ^ 2) hN).add (hgDA.pow 2)).sub
      ((tendsto_const_div_nat (2 * ‖R.hDA‖) hN).mul hgDA)
    simp only [zero_add, zero_mul, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    have hNk : ((N₁ k + N₂ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hNk]
  have hU_quad : Tendsto (fun k ↦
      (‖R.hAU‖ ^ 2 +
        ‖star (R.channels (N₁ k) (N₂ k) ω).fAU ⬝ᵥ cgmThetaU (R.channels (N₁ k) (N₂ k) ω)‖ ^ 2 -
        2 * ‖R.hAU‖ *
          ‖star (R.channels (N₁ k) (N₂ k) ω).fAU ⬝ᵥ cgmThetaU (R.channels (N₁ k) (N₂ k) ω)‖) /
        ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2)
      atTop (𝓝 ((Real.pi * R.ϱfIU * R.ϱfAI * ρ / 4) ^ 2)) := by
    have hcomb := ((tendsto_const_div_nat_sq (‖R.hAU‖ ^ 2) hN).add (hfAU.pow 2)).sub
      ((tendsto_const_div_nat (2 * ‖R.hAU‖) hN).mul hfAU)
    simp only [zero_add, zero_mul, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    have hNk : ((N₁ k + N₂ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hNk]
  have h1 := (tendsto_const_nhds (x := P.κU * ((2 : ℝ) ^ P.γA - 1) /
      (6 * ((2 : ℝ) ^ P.γD - 1)))).mul hD_quad
  have h2 := (tendsto_const_nhds (x := P.κA * ((2 : ℝ) ^ P.γD - 1) * P.σDSq /
      (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq))).mul hU_quad
  have h3 := (tendsto_const_nhds (x := P.κA)).mul (hfDU.add hgDU)
  have htot := (h1.add h2).sub h3
  have hlim_eq : P.κU * ((2 : ℝ) ^ P.γA - 1) / (6 * ((2 : ℝ) ^ P.γD - 1)) *
        (Real.pi * R.ϱgIA * R.ϱgDI * (1 - ρ) / 4) ^ 2 +
      P.κA * ((2 : ℝ) ^ P.γD - 1) * P.σDSq / (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq) *
        (Real.pi * R.ϱfIU * R.ϱfAI * ρ / 4) ^ 2 -
      P.κA * (0 + 0) = theorem1Limit P R ρ := by
    rw [theorem1Limit, γBar2_def]
    field_simp [h2D, h2A, hσA]
    ring
  rw [hlim_eq] at htot
  refine htot.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with k hk
  have hNk : ((N₁ k + N₂ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  dsimp only [U1_seq]
  have hhAU : (R.channels (N₁ k) (N₂ k) ω).hAU = R.hAU := rfl
  have hhDA : (R.channels (N₁ k) (N₂ k) ω).hDA = R.hDA := rfl
  rw [hhAU, hhDA]
  field_simp [hNk, h2D, h2A, hσA]

private theorem rpow_two_mul_sub_one (x : ℝ) :
    (2 : ℝ) ^ (2 * x) - 1 = ((2 : ℝ) ^ x - 1) ^ 2 + 2 * ((2 : ℝ) ^ x - 1) := by
  have h : (2 : ℝ) ^ (2 * x) = ((2 : ℝ) ^ x) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_two]
  rw [h]
  ring

private theorem tildeL1_sub_L1_cgm_ge {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (hN : 0 < N₁ + N₂) (hlamU : 0 < C.lambdaU (cgmThetaU C))
    (hlamD : 0 < C.lambdaD (cgmThetaD C)) :
    let θU := cgmThetaU C
    let θD := cgmThetaD C
    let N : ℝ := ((N₁ + N₂ : ℕ) : ℝ)
    P.κU * (‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ θD‖ ^ 2 - 2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ θD‖) *
        ((2 : ℝ) ^ P.γA - 1) / (6 * ((2 : ℝ) ^ P.γD - 1) * N ^ 2) +
      P.κA * (‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ θU‖ ^ 2 - 2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ θU‖) *
        ((2 : ℝ) ^ P.γD - 1) * P.σDSq / (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * N ^ 2) -
      P.κA * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ θU‖ ^ 2 + ‖star C.gDU ⬝ᵥ θD‖ ^ 2) / N ^ 2 ≤
      C.lambdaD θD * C.lambdaU θU * (tildeL1 P C θU θD - L1 P C θU θD) /
        (3 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * N ^ 2) := by
  intro θU θD N
  have hN_pos : 0 < N := Nat.cast_pos.mpr hN
  have h2A := two_rpow_γA_sub_one_pos P
  have h2D := two_rpow_γD_sub_one_pos P
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have hκU := P.κU_pos
  have hκA := P.κA_pos
  have hlamU' : C.lambdaU θU ≠ 0 := hlamU.ne'
  have hlamD' : C.lambdaD θD ≠ 0 := hlamD.ne'
  have hDU : C.lambdaDU θU θD ≤
      3 * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ θU‖ ^ 2 + ‖star C.gDU ⬝ᵥ θD‖ ^ 2) := by
    rw [Case1Channels.lambdaDU_def]
    have htri : ‖C.g + star C.fDU ⬝ᵥ θU + star C.gDU ⬝ᵥ θD‖ ≤
        ‖C.g‖ + ‖star C.fDU ⬝ᵥ θU‖ + ‖star C.gDU ⬝ᵥ θD‖ := by
      linarith [norm_add_le (C.g + star C.fDU ⬝ᵥ θU) (star C.gDU ⬝ᵥ θD),
        norm_add_le C.g (star C.fDU ⬝ᵥ θU)]
    have hsq1 : ‖C.g + star C.fDU ⬝ᵥ θU + star C.gDU ⬝ᵥ θD‖ ^ 2 ≤
        (‖C.g‖ + ‖star C.fDU ⬝ᵥ θU‖ + ‖star C.gDU ⬝ᵥ θD‖) ^ 2 := by
      nlinarith [norm_nonneg (C.g + star C.fDU ⬝ᵥ θU + star C.gDU ⬝ᵥ θD)]
    have hsq2 : (‖C.g‖ + ‖star C.fDU ⬝ᵥ θU‖ + ‖star C.gDU ⬝ᵥ θD‖) ^ 2 ≤
        3 * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ θU‖ ^ 2 + ‖star C.gDU ⬝ᵥ θD‖ ^ 2) := by
      nlinarith [sq_nonneg (‖C.g‖ - ‖star C.fDU ⬝ᵥ θU‖),
        sq_nonneg (‖star C.fDU ⬝ᵥ θU‖ - ‖star C.gDU ⬝ᵥ θD‖),
        sq_nonneg (‖star C.gDU ⬝ᵥ θD‖ - ‖C.g‖)]
    exact hsq1.trans hsq2
  have hlbU : ‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ θU‖ ^ 2 - 2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ θU‖ ≤
      C.lambdaU θU := by
    rw [Case1Channels.lambdaU_def]
    exact sub_norm_sq_le_norm_add_sq C.hAU (star C.fAU ⬝ᵥ θU)
  have hlbD : ‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ θD‖ ^ 2 - 2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ θD‖ ≤
      C.lambdaD θD := by
    rw [Case1Channels.lambdaD_def]
    exact sub_norm_sq_le_norm_add_sq C.hDA (star C.gDA ⬝ᵥ θD)
  have hdiff : C.lambdaD θD * C.lambdaU θU * (tildeL1 P C θU θD - L1 P C θU θD) /
        (3 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * N ^ 2) =
      P.κU * C.lambdaD θD * ((2 : ℝ) ^ P.γA - 1) / (6 * ((2 : ℝ) ^ P.γD - 1) * N ^ 2) +
        P.κA * C.lambdaU θU * ((2 : ℝ) ^ P.γD - 1) * P.σDSq /
          (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * N ^ 2) -
        P.κA * C.lambdaDU θU θD / (3 * N ^ 2) := by
    rw [tildeL1_def, L1_def, rpow_two_mul_sub_one P.γA, rpow_two_mul_sub_one P.γD,
      γBar1_def, γBar2_def, γBar3_def]
    field_simp [hlamU', hlamD', h2A.ne', h2D.ne', hσA.ne', hN_pos.ne']
    ring
  rw [hdiff]
  have ht1 : P.κU * (‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ θD‖ ^ 2 - 2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ θD‖) *
        ((2 : ℝ) ^ P.γA - 1) / (6 * ((2 : ℝ) ^ P.γD - 1) * N ^ 2) ≤
      P.κU * C.lambdaD θD * ((2 : ℝ) ^ P.γA - 1) / (6 * ((2 : ℝ) ^ P.γD - 1) * N ^ 2) := by
    gcongr
  have ht2 : P.κA * (‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ θU‖ ^ 2 - 2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ θU‖) *
        ((2 : ℝ) ^ P.γD - 1) * P.σDSq / (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * N ^ 2) ≤
      P.κA * C.lambdaU θU * ((2 : ℝ) ^ P.γD - 1) * P.σDSq /
        (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * N ^ 2) := by
    gcongr
  have ht3 : P.κA * C.lambdaDU θU θD / (3 * N ^ 2) ≤
      P.κA * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ θU‖ ^ 2 + ‖star C.gDU ⬝ᵥ θD‖ ^ 2) / N ^ 2 := by
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDU hκA.le)
      (by positivity : 0 ≤ 3 * N ^ 2)
    convert this using 1
    field_simp [hN_pos.ne']
  linarith

/-- **Theorem 1 eventual FD superiority over HD.**
Almost surely, for all sufficiently large $k$, both Case 1 CGM channel gains are strictly positive
and the Case 1 FD power objective at $(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**})$ is
at most the optimal HD Case 1 power objective regardless of the direct interference $g$. -/
theorem theorem1_eventually_fd_le_hd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : RayleighChannelProcess Ω μ) {N₁ N₂ : ℕ → ℕ} {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hN : Tendsto (fun k ↦ N₁ k + N₂ k) atTop atTop)
    (hN₁ : Tendsto (fun k ↦ (N₁ k : ℝ) / ((N₁ k + N₂ k : ℕ) : ℝ)) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
      let C := R.channels (N₁ k) (N₂ k) ω
      0 < C.lambdaU (cgmThetaU C) ∧ 0 < C.lambdaD (cgmThetaD C) ∧
        L1 P C (cgmThetaU C) (cgmThetaD C) ≤ tildeL1 P C (cgmThetaU C) (cgmThetaD C) := by
  have hlim := (theorem1_asymptotic_limit P R hρ₀ hρ₁ hN hN₁).1
  have hpos := theorem1Limit_pos P R hρ₀ hρ₁
  have hg_zero := tendsto_const_div_nat_sq (P.κA * ‖R.g‖ ^ 2) hN
  filter_upwards [hlim, cgm_case1_limits_ae R hρ₀ hρ₁ hN hN₁] with ω hU1 ⟨hfAU, hgDA, _, _⟩
  have hU1_gt : ∀ᶠ k in atTop, theorem1Limit P R ρ / 2 ≤ U1_seq P R N₁ N₂ k ω :=
    hU1.eventually (Ici_mem_nhds (by linarith))
  have hg_lt : ∀ᶠ k in atTop,
      P.κA * ‖R.g‖ ^ 2 / ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2 ≤ theorem1Limit P R ρ / 2 :=
    hg_zero.eventually (Iic_mem_nhds (by linarith))
  have hf_pos : ∀ᶠ k in atTop,
      0 < ‖star (R.channels (N₁ k) (N₂ k) ω).fAU ⬝ᵥ cgmThetaU (R.channels (N₁ k) (N₂ k) ω)‖ /
        ((N₁ k + N₂ k : ℕ) : ℝ) := by
    have hfp : 0 < Real.pi * R.ϱfIU * R.ϱfAI * ρ / 4 := by
      have := R.ϱfIU_pos; have := R.ϱfAI_pos; have := Real.pi_pos; positivity
    exact hfAU.eventually (Ioi_mem_nhds hfp)
  have hg_pos : ∀ᶠ k in atTop,
      0 < ‖star (R.channels (N₁ k) (N₂ k) ω).gDA ⬝ᵥ cgmThetaD (R.channels (N₁ k) (N₂ k) ω)‖ /
        ((N₁ k + N₂ k : ℕ) : ℝ) := by
    have hgp : 0 < Real.pi * R.ϱgIA * R.ϱgDI * (1 - ρ) / 4 := by
      have := R.ϱgIA_pos; have := R.ϱgDI_pos; have := Real.pi_pos
      have : 0 < 1 - ρ := by linarith
      positivity
    exact hgDA.eventually (Ioi_mem_nhds hgp)
  filter_upwards [hN.eventually_gt_atTop 0, hU1_gt, hg_lt, hf_pos, hg_pos] with
    k hk hU1k hgk hfk hgk'
  let C := R.channels (N₁ k) (N₂ k) ω
  have hNk_pos : (0 : ℝ) < ((N₁ k + N₂ k : ℕ) : ℝ) := Nat.cast_pos.mpr hk
  have hlamU : 0 < C.lambdaU (cgmThetaU C) := by
    rw [Case1Channels.lambdaU_def, cgmThetaU_def, norm_sq_add_star_dotProduct_phaseAlignVec]
    have hsum_pos : 0 < ∑ i : Fin (N₁ k), ‖C.fAU i‖ := by
      rw [← norm_star_dotProduct_phaseAlignVec C.hAU C.fAU]
      exact (div_pos_iff_of_pos_right hNk_pos).mp hfk
    have : 0 < ‖C.hAU‖ + ∑ i : Fin (N₁ k), ‖C.fAU i‖ :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) hsum_pos
    positivity
  have hlamD : 0 < C.lambdaD (cgmThetaD C) := by
    rw [Case1Channels.lambdaD_def, cgmThetaD_def, norm_sq_add_star_dotProduct_phaseAlignVec]
    have hsum_pos : 0 < ∑ i : Fin (N₂ k), ‖C.gDA i‖ := by
      rw [← norm_star_dotProduct_phaseAlignVec C.hDA C.gDA]
      exact (div_pos_iff_of_pos_right hNk_pos).mp hgk'
    have : 0 < ‖C.hDA‖ + ∑ i : Fin (N₂ k), ‖C.gDA i‖ :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) hsum_pos
    positivity
  refine ⟨hlamU, hlamD, ?_⟩
  have hmain := tildeL1_sub_L1_cgm_ge P C hk hlamU hlamD
  have hlhs : U1_seq P R N₁ N₂ k ω - P.κA * ‖R.g‖ ^ 2 / ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2 =
      P.κU * (‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ^ 2 -
          2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ cgmThetaD C‖) *
        ((2 : ℝ) ^ P.γA - 1) / (6 * ((2 : ℝ) ^ P.γD - 1) * ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2) +
      P.κA * (‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ^ 2 -
          2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ cgmThetaU C‖) *
        ((2 : ℝ) ^ P.γD - 1) * P.σDSq /
        (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2) -
      P.κA * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ cgmThetaU C‖ ^ 2 + ‖star C.gDU ⬝ᵥ cgmThetaD C‖ ^ 2) /
        ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2 := by
    dsimp only [U1_seq]
    have hg : C.g = R.g := rfl
    rw [hg]
    ring
  have hnonneg : 0 ≤ C.lambdaD (cgmThetaD C) * C.lambdaU (cgmThetaU C) *
      (tildeL1 P C (cgmThetaU C) (cgmThetaD C) - L1 P C (cgmThetaU C) (cgmThetaD C)) /
      (3 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) *
        ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2) := by
    linarith
  have hden_pos : 0 < 3 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) *
      ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2 := by
    have := two_rpow_γD_sub_one_pos P; have := two_rpow_γA_sub_one_pos P; have := P.σASq_pos
    positivity
  have hnum_nonneg : 0 ≤ C.lambdaD (cgmThetaD C) * C.lambdaU (cgmThetaU C) *
      (tildeL1 P C (cgmThetaU C) (cgmThetaD C) - L1 P C (cgmThetaU C) (cgmThetaD C)) := by
    have := (le_div_iff₀ hden_pos).mp hnonneg
    linarith
  have hprod_pos : 0 < C.lambdaD (cgmThetaD C) * C.lambdaU (cgmThetaU C) :=
    mul_pos hlamD hlamU
  nlinarith

/-! ### Theorem 2: Case 2 Asymptotic Limit and Eventual FD Dominance -/

/-- Case 2 FD-vs-HD comparison quantity $U(\boldsymbol{\theta}_{DU}^{**})$ from Eq. (21) along
an element-count sequence $N(k)$. -/
noncomputable def U2_seq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case2RayleighProcess Ω μ) (N : ℕ → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  let C := R.channels (N k) ω
  let θDU := cgmThetaDU2 C
  P.κU * ((2 : ℝ) ^ P.γA - 1) *
      (‖C.hDA‖ ^ 2 + ‖star C.gTildeDA ⬝ᵥ θDU‖ ^ 2 - 2 * ‖C.hDA‖ * ‖star C.gTildeDA ⬝ᵥ θDU‖) /
      (4 * ((2 : ℝ) ^ P.γD - 1) * (N k : ℝ) ^ 2) +
    P.κA * ((2 : ℝ) ^ P.γD - 1) * ‖C.hAU‖ ^ 2 * P.σDSq /
      (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N k : ℝ) ^ 2) -
    P.κA * ‖star C.gTildeDU ⬝ᵥ θDU‖ ^ 2 / (N k : ℝ) ^ 2

/-- Asymptotic limit of $U(\boldsymbol{\theta}_{DU}^{**})$ in Case 2 (repaired Eq. (22)). -/
noncomputable def theorem2Limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case2RayleighProcess Ω μ) : ℝ :=
  P.κU * ((2 : ℝ) ^ P.γA - 1) * Real.pi ^ 2 * R.ϱgTildeIA ^ 2 * R.ϱgTildeDI ^ 2 /
    (64 * ((2 : ℝ) ^ P.γD - 1))

theorem theorem2Limit_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case2RayleighProcess Ω μ) :
    theorem2Limit P R =
      P.κU * ((2 : ℝ) ^ P.γA - 1) * Real.pi ^ 2 * R.ϱgTildeIA ^ 2 * R.ϱgTildeDI ^ 2 /
        (64 * ((2 : ℝ) ^ P.γD - 1)) := by rfl

/-- Strict positivity of the Case 2 asymptotic limit. -/
theorem theorem2Limit_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case2RayleighProcess Ω μ) :
    0 < theorem2Limit P R := by
  rw [theorem2Limit]
  have h1 := P.κU_pos
  have h2 := two_rpow_γA_sub_one_pos P
  have h3 := two_rpow_γD_sub_one_pos P
  have h4 := R.ϱgTildeIA_pos
  have h5 := R.ϱgTildeDI_pos
  have h6 := Real.pi_pos
  positivity

private theorem cgm_case2_limits_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Case2RayleighProcess Ω μ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦
        ‖star (R.channels (N k) ω).gTildeDA ⬝ᵥ cgmThetaDU2 (R.channels (N k) ω)‖ / (N k : ℝ))
        atTop (𝓝 (Real.pi * R.ϱgTildeIA * R.ϱgTildeDI / 4)) ∧
      Tendsto (fun k ↦
        ‖star (R.channels (N k) ω).gTildeDU ⬝ᵥ cgmThetaDU2 (R.channels (N k) ω)‖ ^ 2 /
          (N k : ℝ) ^ 2)
        atTop (𝓝 0) := by
  have hind_g : iIndepFun (Sum.elim R.gTildeIA R.gTildeDI) μ :=
    (R.indepLinks.precomp (sumElim_emb_injective (by decide : (0 : Fin 3) ≠ 1))).congr
      fun s ↦ by cases s <;> rfl
  let Fg : Fin 3 × ℕ → Ω → Unit → ℂ := fun p ↦
    match p.1 with | 0 => R.gTildeDI p.2 | 1 => R.gTildeIA p.2 | 2 => R.gTildeIU p.2
  have hind_Fg : iIndepFun Fg μ := by
    let emb : Fin 3 × ℕ → Fin 3 × ℕ := fun p ↦
      (match p.1 with | 0 => 1 | 1 => 0 | 2 => 2, p.2)
    have hemb : Function.Injective emb := by
      rintro ⟨i, m⟩ ⟨j, n⟩ h
      have h1 := (Prod.ext_iff.mp h).1
      have h2 := (Prod.ext_iff.mp h).2
      subst h2
      fin_cases i <;> fin_cases j <;> simp [emb] at h1 ⊢
    refine (R.indepLinks.precomp hemb).congr fun ⟨i, n⟩ ↦ ?_
    fin_cases i <;> rfl
  let βg : ℂ × ℂ → ℂ := fun p ↦ star p.1 * unitPhase (star p.2 * p.1)
  have hβg_meas : Measurable βg :=
    (continuous_star.measurable.comp measurable_fst).mul (measurable_unitPhase.comp
      ((continuous_star.measurable.comp measurable_snd).mul measurable_fst))
  have hgDA_ae := tendsto_avg_norm_mul_ae R.ϱgTildeIA_pos R.ϱgTildeDI_pos
    R.hasLaw_gTildeIA R.hasLaw_gTildeDI hind_g
  have hgDU_ae := tendsto_avg_zero_mean_triple_ae R.ϱgTildeDI_pos R.ϱgTildeIU_pos
    R.hasLaw_gTildeDI R.hasLaw_gTildeIA R.hasLaw_gTildeIU hind_Fg
    (fun z ↦ z) measurable_id (fun _ ↦ rfl) (integral_eval_rayleigh_eq_zero (R.hasLaw_gTildeIU 0))
    βg hβg_meas (fun p ↦ by simp [βg, norm_unitPhase])
  filter_upwards [hgDA_ae, hgDU_ae] with ω hgDA hgDU
  refine ⟨?_, ?_⟩
  · refine (hgDA.comp hN).congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [cgmThetaDU2_def, norm_star_dotProduct_phaseAlignVec]
    have hsum : (∑ i : Fin (N k), ‖(R.channels (N k) ω).gTildeDA i‖) =
        ∑ n ∈ Finset.range (N k), ‖R.gTildeIA n ω ()‖ * ‖R.gTildeDI n ω ()‖ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Case2Channels.gTildeDA_def, cascadedChannel_apply,
        R.channels_gTildeIA, R.channels_gTildeDI]
    rw [hsum]
  · have hcomp := (hgDU.comp hN).pow 2
    rw [zero_pow (by norm_num : 2 ≠ 0)] at hcomp
    refine hcomp.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply, βg]
    have hdot : ‖star (R.channels (N k) ω).gTildeDU ⬝ᵥ cgmThetaDU2 (R.channels (N k) ω)‖ =
        ‖∑ n ∈ Finset.range (N k), Fg (2, n) ω () *
          (star (Fg (0, n) ω ()) * unitPhase (star (Fg (1, n) ω ()) * Fg (0, n) ω ()))‖ := by
      have hfac : star (R.channels (N k) ω).gTildeDU ⬝ᵥ cgmThetaDU2 (R.channels (N k) ω) =
          unitPhase R.hDA * ∑ i : Fin (N k), Fg (2, i.1) ω () *
            (star (Fg (0, i.1) ω ()) * unitPhase (star (Fg (1, i.1) ω ()) * Fg (0, i.1) ω ())) := by
        simp only [dotProduct, Pi.star_apply, cgmThetaDU2_def, phaseAlignVec_def, Finset.mul_sum,
          Case2Channels.gTildeDU_def, Case2Channels.gTildeDA_def, cascadedChannel_apply, star_mul',
          star_star, unitPhase_def, Fg, R.channels_gTildeIA, R.channels_gTildeDI,
          R.channels_gTildeIU]
        have hhDA : (R.channels (N k) ω).hDA = R.hDA := rfl
        rw [hhDA]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hfac, norm_mul, norm_unitPhase, one_mul]
      congr 1
      exact Fin.sum_univ_eq_sum_range
        (fun n ↦ Fg (2, n) ω () *
          (star (Fg (0, n) ω ()) * unitPhase (star (Fg (1, n) ω ()) * Fg (0, n) ω ()))) (N k)
    rw [← hdot, div_pow]

/-- **Theorem 2 asymptotic limit (`\label{theorem_2}`, Eq. (22) `\label{condition2}`).**
Along any sequence $N(k) \to \infty$, $U(\boldsymbol{\theta}_{DU}^{**})$ converges almost surely
to `theorem2Limit P R > 0`. -/
theorem theorem2_asymptotic_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case2RayleighProcess Ω μ) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) :
    (∀ᵐ ω ∂μ, Tendsto (fun k ↦ U2_seq P R N k ω) atTop (𝓝 (theorem2Limit P R))) ∧
      0 < theorem2Limit P R := by
  have h2D := (two_rpow_γD_sub_one_pos P).ne'
  have h2A := (two_rpow_γA_sub_one_pos P).ne'
  have hσA := P.σASq_pos.ne'
  refine ⟨?_, theorem2Limit_pos P R⟩
  filter_upwards [cgm_case2_limits_ae R hN] with ω ⟨hgDA, hgDU⟩
  have hD_quad : Tendsto (fun k ↦
      (‖R.hDA‖ ^ 2 +
        ‖star (R.channels (N k) ω).gTildeDA ⬝ᵥ cgmThetaDU2 (R.channels (N k) ω)‖ ^ 2 -
        2 * ‖R.hDA‖ *
          ‖star (R.channels (N k) ω).gTildeDA ⬝ᵥ cgmThetaDU2 (R.channels (N k) ω)‖) /
        (N k : ℝ) ^ 2)
      atTop (𝓝 ((Real.pi * R.ϱgTildeIA * R.ϱgTildeDI / 4) ^ 2)) := by
    have hcomb := ((tendsto_const_div_nat_sq (‖R.hDA‖ ^ 2) hN).add (hgDA.pow 2)).sub
      ((tendsto_const_div_nat (2 * ‖R.hDA‖) hN).mul hgDA)
    simp only [zero_add, zero_mul, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    have hNk : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hNk]
  have h1 := (tendsto_const_nhds (x := P.κU * ((2 : ℝ) ^ P.γA - 1) /
      (4 * ((2 : ℝ) ^ P.γD - 1)))).mul hD_quad
  have h2 := tendsto_const_div_nat_sq
    (P.κA * ((2 : ℝ) ^ P.γD - 1) * ‖R.hAU‖ ^ 2 * P.σDSq /
      (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq)) hN
  have h3 := (tendsto_const_nhds (x := P.κA)).mul hgDU
  have htot := (h1.add h2).sub h3
  have hlim_eq : P.κU * ((2 : ℝ) ^ P.γA - 1) / (4 * ((2 : ℝ) ^ P.γD - 1)) *
      (Real.pi * R.ϱgTildeIA * R.ϱgTildeDI / 4) ^ 2 + 0 - P.κA * 0 = theorem2Limit P R := by
    rw [theorem2Limit]
    field_simp [h2D]
    ring
  rw [hlim_eq] at htot
  refine htot.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with k hk
  have hNk : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  dsimp only [U2_seq]
  have hhAU : (R.channels (N k) ω).hAU = R.hAU := rfl
  have hhDA : (R.channels (N k) ω).hDA = R.hDA := rfl
  rw [hhAU, hhDA]
  field_simp [hNk, h2D, h2A, hσA]

private theorem tildeL2_sub_L2_cgm_ge {N : ℕ} (P : SystemParams) (C : Case2Channels N)
    (hN : 0 < N) (hhAU : C.hAU ≠ 0) (homD : 0 < C.omegaD (cgmThetaDU2 C)) :
    let θDU := cgmThetaDU2 C
    P.κU * ((2 : ℝ) ^ P.γA - 1) *
        (‖C.hDA‖ ^ 2 + ‖star C.gTildeDA ⬝ᵥ θDU‖ ^ 2 - 2 * ‖C.hDA‖ * ‖star C.gTildeDA ⬝ᵥ θDU‖) /
        (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
      P.κA * ((2 : ℝ) ^ P.γD - 1) * ‖C.hAU‖ ^ 2 * P.σDSq /
        (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
      P.κA * (‖C.g‖ ^ 2 + ‖star C.gTildeDU ⬝ᵥ θDU‖ ^ 2) / (N : ℝ) ^ 2 ≤
      ‖C.hAU‖ ^ 2 * C.omegaD θDU * (tildeL2 P C θDU - L2 P C θDU) /
        (2 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N : ℝ) ^ 2) := by
  intro θDU
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hAU_pos : 0 < ‖C.hAU‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhAU)
  have homD' : C.omegaD θDU ≠ 0 := homD.ne'
  have h2A := two_rpow_γA_sub_one_pos P
  have h2D := two_rpow_γD_sub_one_pos P
  have hσA := P.σASq_pos
  have hκU := P.κU_pos
  have hκA := P.κA_pos
  have hDU : C.omegaDU θDU ≤ 2 * (‖C.g‖ ^ 2 + ‖star C.gTildeDU ⬝ᵥ θDU‖ ^ 2) := by
    rw [Case2Channels.omegaDU_def]
    have htri : ‖C.g + star C.gTildeDU ⬝ᵥ θDU‖ ≤ ‖C.g‖ + ‖star C.gTildeDU ⬝ᵥ θDU‖ :=
      norm_add_le _ _
    have hsq1 : ‖C.g + star C.gTildeDU ⬝ᵥ θDU‖ ^ 2 ≤ (‖C.g‖ + ‖star C.gTildeDU ⬝ᵥ θDU‖) ^ 2 := by
      nlinarith [norm_nonneg (C.g + star C.gTildeDU ⬝ᵥ θDU)]
    have hsq2 : (‖C.g‖ + ‖star C.gTildeDU ⬝ᵥ θDU‖) ^ 2 ≤
        2 * (‖C.g‖ ^ 2 + ‖star C.gTildeDU ⬝ᵥ θDU‖ ^ 2) := by
      nlinarith [sq_nonneg (‖C.g‖ - ‖star C.gTildeDU ⬝ᵥ θDU‖)]
    exact hsq1.trans hsq2
  have hlbD : ‖C.hDA‖ ^ 2 + ‖star C.gTildeDA ⬝ᵥ θDU‖ ^ 2 -
      2 * ‖C.hDA‖ * ‖star C.gTildeDA ⬝ᵥ θDU‖ ≤ C.omegaD θDU := by
    rw [Case2Channels.omegaD_def]
    exact sub_norm_sq_le_norm_add_sq C.hDA (star C.gTildeDA ⬝ᵥ θDU)
  have hdiff : ‖C.hAU‖ ^ 2 * C.omegaD θDU * (tildeL2 P C θDU - L2 P C θDU) /
        (2 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N : ℝ) ^ 2) =
      P.κU * ((2 : ℝ) ^ P.γA - 1) * C.omegaD θDU / (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
        P.κA * ((2 : ℝ) ^ P.γD - 1) * ‖C.hAU‖ ^ 2 * P.σDSq /
          (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
        P.κA * C.omegaDU θDU / (2 * (N : ℝ) ^ 2) := by
    rw [tildeL2_def, L2_def, rpow_two_mul_sub_one P.γA, rpow_two_mul_sub_one P.γD,
      γBar1_def, γBar2_def, γBar3_def]
    field_simp [hAU_pos.ne', homD', h2A.ne', h2D.ne', hσA.ne', hN_pos.ne']
    ring
  rw [hdiff]
  have ht1 : P.κU * ((2 : ℝ) ^ P.γA - 1) *
        (‖C.hDA‖ ^ 2 + ‖star C.gTildeDA ⬝ᵥ θDU‖ ^ 2 - 2 * ‖C.hDA‖ * ‖star C.gTildeDA ⬝ᵥ θDU‖) /
        (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) ≤
      P.κU * ((2 : ℝ) ^ P.γA - 1) * C.omegaD θDU /
        (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) := by
    gcongr
  have ht3 : P.κA * C.omegaDU θDU / (2 * (N : ℝ) ^ 2) ≤
      P.κA * (‖C.g‖ ^ 2 + ‖star C.gTildeDU ⬝ᵥ θDU‖ ^ 2) / (N : ℝ) ^ 2 := by
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDU hκA.le)
      (by positivity : 0 ≤ 2 * (N : ℝ) ^ 2)
    convert this using 1
    field_simp [hN_pos.ne']
  linarith

/-- **Theorem 2 eventual FD superiority over HD.**
When the direct UL-to-AP link $h_{AU} \neq 0$, almost surely for all sufficiently large $k$, the
Case 2 CGM channel gain $\omega_D(\boldsymbol{\theta}_{DU}^{**}) > 0$ and the Case 2 FD power
objective at $\boldsymbol{\theta}_{DU}^{**}$ is at most the optimal HD Case 2 power objective
regardless of $g$. -/
theorem theorem2_eventually_fd_le_hd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case2RayleighProcess Ω μ) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hhAU : R.hAU ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
      let C := R.channels (N k) ω
      0 < C.omegaD (cgmThetaDU2 C) ∧
        L2 P C (cgmThetaDU2 C) ≤ tildeL2 P C (cgmThetaDU2 C) := by
  have hlim := (theorem2_asymptotic_limit P R hN).1
  have hpos := theorem2Limit_pos P R
  have hg_zero := tendsto_const_div_nat_sq (P.κA * ‖R.g‖ ^ 2) hN
  filter_upwards [hlim, cgm_case2_limits_ae R hN] with ω hU2 ⟨hgDA, _⟩
  have hU2_gt : ∀ᶠ k in atTop, theorem2Limit P R / 2 ≤ U2_seq P R N k ω :=
    hU2.eventually (Ici_mem_nhds (by linarith))
  have hg_lt : ∀ᶠ k in atTop, P.κA * ‖R.g‖ ^ 2 / (N k : ℝ) ^ 2 ≤ theorem2Limit P R / 2 :=
    hg_zero.eventually (Iic_mem_nhds (by linarith))
  have hg_pos : ∀ᶠ k in atTop,
      0 < ‖star (R.channels (N k) ω).gTildeDA ⬝ᵥ cgmThetaDU2 (R.channels (N k) ω)‖ / (N k : ℝ) := by
    have hgp : 0 < Real.pi * R.ϱgTildeIA * R.ϱgTildeDI / 4 := by
      have := R.ϱgTildeIA_pos; have := R.ϱgTildeDI_pos; have := Real.pi_pos; positivity
    exact hgDA.eventually (Ioi_mem_nhds hgp)
  filter_upwards [hN.eventually_gt_atTop 0, hU2_gt, hg_lt, hg_pos] with k hk hU2k hgk hgk'
  let C := R.channels (N k) ω
  have hNk_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr hk
  have homD : 0 < C.omegaD (cgmThetaDU2 C) := by
    rw [Case2Channels.omegaD_def, cgmThetaDU2_def, norm_sq_add_star_dotProduct_phaseAlignVec]
    have hsum_pos : 0 < ∑ i : Fin (N k), ‖C.gTildeDA i‖ := by
      rw [← norm_star_dotProduct_phaseAlignVec C.hDA C.gTildeDA]
      exact (div_pos_iff_of_pos_right hNk_pos).mp hgk'
    have : 0 < ‖C.hDA‖ + ∑ i : Fin (N k), ‖C.gTildeDA i‖ :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) hsum_pos
    positivity
  refine ⟨homD, ?_⟩
  have hmain := tildeL2_sub_L2_cgm_ge P C hk hhAU homD
  have hlhs : U2_seq P R N k ω - P.κA * ‖R.g‖ ^ 2 / (N k : ℝ) ^ 2 =
      P.κU * ((2 : ℝ) ^ P.γA - 1) *
        (‖C.hDA‖ ^ 2 + ‖star C.gTildeDA ⬝ᵥ cgmThetaDU2 C‖ ^ 2 -
          2 * ‖C.hDA‖ * ‖star C.gTildeDA ⬝ᵥ cgmThetaDU2 C‖) /
        (4 * ((2 : ℝ) ^ P.γD - 1) * (N k : ℝ) ^ 2) +
      P.κA * ((2 : ℝ) ^ P.γD - 1) * ‖C.hAU‖ ^ 2 * P.σDSq /
        (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N k : ℝ) ^ 2) -
      P.κA * (‖C.g‖ ^ 2 + ‖star C.gTildeDU ⬝ᵥ cgmThetaDU2 C‖ ^ 2) / (N k : ℝ) ^ 2 := by
    dsimp only [U2_seq]
    have hg : C.g = R.g := rfl
    rw [hg]
    ring
  have hnonneg : 0 ≤ ‖C.hAU‖ ^ 2 * C.omegaD (cgmThetaDU2 C) *
      (tildeL2 P C (cgmThetaDU2 C) - L2 P C (cgmThetaDU2 C)) /
      (2 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N k : ℝ) ^ 2) := by
    linarith
  have hden_pos : 0 < 2 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N k : ℝ) ^ 2 := by
    have := two_rpow_γD_sub_one_pos P; have := two_rpow_γA_sub_one_pos P; have := P.σASq_pos
    positivity
  have hnum_nonneg : 0 ≤ ‖C.hAU‖ ^ 2 * C.omegaD (cgmThetaDU2 C) *
      (tildeL2 P C (cgmThetaDU2 C) - L2 P C (cgmThetaDU2 C)) := by
    have := (le_div_iff₀ hden_pos).mp hnonneg
    linarith
  have hAU_pos : 0 < ‖C.hAU‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhAU)
  have hprod_pos : 0 < ‖C.hAU‖ ^ 2 * C.omegaD (cgmThetaDU2 C) := mul_pos hAU_pos homD
  nlinarith

/-! ### Case 3 Asymptotic Limit and Eventual FD Dominance -/

/-- Case 3 FD-vs-HD comparison quantity $U_3(\tilde{\boldsymbol{\theta}}_{DU}^{**})$ along an
element-count sequence $N(k)$ (Section III-A.3, `manuscript.tex:482`). -/
noncomputable def U3_seq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case3RayleighProcess Ω μ) (N : ℕ → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  let C := R.channels (N k) ω
  let θDU := cgmThetaDU3 C
  P.κU * ((2 : ℝ) ^ P.γA - 1) * ‖C.hDA‖ ^ 2 / (4 * ((2 : ℝ) ^ P.γD - 1) * (N k : ℝ) ^ 2) +
    P.κA * ((2 : ℝ) ^ P.γD - 1) *
      (‖C.hAU‖ ^ 2 + ‖star C.fTildeAU ⬝ᵥ θDU‖ ^ 2 - 2 * ‖C.hAU‖ * ‖star C.fTildeAU ⬝ᵥ θDU‖) *
      P.σDSq / (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N k : ℝ) ^ 2) -
    P.κA * ‖star C.fTildeDU ⬝ᵥ θDU‖ ^ 2 / (N k : ℝ) ^ 2

/-- Asymptotic limit of $U_3(\tilde{\boldsymbol{\theta}}_{DU}^{**})$ in Case 3
(Section III-A.3, `manuscript.tex:482`). -/
noncomputable def case3Limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case3RayleighProcess Ω μ) : ℝ :=
  P.κA * ((2 : ℝ) ^ P.γD - 1) * P.σDSq * Real.pi ^ 2 * R.ϱfTildeIU ^ 2 * R.ϱfTildeAI ^ 2 /
    (64 * ((2 : ℝ) ^ P.γA - 1) * P.σASq)

theorem case3Limit_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case3RayleighProcess Ω μ) :
    case3Limit P R =
      P.κA * ((2 : ℝ) ^ P.γD - 1) * P.σDSq * Real.pi ^ 2 * R.ϱfTildeIU ^ 2 * R.ϱfTildeAI ^ 2 /
        (64 * ((2 : ℝ) ^ P.γA - 1) * P.σASq) := by rfl

/-- Strict positivity of the Case 3 asymptotic limit. -/
theorem case3Limit_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case3RayleighProcess Ω μ) :
    0 < case3Limit P R := by
  rw [case3Limit]
  have h1 := P.κA_pos
  have h2 := two_rpow_γD_sub_one_pos P
  have h3 := P.σDSq_pos
  have h4 := two_rpow_γA_sub_one_pos P
  have h5 := P.σASq_pos
  have h6 := R.ϱfTildeIU_pos
  have h7 := R.ϱfTildeAI_pos
  have h8 := Real.pi_pos
  positivity

private theorem cgm_case3_limits_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Case3RayleighProcess Ω μ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦
        ‖star (R.channels (N k) ω).fTildeAU ⬝ᵥ cgmThetaDU3 (R.channels (N k) ω)‖ / (N k : ℝ))
        atTop (𝓝 (Real.pi * R.ϱfTildeIU * R.ϱfTildeAI / 4)) ∧
      Tendsto (fun k ↦
        ‖star (R.channels (N k) ω).fTildeDU ⬝ᵥ cgmThetaDU3 (R.channels (N k) ω)‖ ^ 2 /
          (N k : ℝ) ^ 2)
        atTop (𝓝 0) := by
  have hind_f : iIndepFun (Sum.elim R.fTildeIU R.fTildeAI) μ :=
    (R.indepLinks.precomp (sumElim_emb_injective (by decide : (0 : Fin 3) ≠ 1))).congr
      fun s ↦ by cases s <;> rfl
  let Ff : Fin 3 × ℕ → Ω → Unit → ℂ := fun p ↦
    match p.1 with | 0 => R.fTildeIU p.2 | 1 => R.fTildeAI p.2 | 2 => R.fTildeDI p.2
  have hind_Ff : iIndepFun Ff μ := by
    let emb : Fin 3 × ℕ → Fin 3 × ℕ := fun p ↦ p
    exact R.indepLinks.congr fun ⟨i, n⟩ ↦ by fin_cases i <;> rfl
  have hfDU_int : ∫ ω, Ff (2, 0) ω () ∂μ = 0 :=
    integral_eval_rayleigh_eq_zero (R.hasLaw_fTildeDI 0)
  let βf : ℂ × ℂ → ℂ := fun p ↦ star p.1 * unitPhase (star p.1 * p.2)
  have hβf_meas : Measurable βf :=
    (continuous_star.measurable.comp measurable_fst).mul (measurable_unitPhase.comp
      ((continuous_star.measurable.comp measurable_fst).mul measurable_snd))
  have hfAU_ae := tendsto_avg_norm_mul_ae R.ϱfTildeIU_pos R.ϱfTildeAI_pos
    R.hasLaw_fTildeIU R.hasLaw_fTildeAI hind_f
  have hfDU_ae := tendsto_avg_zero_mean_triple_ae R.ϱfTildeIU_pos R.ϱfTildeDI_pos
    R.hasLaw_fTildeIU R.hasLaw_fTildeAI R.hasLaw_fTildeDI hind_Ff
    (fun z ↦ z) measurable_id (fun _ ↦ rfl) hfDU_int
    βf hβf_meas (fun p ↦ by simp [βf, norm_unitPhase])
  filter_upwards [hfAU_ae, hfDU_ae] with ω hfAU hfDU
  refine ⟨?_, ?_⟩
  · refine (hfAU.comp hN).congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [cgmThetaDU3_def, norm_star_dotProduct_phaseAlignVec]
    have hsum : (∑ i : Fin (N k), ‖(R.channels (N k) ω).fTildeAU i‖) =
        ∑ n ∈ Finset.range (N k), ‖R.fTildeIU n ω ()‖ * ‖R.fTildeAI n ω ()‖ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Case3Channels.fTildeAU_def, cascadedChannel_apply,
        R.channels_fTildeIU, R.channels_fTildeAI]
    rw [hsum]
  · have hcomp := (hfDU.comp hN).pow 2
    rw [zero_pow (by norm_num : 2 ≠ 0)] at hcomp
    refine hcomp.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply, βf]
    have hdot : ‖star (R.channels (N k) ω).fTildeDU ⬝ᵥ cgmThetaDU3 (R.channels (N k) ω)‖ =
        ‖∑ n ∈ Finset.range (N k), Ff (2, n) ω () *
          (star (Ff (0, n) ω ()) * unitPhase (star (Ff (0, n) ω ()) * Ff (1, n) ω ()))‖ := by
      have hfac : star (R.channels (N k) ω).fTildeDU ⬝ᵥ cgmThetaDU3 (R.channels (N k) ω) =
          unitPhase R.hAU * ∑ i : Fin (N k), Ff (2, i.1) ω () *
            (star (Ff (0, i.1) ω ()) * unitPhase (star (Ff (0, i.1) ω ()) * Ff (1, i.1) ω ())) := by
        simp only [dotProduct, Pi.star_apply, cgmThetaDU3_def, phaseAlignVec_def, Finset.mul_sum,
          Case3Channels.fTildeDU_def, Case3Channels.fTildeAU_def, cascadedChannel_apply, star_mul',
          star_star, unitPhase_def, Ff, R.channels_fTildeIU, R.channels_fTildeAI,
          R.channels_fTildeDI]
        have hhAU : (R.channels (N k) ω).hAU = R.hAU := rfl
        rw [hhAU]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hfac, norm_mul, norm_unitPhase, one_mul]
      congr 1
      exact Fin.sum_univ_eq_sum_range
        (fun n ↦ Ff (2, n) ω () *
          (star (Ff (0, n) ω ()) * unitPhase (star (Ff (0, n) ω ()) * Ff (1, n) ω ()))) (N k)
    rw [← hdot, div_pow]

/-- **Case 3 asymptotic limit (Section III-A.3, `manuscript.tex:482`).**
Along any sequence $N(k) \to \infty$, $U_3(\tilde{\boldsymbol{\theta}}_{DU}^{**})$ converges
almost surely to `case3Limit P R > 0`. -/
theorem case3_asymptotic_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case3RayleighProcess Ω μ) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) :
    (∀ᵐ ω ∂μ, Tendsto (fun k ↦ U3_seq P R N k ω) atTop (𝓝 (case3Limit P R))) ∧
      0 < case3Limit P R := by
  have h2D := (two_rpow_γD_sub_one_pos P).ne'
  have h2A := (two_rpow_γA_sub_one_pos P).ne'
  have hσA := P.σASq_pos.ne'
  refine ⟨?_, case3Limit_pos P R⟩
  filter_upwards [cgm_case3_limits_ae R hN] with ω ⟨hfAU, hfDU⟩
  have hU_quad : Tendsto (fun k ↦
      (‖R.hAU‖ ^ 2 +
        ‖star (R.channels (N k) ω).fTildeAU ⬝ᵥ cgmThetaDU3 (R.channels (N k) ω)‖ ^ 2 -
        2 * ‖R.hAU‖ *
          ‖star (R.channels (N k) ω).fTildeAU ⬝ᵥ cgmThetaDU3 (R.channels (N k) ω)‖) /
        (N k : ℝ) ^ 2)
      atTop (𝓝 ((Real.pi * R.ϱfTildeIU * R.ϱfTildeAI / 4) ^ 2)) := by
    have hcomb := ((tendsto_const_div_nat_sq (‖R.hAU‖ ^ 2) hN).add (hfAU.pow 2)).sub
      ((tendsto_const_div_nat (2 * ‖R.hAU‖) hN).mul hfAU)
    simp only [zero_add, zero_mul, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    have hNk : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hNk]
  have h1 := tendsto_const_div_nat_sq
    (P.κU * ((2 : ℝ) ^ P.γA - 1) * ‖R.hDA‖ ^ 2 / (4 * ((2 : ℝ) ^ P.γD - 1))) hN
  have h2 := (tendsto_const_nhds (x := P.κA * ((2 : ℝ) ^ P.γD - 1) * P.σDSq /
      (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq))).mul hU_quad
  have h3 := (tendsto_const_nhds (x := P.κA)).mul hfDU
  have htot := (h1.add h2).sub h3
  have hlim_eq : 0 + P.κA * ((2 : ℝ) ^ P.γD - 1) * P.σDSq /
      (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq) *
      (Real.pi * R.ϱfTildeIU * R.ϱfTildeAI / 4) ^ 2 - P.κA * 0 = case3Limit P R := by
    rw [case3Limit]
    field_simp [h2A, hσA]
    ring
  rw [hlim_eq] at htot
  refine htot.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with k hk
  have hNk : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  dsimp only [U3_seq]
  have hhAU : (R.channels (N k) ω).hAU = R.hAU := rfl
  have hhDA : (R.channels (N k) ω).hDA = R.hDA := rfl
  rw [hhAU, hhDA]
  field_simp [hNk, h2D, h2A, hσA]

private theorem tildeL3_sub_L3_cgm_ge {N : ℕ} (P : SystemParams) (C : Case3Channels N)
    (hN : 0 < N) (hhDA : C.hDA ≠ 0) (hxiU : 0 < C.xiU (cgmThetaDU3 C)) :
    let θDU := cgmThetaDU3 C
    P.κU * ((2 : ℝ) ^ P.γA - 1) * ‖C.hDA‖ ^ 2 / (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
      P.κA * ((2 : ℝ) ^ P.γD - 1) *
        (‖C.hAU‖ ^ 2 + ‖star C.fTildeAU ⬝ᵥ θDU‖ ^ 2 -
          2 * ‖C.hAU‖ * ‖star C.fTildeAU ⬝ᵥ θDU‖) * P.σDSq /
        (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
      P.κA * (‖C.g‖ ^ 2 + ‖star C.fTildeDU ⬝ᵥ θDU‖ ^ 2) / (N : ℝ) ^ 2 ≤
      ‖C.hDA‖ ^ 2 * C.xiU θDU * (tildeL3 P C θDU - L3 P C θDU) /
        (2 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N : ℝ) ^ 2) := by
  intro θDU
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hDA_pos : 0 < ‖C.hDA‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhDA)
  have hxiU' : C.xiU θDU ≠ 0 := hxiU.ne'
  have h2A := two_rpow_γA_sub_one_pos P
  have h2D := two_rpow_γD_sub_one_pos P
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have hκA := P.κA_pos
  have hDU : C.xiDU θDU ≤ 2 * (‖C.g‖ ^ 2 + ‖star C.fTildeDU ⬝ᵥ θDU‖ ^ 2) := by
    rw [Case3Channels.xiDU_def]
    have htri : ‖C.g + star C.fTildeDU ⬝ᵥ θDU‖ ≤ ‖C.g‖ + ‖star C.fTildeDU ⬝ᵥ θDU‖ :=
      norm_add_le _ _
    have hsq1 : ‖C.g + star C.fTildeDU ⬝ᵥ θDU‖ ^ 2 ≤
        (‖C.g‖ + ‖star C.fTildeDU ⬝ᵥ θDU‖) ^ 2 := by
      nlinarith [norm_nonneg (C.g + star C.fTildeDU ⬝ᵥ θDU)]
    have hsq2 : (‖C.g‖ + ‖star C.fTildeDU ⬝ᵥ θDU‖) ^ 2 ≤
        2 * (‖C.g‖ ^ 2 + ‖star C.fTildeDU ⬝ᵥ θDU‖ ^ 2) := by
      nlinarith [sq_nonneg (‖C.g‖ - ‖star C.fTildeDU ⬝ᵥ θDU‖)]
    exact hsq1.trans hsq2
  have hlbU : ‖C.hAU‖ ^ 2 + ‖star C.fTildeAU ⬝ᵥ θDU‖ ^ 2 -
      2 * ‖C.hAU‖ * ‖star C.fTildeAU ⬝ᵥ θDU‖ ≤ C.xiU θDU := by
    rw [Case3Channels.xiU_def]
    exact sub_norm_sq_le_norm_add_sq C.hAU (star C.fTildeAU ⬝ᵥ θDU)
  have hdiff : ‖C.hDA‖ ^ 2 * C.xiU θDU * (tildeL3 P C θDU - L3 P C θDU) /
        (2 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N : ℝ) ^ 2) =
      P.κU * ((2 : ℝ) ^ P.γA - 1) * ‖C.hDA‖ ^ 2 / (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
        P.κA * ((2 : ℝ) ^ P.γD - 1) * C.xiU θDU * P.σDSq /
          (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
        P.κA * C.xiDU θDU / (2 * (N : ℝ) ^ 2) := by
    rw [tildeL3_def, L3_def, rpow_two_mul_sub_one P.γA, rpow_two_mul_sub_one P.γD,
      γBar1_def, γBar2_def, γBar3_def]
    field_simp [hDA_pos.ne', hxiU', h2A.ne', h2D.ne', hσA.ne', hN_pos.ne']
    ring
  rw [hdiff]
  have ht2 : P.κA * ((2 : ℝ) ^ P.γD - 1) *
        (‖C.hAU‖ ^ 2 + ‖star C.fTildeAU ⬝ᵥ θDU‖ ^ 2 -
          2 * ‖C.hAU‖ * ‖star C.fTildeAU ⬝ᵥ θDU‖) * P.σDSq /
        (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) ≤
      P.κA * ((2 : ℝ) ^ P.γD - 1) * C.xiU θDU * P.σDSq /
        (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) := by
    gcongr
  have ht3 : P.κA * C.xiDU θDU / (2 * (N : ℝ) ^ 2) ≤
      P.κA * (‖C.g‖ ^ 2 + ‖star C.fTildeDU ⬝ᵥ θDU‖ ^ 2) / (N : ℝ) ^ 2 := by
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDU hκA.le)
      (by positivity : 0 ≤ 2 * (N : ℝ) ^ 2)
    convert this using 1
    field_simp [hN_pos.ne']
  linarith

/-- **Case 3 eventual FD superiority over HD (Section III-A.3, `manuscript.tex:482`).**
When the direct AP-to-DL link $h_{DA} \neq 0$, almost surely for all sufficiently large $k$, the
Case 3 CGM channel gain $\xi_U(\tilde{\boldsymbol{\theta}}_{DU}^{**}) > 0$ and the Case 3 FD
power objective at $\tilde{\boldsymbol{\theta}}_{DU}^{**}$ is at most the optimal HD Case 3
power objective regardless of $g$. -/
theorem case3_eventually_fd_le_hd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case3RayleighProcess Ω μ) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hhDA : R.hDA ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
      let C := R.channels (N k) ω
      0 < C.xiU (cgmThetaDU3 C) ∧
        L3 P C (cgmThetaDU3 C) ≤ tildeL3 P C (cgmThetaDU3 C) := by
  have hlim := (case3_asymptotic_limit P R hN).1
  have hpos := case3Limit_pos P R
  have hg_zero := tendsto_const_div_nat_sq (P.κA * ‖R.g‖ ^ 2) hN
  filter_upwards [hlim, cgm_case3_limits_ae R hN] with ω hU3 ⟨hfAU, _⟩
  have hU3_gt : ∀ᶠ k in atTop, case3Limit P R / 2 ≤ U3_seq P R N k ω :=
    hU3.eventually (Ici_mem_nhds (by linarith))
  have hg_lt : ∀ᶠ k in atTop, P.κA * ‖R.g‖ ^ 2 / (N k : ℝ) ^ 2 ≤ case3Limit P R / 2 :=
    hg_zero.eventually (Iic_mem_nhds (by linarith))
  have hf_pos : ∀ᶠ k in atTop,
      0 < ‖star (R.channels (N k) ω).fTildeAU ⬝ᵥ cgmThetaDU3 (R.channels (N k) ω)‖ / (N k : ℝ) := by
    have hfp : 0 < Real.pi * R.ϱfTildeIU * R.ϱfTildeAI / 4 := by
      have := R.ϱfTildeIU_pos; have := R.ϱfTildeAI_pos; have := Real.pi_pos; positivity
    exact hfAU.eventually (Ioi_mem_nhds hfp)
  filter_upwards [hN.eventually_gt_atTop 0, hU3_gt, hg_lt, hf_pos] with k hk hU3k hgk hfk
  let C := R.channels (N k) ω
  have hNk_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr hk
  have hxiU : 0 < C.xiU (cgmThetaDU3 C) := by
    rw [Case3Channels.xiU_def, cgmThetaDU3_def, norm_sq_add_star_dotProduct_phaseAlignVec]
    have hsum_pos : 0 < ∑ i : Fin (N k), ‖C.fTildeAU i‖ := by
      rw [← norm_star_dotProduct_phaseAlignVec C.hAU C.fTildeAU]
      exact (div_pos_iff_of_pos_right hNk_pos).mp hfk
    have : 0 < ‖C.hAU‖ + ∑ i : Fin (N k), ‖C.fTildeAU i‖ :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) hsum_pos
    positivity
  refine ⟨hxiU, ?_⟩
  have hmain := tildeL3_sub_L3_cgm_ge P C hk hhDA hxiU
  have hlhs : U3_seq P R N k ω - P.κA * ‖R.g‖ ^ 2 / (N k : ℝ) ^ 2 =
      P.κU * ((2 : ℝ) ^ P.γA - 1) * ‖C.hDA‖ ^ 2 / (4 * ((2 : ℝ) ^ P.γD - 1) * (N k : ℝ) ^ 2) +
      P.κA * ((2 : ℝ) ^ P.γD - 1) *
        (‖C.hAU‖ ^ 2 + ‖star C.fTildeAU ⬝ᵥ cgmThetaDU3 C‖ ^ 2 -
          2 * ‖C.hAU‖ * ‖star C.fTildeAU ⬝ᵥ cgmThetaDU3 C‖) * P.σDSq /
        (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N k : ℝ) ^ 2) -
      P.κA * (‖C.g‖ ^ 2 + ‖star C.fTildeDU ⬝ᵥ cgmThetaDU3 C‖ ^ 2) / (N k : ℝ) ^ 2 := by
    dsimp only [U3_seq]
    have hg : C.g = R.g := rfl
    rw [hg]
    ring
  have hnonneg : 0 ≤ ‖C.hDA‖ ^ 2 * C.xiU (cgmThetaDU3 C) *
      (tildeL3 P C (cgmThetaDU3 C) - L3 P C (cgmThetaDU3 C)) /
      (2 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N k : ℝ) ^ 2) := by
    linarith
  have hden_pos : 0 < 2 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N k : ℝ) ^ 2 := by
    have := two_rpow_γD_sub_one_pos P; have := two_rpow_γA_sub_one_pos P; have := P.σASq_pos
    positivity
  have hnum_nonneg : 0 ≤ ‖C.hDA‖ ^ 2 * C.xiU (cgmThetaDU3 C) *
      (tildeL3 P C (cgmThetaDU3 C) - L3 P C (cgmThetaDU3 C)) := by
    have := (le_div_iff₀ hden_pos).mp hnonneg
    linarith
  have hDA_pos : 0 < ‖C.hDA‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhDA)
  have hprod_pos : 0 < ‖C.hDA‖ ^ 2 * C.xiU (cgmThetaDU3 C) := mul_pos hDA_pos hxiU
  nlinarith

/-! ### Theorem 3: Case 1 Quadratic Power Decay and Distributed-vs-Centralized Dominance -/

/-- Upper bound $\tilde{U}(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**})$ on the Case 1
FD minimum power objective from Appendix C Eq. (52). -/
noncomputable def tildeU1_seq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : RayleighChannelProcess Ω μ) (N₁ N₂ : ℕ → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  let C := R.channels (N₁ k) (N₂ k) ω
  let θU := cgmThetaU C
  let θD := cgmThetaD C
  let dU := ‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ θU‖ ^ 2 - 2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ θU‖
  let dD := ‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ θD‖ ^ 2 - 2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ θD‖
  3 * γBar1 P * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ θU‖ ^ 2 + ‖star C.gDU ⬝ᵥ θD‖ ^ 2) / (dU * dD) +
    γBar2 P / dD + γBar3 P / dU

private theorem L1_cgm_le_tildeU1 {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂)
    (hdU : 0 < ‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ^ 2 -
      2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ cgmThetaU C‖)
    (hdD : 0 < ‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ^ 2 -
      2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ cgmThetaD C‖) :
    let θU := cgmThetaU C
    let θD := cgmThetaD C
    let dU := ‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ θU‖ ^ 2 - 2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ θU‖
    let dD := ‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ θD‖ ^ 2 - 2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ θD‖
    0 < C.lambdaU θU ∧ 0 < C.lambdaD θD ∧
      L1 P C θU θD ≤
        3 * γBar1 P * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ θU‖ ^ 2 + ‖star C.gDU ⬝ᵥ θD‖ ^ 2) / (dU * dD) +
          γBar2 P / dD + γBar3 P / dU := by
  intro θU θD dU dD
  have hlbU : dU ≤ C.lambdaU θU := by
    rw [Case1Channels.lambdaU_def]
    exact sub_norm_sq_le_norm_add_sq C.hAU (star C.fAU ⬝ᵥ θU)
  have hlbD : dD ≤ C.lambdaD θD := by
    rw [Case1Channels.lambdaD_def]
    exact sub_norm_sq_le_norm_add_sq C.hDA (star C.gDA ⬝ᵥ θD)
  have hlamU : 0 < C.lambdaU θU := hdU.trans_le hlbU
  have hlamD : 0 < C.lambdaD θD := hdD.trans_le hlbD
  have hDU : C.lambdaDU θU θD ≤
      3 * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ θU‖ ^ 2 + ‖star C.gDU ⬝ᵥ θD‖ ^ 2) := by
    rw [Case1Channels.lambdaDU_def]
    have htri : ‖C.g + star C.fDU ⬝ᵥ θU + star C.gDU ⬝ᵥ θD‖ ≤
        ‖C.g‖ + ‖star C.fDU ⬝ᵥ θU‖ + ‖star C.gDU ⬝ᵥ θD‖ := by
      linarith [norm_add_le (C.g + star C.fDU ⬝ᵥ θU) (star C.gDU ⬝ᵥ θD),
        norm_add_le C.g (star C.fDU ⬝ᵥ θU)]
    have hsq1 : ‖C.g + star C.fDU ⬝ᵥ θU + star C.gDU ⬝ᵥ θD‖ ^ 2 ≤
        (‖C.g‖ + ‖star C.fDU ⬝ᵥ θU‖ + ‖star C.gDU ⬝ᵥ θD‖) ^ 2 := by
      nlinarith [norm_nonneg (C.g + star C.fDU ⬝ᵥ θU + star C.gDU ⬝ᵥ θD)]
    have hsq2 : (‖C.g‖ + ‖star C.fDU ⬝ᵥ θU‖ + ‖star C.gDU ⬝ᵥ θD‖) ^ 2 ≤
        3 * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ θU‖ ^ 2 + ‖star C.gDU ⬝ᵥ θD‖ ^ 2) := by
      nlinarith [sq_nonneg (‖C.g‖ - ‖star C.fDU ⬝ᵥ θU‖),
        sq_nonneg (‖star C.fDU ⬝ᵥ θU‖ - ‖star C.gDU ⬝ᵥ θD‖),
        sq_nonneg (‖star C.gDU ⬝ᵥ θD‖ - ‖C.g‖)]
    exact hsq1.trans hsq2
  refine ⟨hlamU, hlamD, ?_⟩
  rw [L1_def]
  have hγ1 := (γBar1_pos P).le
  have hγ2 := (γBar2_pos P).le
  have hγ3 := (γBar3_pos P).le
  have hprod : dU * dD ≤ C.lambdaD θD * C.lambdaU θU := by
    have := mul_le_mul hlbD hlbU hdU.le hlamD.le
    linarith
  have ht1 : γBar1 P * C.lambdaDU θU θD / (C.lambdaD θD * C.lambdaU θU) ≤
      3 * γBar1 P * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ θU‖ ^ 2 + ‖star C.gDU ⬝ᵥ θD‖ ^ 2) / (dU * dD) := by
    calc
      γBar1 P * C.lambdaDU θU θD / (C.lambdaD θD * C.lambdaU θU)
        ≤ γBar1 P * C.lambdaDU θU θD / (dU * dD) :=
            div_le_div_of_nonneg_left (mul_nonneg hγ1 (C.lambdaDU_nonneg _ _))
              (mul_pos hdU hdD) hprod
      _ ≤ 3 * γBar1 P * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ θU‖ ^ 2 + ‖star C.gDU ⬝ᵥ θD‖ ^ 2) /
            (dU * dD) := by
          refine div_le_div_of_nonneg_right ?_ (mul_pos hdU hdD).le
          nlinarith
  have ht2 : γBar2 P / C.lambdaD θD ≤ γBar2 P / dD :=
    div_le_div_of_nonneg_left hγ2 hdD hlbD
  have ht3 : γBar3 P / C.lambdaU θU ≤ γBar3 P / dU :=
    div_le_div_of_nonneg_left hγ3 hdU hlbU
  linarith

/-- **Theorem 3 quadratic decay (`\label{Theorem_3}`, Appendix C `\label{appendixBB}`).**
Along any element-split sequence $(N_1(k), N_2(k))$ with $N(k) = N_1(k) + N_2(k) \to \infty$ and
$N_1(k) / N(k) \to \rho \in (0, 1)$, let
$\varpi_g = \pi \varrho_{g_{IA}} \varrho_{g_{DI}} (1-\rho)$ and
$\varpi_f = \pi \varrho_{f_{IU}} \varrho_{f_{AI}} \rho$. Almost surely:
1. $N(k)^2\,\tilde{U}(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**}) \to
   \frac{16\bar{\gamma}_2}{\varpi_g^2} + \frac{16\bar{\gamma}_3}{\varpi_f^2} > 0$,
2. $\tilde{U}(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**}) \to 0$, and
3. eventually $L_1(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**}) \le
   \tilde{U}(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**})$ with positive
   channel gains. -/
theorem theorem3_quadratic_decay {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : RayleighChannelProcess Ω μ) {N₁ N₂ : ℕ → ℕ} {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hN : Tendsto (fun k ↦ N₁ k + N₂ k) atTop atTop)
    (hN₁ : Tendsto (fun k ↦ (N₁ k : ℝ) / ((N₁ k + N₂ k : ℕ) : ℝ))
      atTop (𝓝 ρ)) :
    let ϖg := Real.pi * R.ϱgIA * R.ϱgDI * (1 - ρ)
    let ϖf := Real.pi * R.ϱfIU * R.ϱfAI * ρ
    0 < 16 * γBar2 P / ϖg ^ 2 + 16 * γBar3 P / ϖf ^ 2 ∧
      ∀ᵐ ω ∂μ,
        Tendsto (fun k ↦ ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2 * tildeU1_seq P R N₁ N₂ k ω)
          atTop (𝓝 (16 * γBar2 P / ϖg ^ 2 + 16 * γBar3 P / ϖf ^ 2)) ∧
        Tendsto (fun k ↦ tildeU1_seq P R N₁ N₂ k ω) atTop (𝓝 0) ∧
        ∀ᶠ k in atTop,
          let C := R.channels (N₁ k) (N₂ k) ω
          0 < C.lambdaU (cgmThetaU C) ∧ 0 < C.lambdaD (cgmThetaD C) ∧
            L1 P C (cgmThetaU C) (cgmThetaD C) ≤ tildeU1_seq P R N₁ N₂ k ω := by
  intro ϖg ϖf
  have hϖg_pos : 0 < ϖg := by
    have := R.ϱgIA_pos; have := R.ϱgDI_pos; have := Real.pi_pos
    have : 0 < 1 - ρ := by linarith
    positivity
  have hϖf_pos : 0 < ϖf := by
    have := R.ϱfIU_pos; have := R.ϱfAI_pos; have := Real.pi_pos; positivity
  have hlim_pos : 0 < 16 * γBar2 P / ϖg ^ 2 + 16 * γBar3 P / ϖf ^ 2 := by
    have := γBar2_pos P; have := γBar3_pos P; positivity
  refine ⟨hlim_pos, ?_⟩
  filter_upwards [cgm_case1_limits_ae R hρ₀ hρ₁ hN hN₁] with ω ⟨hfAU, hgDA, hfDU, hgDU⟩
  let dU : ℕ → ℝ := fun k ↦
    let C := R.channels (N₁ k) (N₂ k) ω
    ‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ^ 2 - 2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ cgmThetaU C‖
  let dD : ℕ → ℝ := fun k ↦
    let C := R.channels (N₁ k) (N₂ k) ω
    ‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ^ 2 - 2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ cgmThetaD C‖
  have hdD_lim : Tendsto (fun k ↦ dD k / ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2) atTop (𝓝 (ϖg ^ 2 / 16)) := by
    have hcomb := ((tendsto_const_div_nat_sq (‖R.hDA‖ ^ 2) hN).add (hgDA.pow 2)).sub
      ((tendsto_const_div_nat (2 * ‖R.hDA‖) hN).mul hgDA)
    have heq : 0 + (Real.pi * R.ϱgIA * R.ϱgDI * (1 - ρ) / 4) ^ 2 - 0 *
        (Real.pi * R.ϱgIA * R.ϱgDI * (1 - ρ) / 4) = ϖg ^ 2 / 16 := by
      dsimp only [ϖg]; ring
    rw [heq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    have hNk : ((N₁ k + N₂ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    dsimp only [dD]
    have hhDA : (R.channels (N₁ k) (N₂ k) ω).hDA = R.hDA := rfl
    rw [hhDA]
    field_simp [hNk]
  have hdU_lim : Tendsto (fun k ↦ dU k / ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2) atTop (𝓝 (ϖf ^ 2 / 16)) := by
    have hcomb := ((tendsto_const_div_nat_sq (‖R.hAU‖ ^ 2) hN).add (hfAU.pow 2)).sub
      ((tendsto_const_div_nat (2 * ‖R.hAU‖) hN).mul hfAU)
    have heq : 0 + (Real.pi * R.ϱfIU * R.ϱfAI * ρ / 4) ^ 2 - 0 *
        (Real.pi * R.ϱfIU * R.ϱfAI * ρ / 4) = ϖf ^ 2 / 16 := by
      dsimp only [ϖf]; ring
    rw [heq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    have hNk : ((N₁ k + N₂ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    dsimp only [dU]
    have hhAU : (R.channels (N₁ k) (N₂ k) ω).hAU = R.hAU := rfl
    rw [hhAU]
    field_simp [hNk]
  have hnum_lim : Tendsto (fun k ↦
      3 * γBar1 P *
        (‖R.g‖ ^ 2 / ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2 +
          ‖star (R.channels (N₁ k) (N₂ k) ω).fDU ⬝ᵥ
            cgmThetaU (R.channels (N₁ k) (N₂ k) ω)‖ ^ 2 / ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2 +
          ‖star (R.channels (N₁ k) (N₂ k) ω).gDU ⬝ᵥ
            cgmThetaD (R.channels (N₁ k) (N₂ k) ω)‖ ^ 2 / ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 3 * γBar1 P)).mul
      (((tendsto_const_div_nat_sq (‖R.g‖ ^ 2) hN).add hfDU).add hgDU)
  have hden_ne : (ϖf ^ 2 / 16) * (ϖg ^ 2 / 16) ≠ 0 := by positivity
  have hscaled : Tendsto (fun k ↦ ((N₁ k + N₂ k : ℕ) : ℝ) ^ 2 * tildeU1_seq P R N₁ N₂ k ω)
      atTop (𝓝 (16 * γBar2 P / ϖg ^ 2 + 16 * γBar3 P / ϖf ^ 2)) := by
    have ht1 := hnum_lim.div (hdU_lim.mul hdD_lim) hden_ne
    have ht2 := (tendsto_const_nhds (x := γBar2 P)).div hdD_lim (by positivity : ϖg ^ 2 / 16 ≠ 0)
    have ht3 := (tendsto_const_nhds (x := γBar3 P)).div hdU_lim (by positivity : ϖf ^ 2 / 16 ≠ 0)
    have htot := (ht1.add ht2).add ht3
    have heq : 0 / ((ϖf ^ 2 / 16) * (ϖg ^ 2 / 16)) + γBar2 P / (ϖg ^ 2 / 16) +
        γBar3 P / (ϖf ^ 2 / 16) = 16 * γBar2 P / ϖg ^ 2 + 16 * γBar3 P / ϖf ^ 2 := by
      field_simp [hϖg_pos.ne', hϖf_pos.ne']
      ring
    rw [heq] at htot
    refine htot.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0,
      hdU_lim.eventually (Ioi_mem_nhds (by positivity : 0 < ϖf ^ 2 / 16)),
      hdD_lim.eventually (Ioi_mem_nhds (by positivity : 0 < ϖg ^ 2 / 16))] with k hk hdUk hdDk
    have hNk_pos : (0 : ℝ) < ((N₁ k + N₂ k : ℕ) : ℝ) := Nat.cast_pos.mpr hk
    have hdU_pos : 0 < dU k := (div_pos_iff_of_pos_right (pow_pos hNk_pos 2)).mp hdUk
    have hdD_pos : 0 < dD k := (div_pos_iff_of_pos_right (pow_pos hNk_pos 2)).mp hdDk
    dsimp only [tildeU1_seq, dU, dD] at hdU_pos hdD_pos ⊢
    simp only [Pi.div_apply] at hdU_pos hdD_pos ⊢
    have hg : (R.channels (N₁ k) (N₂ k) ω).g = R.g := rfl
    rw [hg]
    field_simp [hNk_pos.ne', hdU_pos.ne', hdD_pos.ne']
  have hzero : Tendsto (fun k ↦ tildeU1_seq P R N₁ N₂ k ω) atTop (𝓝 0) := by
    have hprod := (tendsto_const_div_nat_sq 1 hN).mul hscaled
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    have hNk : ((N₁ k + N₂ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hNk]
  have hev : ∀ᶠ k in atTop,
      let C := R.channels (N₁ k) (N₂ k) ω
      0 < C.lambdaU (cgmThetaU C) ∧ 0 < C.lambdaD (cgmThetaD C) ∧
        L1 P C (cgmThetaU C) (cgmThetaD C) ≤ tildeU1_seq P R N₁ N₂ k ω := by
    filter_upwards [hN.eventually_gt_atTop 0,
      hdU_lim.eventually (Ioi_mem_nhds (by positivity : 0 < ϖf ^ 2 / 16)),
      hdD_lim.eventually (Ioi_mem_nhds (by positivity : 0 < ϖg ^ 2 / 16))] with k hk hdUk hdDk
    have hNk_pos : (0 : ℝ) < ((N₁ k + N₂ k : ℕ) : ℝ) := Nat.cast_pos.mpr hk
    have hdU_pos : 0 < dU k := (div_pos_iff_of_pos_right (pow_pos hNk_pos 2)).mp hdUk
    have hdD_pos : 0 < dD k := (div_pos_iff_of_pos_right (pow_pos hNk_pos 2)).mp hdDk
    exact L1_cgm_le_tildeU1 P (R.channels (N₁ k) (N₂ k) ω) hdU_pos hdD_pos
  exact ⟨hscaled, hzero, hev⟩

/-- **Eventual strict superiority of distributed IRS deployment over centralized deployments
(Section III-B, Eqs. (24)–(25) and Theorem 3).**
When both direct links $h_{AU} \neq 0$ and $h_{DA} \neq 0$ are nonvanishing, almost surely for all
sufficiently large $k$, the Case 1 FD power objective at
$(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**})$ is strictly smaller than BOTH the Case 2
FD power objective $L_2(\boldsymbol{\theta}_{DU})$ and the Case 3 FD power objective
$L_3(\tilde{\boldsymbol{\theta}}_{DU})$ for EVERY Case 2 realization $C_2$ sharing $h_{AU}$, EVERY
Case 3 realization $C_3$ sharing $h_{DA}$, and ALL passive beamforming vectors with positive
effective channel gains. -/
theorem distributed_outperforms_centralized_eventually {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (P : SystemParams) (R : RayleighChannelProcess Ω μ) {N₁ N₂ : ℕ → ℕ} {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hN : Tendsto (fun k ↦ N₁ k + N₂ k) atTop atTop)
    (hN₁ : Tendsto (fun k ↦ (N₁ k : ℝ) / ((N₁ k + N₂ k : ℕ) : ℝ)) atTop (𝓝 ρ))
    (hhAU : R.hAU ≠ 0) (hhDA : R.hDA ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
      let C₁ := R.channels (N₁ k) (N₂ k) ω
      0 < C₁.lambdaU (cgmThetaU C₁) ∧ 0 < C₁.lambdaD (cgmThetaD C₁) ∧
        (∀ {M₂ : ℕ} (C₂ : Case2Channels M₂) (θDU : Fin M₂ → ℂ),
          C₂.hAU = R.hAU → 0 < C₂.omegaD θDU →
            L1 P C₁ (cgmThetaU C₁) (cgmThetaD C₁) < L2 P C₂ θDU) ∧
        (∀ {M₃ : ℕ} (C₃ : Case3Channels M₃) (θDU' : Fin M₃ → ℂ),
          C₃.hDA = R.hDA → 0 < C₃.xiU θDU' →
            L1 P C₁ (cgmThetaU C₁) (cgmThetaD C₁) < L3 P C₃ θDU') := by
  have hAU_sq : 0 < ‖R.hAU‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhAU)
  have hDA_sq : 0 < ‖R.hDA‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhDA)
  let B := min (γBar3 P / ‖R.hAU‖ ^ 2) (γBar2 P / ‖R.hDA‖ ^ 2)
  have hB_pos : 0 < B := lt_min (div_pos (γBar3_pos P) hAU_sq) (div_pos (γBar2_pos P) hDA_sq)
  filter_upwards [(theorem3_quadratic_decay P R hρ₀ hρ₁ hN hN₁).2] with ω ⟨_, hzero, hev⟩
  filter_upwards [hzero.eventually (Iio_mem_nhds hB_pos), hev] with k hlt ⟨hlamU, hlamD, hle⟩
  refine ⟨hlamU, hlamD, ?_, ?_⟩
  · intro M₂ C₂ θDU hhAU₂ homD
    have hlb2 : γBar3 P / ‖R.hAU‖ ^ 2 < L2 P C₂ θDU := by
      rw [L2_def, hhAU₂]
      have ht1 : 0 ≤ γBar1 P * C₂.omegaDU θDU / (‖R.hAU‖ ^ 2 * C₂.omegaD θDU) :=
        div_nonneg (mul_nonneg (γBar1_pos P).le (C₂.omegaDU_nonneg θDU))
          (mul_pos hAU_sq homD).le
      have ht2 : 0 < γBar2 P / C₂.omegaD θDU := div_pos (γBar2_pos P) homD
      linarith
    exact (hle.trans_lt (hlt.trans_le (min_le_left _ _))).trans hlb2
  · intro M₃ C₃ θDU' hhDA₃ hxiU
    have hlb3 : γBar2 P / ‖R.hDA‖ ^ 2 < L3 P C₃ θDU' := by
      rw [L3_def, hhDA₃]
      have ht1 : 0 ≤ γBar1 P * C₃.xiDU θDU' / (‖R.hDA‖ ^ 2 * C₃.xiU θDU') :=
        div_nonneg (mul_nonneg (γBar1_pos P).le (C₃.xiDU_nonneg θDU'))
          (mul_pos hDA_sq hxiU).le
      have ht2 : 0 < γBar3 P / C₃.xiU θDU' := div_pos (γBar3_pos P) hxiU
      linarith
    exact (hle.trans_lt (hlt.trans_le (min_le_right _ _))).trans hlb3

end Papers.arxiv_2012_07218
