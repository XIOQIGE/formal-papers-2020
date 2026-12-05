module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2001_01098.BallSobolev

import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Morrey Embedding and Maximal $L^2$ Expectation Bounds on $\mathbb{C}^2$ Balls

This module proves the deterministic Morrey supremum inequality on the Euclidean ball
$B_h(0) \subset \mathbb{C}^2 \cong \mathbb{R} \times \mathbb{R}^3$ for $p > 2$ and combines it with
Fubini--Tonelli and Hölder's inequality at $p = 3$ to deduce the $O(t)$ maximal $L^2$ expectation
estimate for the running-maximum Frobenius functional (`arXiv:2001.01098v5`).

## Main declarations

- `Papers.arxiv_2001_01098.morreyBallConst`,
  `Papers.arxiv_2001_01098.morreyBallConst_pos`,
  `Papers.arxiv_2001_01098.bddAbove_runningMaxFrob_image_ball`,
  `Papers.arxiv_2001_01098.sSup_runningMaxFrob_ball_le_w1p`,
  `Papers.arxiv_2001_01098.sSup_runningMaxFrob_ball_rpow_le_setIntegral`: Morrey's embedding
  constant $c_0(p, h) > 0$ on $B_h(0)$ for $p > 2$, supremum bound against `runningMaxFrobW1p`,
  and combined $2p$-power Morrey--Sobolev integral inequality.
- `Papers.arxiv_2001_01098.ballExpectationConst`,
  `Papers.arxiv_2001_01098.ballExpectationConst_pos`,
  `Papers.arxiv_2001_01098.measurable_sSup_runningMaxFrob_ball`,
  `Papers.arxiv_2001_01098.integrable_sq_sSup_runningMaxFrob_ball`,
  `Papers.arxiv_2001_01098.integral_sq_sSup_runningMaxFrob_ball_le`: measurability, Bochner
  integrability, and maximal $L^2$ expectation estimate
  $\mathbb{E}[\sup_{B_h(0)} f_t^2] \le C(h, K_1, K_2)\, t$ at $p = 3$.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`), proof of
  `\label{th:convergence}` Part (iii) (`\label{eq:sobolev}`, `\label{ae5}`,
  `\label{eq:estimate_L2p}`, lines 1934–2015).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix.Norms.L2Operator

/-! ### 1. Morrey's Inequality on $B_h(0) \subset \mathbb{C}^2$ -/

private lemma one_le_two_mul_of_two_lt {p : ℝ≥0} (hp : 2 < p) :
    (1 : ℝ≥0∞) ≤ ((2 * p : ℝ≥0) : ℝ≥0∞) := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ≥0) ≤ 2 * p := by exact_mod_cast (by linarith : (1 : ℝ) ≤ 2 * (p : ℝ))
  exact_mod_cast hp1

private lemma exists_morrey_ball_operator {p : ℝ≥0} {h : ℝ}
    [Fact (1 ≤ ((2 * p : ℝ≥0) : ℝ≥0∞))] (hh : 0 < h) (hp : 2 < p) :
    ∃ T : TauCeti.W1p volume (real4BallOpens h) ((2 * p : ℝ≥0) : ℝ≥0∞) →L[ℝ]
        TauCeti.HolderSpace
          (1 - Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) / (2 * p))
          (closure (real4BallOpens h : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))))) ℝ,
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ real4BallOpens h,
        T u ⟨x, subset_closure hx⟩ = TauCeti.W1p.value u x := by
  have hfin : (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) : ℝ≥0) < 2 * p := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 3))).finrank_eq,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    have hpR : (2 : ℝ) < p := by exact_mod_cast hp
    exact_mod_cast (by linarith : (4 : ℝ) < 2 * (p : ℝ))
  exact TauCeti.W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith
    (L := 1) hfin (TauCeti.isLipschitzDomainWith_ball 0 hh one_pos) Metric.isBounded_ball

/-- Positive Morrey embedding constant $c_0(p, h) > 0$ on $B_h(0) \subset \mathbb{C}^2$,
depending solely on $(p, h)$. -/
def morreyBallConst (p : ℝ≥0) (h : ℝ) : ℝ := by
  classical
  exact if hc : 0 < h ∧ 2 < p then
    have : Fact (1 ≤ ((2 * p : ℝ≥0) : ℝ≥0∞)) := ⟨one_le_two_mul_of_two_lt hc.2⟩
    max 1 ‖(exists_morrey_ball_operator hc.1 hc.2).choose‖
  else 1

/-- `morreyBallConst p h` is strictly positive for all `p` and `h`. -/
theorem morreyBallConst_pos (p : ℝ≥0) (h : ℝ) : 0 < morreyBallConst p h := by
  rw [morreyBallConst]
  split_ifs
  · exact zero_lt_one.trans_le (le_max_left _ _)
  · exact zero_lt_one

section MorreyDeterministic

variable {d : ℕ} {g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ} {t p : ℝ≥0} {h : ℝ}
  (hh : 0 < h) (hp : 2 < p)
  (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
  (hdiff : ∀ s ∈ Set.Icc 0 t, DifferentiableOn ℂ (g s) (Metric.ball 0 h))
  (hgEps : ContinuousOn (Function.uncurry (partialDerivEps g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
  (hgDel : ContinuousOn (Function.uncurry (partialDerivDel g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
  (hMemF : MemLp (runningMaxFrob g t) ((2 * p : ℝ≥0) : ℝ≥0∞) (volume.restrict (Metric.ball 0 h)))
  (hMemEps : MemLp (runningMaxFrob (partialDerivEps g) t) ((2 * p : ℝ≥0) : ℝ≥0∞)
    (volume.restrict (Metric.ball 0 h)))
  (hMemDel : MemLp (runningMaxFrob (partialDerivDel g) t) ((2 * p : ℝ≥0) : ℝ≥0∞)
    (volume.restrict (Metric.ball 0 h)))

section WithFact

variable [Fact (1 ≤ ((2 * p : ℝ≥0) : ℝ≥0∞))]
include hh hp hg hdiff hgEps hgDel hMemF hMemEps hMemDel

private lemma pointwise_runningMaxFrob_le_morrey
    {z : WithLp 2 (ℂ × ℂ)} (hz : z ∈ Metric.ball 0 h) :
    runningMaxFrob g t z ≤
      morreyBallConst p h *
        ‖runningMaxFrobW1p hg hdiff hgEps hgDel hMemF hMemEps hMemDel‖ := by
  classical
  have hc : 0 < h ∧ 2 < p := ⟨hh, hp⟩
  let T := (exists_morrey_ball_operator hh hp).choose
  have hT := (exists_morrey_ball_operator hh hp).choose_spec
  let u := runningMaxFrobW1p hg hdiff hgEps hgDel hMemF hMemEps hMemDel
  let rep : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) → ℝ := fun x ↦
    if hx : x ∈ closure (real4BallOpens h : Set _) then T u ⟨x, hx⟩ else 0
  have hrep_cont : ContinuousOn rep (real4BallOpens h) := by
    refine (continuousOn_iff_continuous_domRestrict.mpr ?_).mono subset_closure
    exact (T u).continuous.congr fun x ↦ by simp [rep]
  have hu_cont : ContinuousOn (runningMaxFrob g t ∘ complexPairEquivReal4.symm)
      (real4BallOpens h) :=
    (continuousOn_runningMaxFrob hg).comp complexPairEquivReal4.symm.continuous.continuousOn
      fun x hx ↦ by
        change x ∈ Metric.ball 0 h at hx
        rwa [← mem_preimage, preimage_complexPairEquivReal4_symm_ball]
  have hae_rep : rep =ᵐ[volume.restrict (real4BallOpens h)]
      (runningMaxFrob g t ∘ complexPairEquivReal4.symm) := by
    have h1 : rep =ᵐ[volume.restrict (real4BallOpens h)] TauCeti.W1p.value u := by
      change ∀ᵐ x ∂volume.restrict (real4BallOpens h), rep x = TauCeti.W1p.value u x
      rw [ae_restrict_iff' (real4BallOpens h).isOpen.measurableSet]
      filter_upwards [hT u] with x hx hxΩ
      simpa only [rep, dite_eq_left (subset_closure hxΩ)] using hx hxΩ
    exact h1.trans (value_runningMaxFrobW1p_ae hg hdiff hgEps hgDel hMemF hMemEps hMemDel)
  have heqOn := Measure.eqOn_open_of_ae_eq hae_rep (real4BallOpens h).isOpen hrep_cont hu_cont
  let x := complexPairEquivReal4 z
  have hx : x ∈ (real4BallOpens h : Set _) := by
    change x ∈ Metric.ball 0 h
    rwa [← mem_preimage, preimage_complexPairEquivReal4_ball]
  have hval : runningMaxFrob g t z = T u ⟨x, subset_closure hx⟩ := by
    have hpt := (heqOn hx).symm
    rw [Function.comp_apply, complexPairEquivReal4.symm_apply_apply] at hpt
    exact hpt.trans (dite_eq_left (subset_closure hx))
  have hconst : morreyBallConst p h = max 1 ‖T‖ := by rw [morreyBallConst, dite_eq_left hc]
  have hnorm_le : ‖T u ⟨x, subset_closure hx⟩‖ ≤ morreyBallConst p h * ‖u‖ :=
    ((T u).norm_apply_le _).trans ((T.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hconst ▸ le_max_right 1 ‖T‖) (norm_nonneg u)))
  exact (le_abs_self _).trans (by simpa only [hval, Real.norm_eq_abs] using hnorm_le)

/-- For `h > 0` and `2 < p`, `runningMaxFrob g t '' Metric.ball 0 h` is bounded above whenever
`runningMaxFrob g t` and its partial-derivative suprema belong to `L^{2p}(B_h(0))`. -/
theorem bddAbove_runningMaxFrob_image_ball :
    BddAbove (runningMaxFrob g t '' Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) := by
  refine ⟨morreyBallConst p h *
    ‖runningMaxFrobW1p hg hdiff hgEps hgDel hMemF hMemEps hMemDel‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact pointwise_runningMaxFrob_le_morrey hh hp hg hdiff hgEps hgDel hMemF hMemEps hMemDel hz

/-- Morrey's inequality on $B_h(0) \subset \mathbb{C}^2$ (`\label{ae5}`): for `0 < h` and `2 < p`,
`sup_{z ∈ B_h(0)} f_t(z) ≤ morreyBallConst p h * ‖runningMaxFrobW1p‖`. -/
theorem sSup_runningMaxFrob_ball_le_w1p :
    sSup (runningMaxFrob g t '' Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) ≤
      morreyBallConst p h *
        ‖runningMaxFrobW1p hg hdiff hgEps hgDel hMemF hMemEps hMemDel‖ := by
  refine csSup_le ((Metric.nonempty_ball.mpr hh).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact pointwise_runningMaxFrob_le_morrey hh hp hg hdiff hgEps hgDel hMemF hMemEps hMemDel hz

end WithFact

include hh hp hg hdiff hgEps hgDel hMemF hMemEps hMemDel in
/-- Combined $2p$-power Morrey--Sobolev integral inequality on $B_h(0) \subset \mathbb{C}^2$ for
`0 < h` and `2 < p`. -/
theorem sSup_runningMaxFrob_ball_rpow_le_setIntegral :
    sSup (runningMaxFrob g t '' Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) ^ (2 * (p : ℝ)) ≤
      morreyBallConst p h ^ (2 * (p : ℝ)) * (3 : ℝ) ^ ((p : ℝ) - 1) *
        ∫ z in Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h,
          (runningMaxFrob g t z ^ (2 * (p : ℝ)) +
            runningMaxFrob (partialDerivEps g) t z ^ (2 * (p : ℝ)) +
            runningMaxFrob (partialDerivDel g) t z ^ (2 * (p : ℝ))) ∂volume := by
  have : Fact (1 ≤ ((2 * p : ℝ≥0) : ℝ≥0∞)) := ⟨one_le_two_mul_of_two_lt hp⟩
  have hp1 : (1 : ℝ≥0) ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp.le
  have hsup_nn : 0 ≤ sSup (runningMaxFrob g t '' Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) :=
    (runningMaxFrob_nonneg g t 0).trans (le_csSup
      (bddAbove_runningMaxFrob_image_ball hh hp hg hdiff hgEps hgDel hMemF hMemEps hMemDel)
      (mem_image_of_mem _ (mem_ball_self hh)))
  have hc0 : 0 ≤ morreyBallConst p h := (morreyBallConst_pos p h).le
  calc sSup (runningMaxFrob g t '' Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) ^ (2 * (p : ℝ))
      ≤ (morreyBallConst p h *
          ‖runningMaxFrobW1p hg hdiff hgEps hgDel hMemF hMemEps hMemDel‖) ^ (2 * (p : ℝ)) :=
        Real.rpow_le_rpow hsup_nn
          (sSup_runningMaxFrob_ball_le_w1p hh hp hg hdiff hgEps hgDel hMemF hMemEps hMemDel)
          (by positivity)
    _ = morreyBallConst p h ^ (2 * (p : ℝ)) *
          ‖runningMaxFrobW1p hg hdiff hgEps hgDel hMemF hMemEps hMemDel‖ ^ (2 * (p : ℝ)) :=
        Real.mul_rpow hc0 (norm_nonneg _)
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (norm_runningMaxFrobW1p_rpow_le hg hdiff hgEps hgDel hMemF hMemEps hMemDel hp1)
          (Real.rpow_nonneg hc0 _)

end MorreyDeterministic

/-! ### 2. Probabilistic Maximal $L^2$ Expectation Bound on $B_h(0)$ -/

/-- Explicit positive expectation constant $C(h, K_1, K_2) > 0$ governing
$\mathbb{E}[M_t^2] \le C(h, K_1, K_2)\, t$ at $p = 3$, depending only on $(h, K_1, K_2)$. -/
def ballExpectationConst (h K₁ K₂ : ℝ) : ℝ :=
  (9 * morreyBallConst 3 h ^ 6 *
    volume.real (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) *
    (max K₁ 0 + max K₂ 0)) ^ (1 / 3 : ℝ) + 1

/-- Definitional expansion of `ballExpectationConst`. -/
theorem ballExpectationConst_def (h K₁ K₂ : ℝ) :
    ballExpectationConst h K₁ K₂ =
      (9 * morreyBallConst 3 h ^ 6 *
        volume.real (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) *
        (max K₁ 0 + max K₂ 0)) ^ (1 / 3 : ℝ) + 1 := by rfl

/-- `ballExpectationConst h K₁ K₂` is strictly positive for all `h`, `K₁`, `K₂`. -/
theorem ballExpectationConst_pos (h K₁ K₂ : ℝ) : 0 < ballExpectationConst h K₁ K₂ := by
  rw [ballExpectationConst_def]
  have hbase : 0 ≤ 9 * morreyBallConst 3 h ^ 6 *
      volume.real (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) * (max K₁ 0 + max K₂ 0) :=
    mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (by positivity)
  linarith [Real.rpow_nonneg hbase (1 / 3 : ℝ)]

private lemma continuousOn_slice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℝ≥0 → X → Y} {t : ℝ≥0} {U : Set X} {x : X}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 t ×ˢ U)) (hx : x ∈ U) :
    ContinuousOn (fun s ↦ f s x) (Set.Icc 0 t) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hs, hx⟩

private lemma sSup_eq_toReal_iSup_denseSeq {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {U : Set X} [Nonempty U] (hU : U.Nonempty)
    {φ : X → ℝ} (hcont : ContinuousOn φ U) (hnonneg : ∀ x ∈ U, 0 ≤ φ x) :
    sSup (φ '' U) =
      (⨆ n : ℕ, ENNReal.ofReal (φ (TopologicalSpace.denseSeq U n).1)).toReal := by
  have hφU : Continuous (fun u : U ↦ ENNReal.ofReal (φ u.1)) :=
    ENNReal.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp hcont)
  have hiSup_eq : (⨆ u : U, ENNReal.ofReal (φ u.1)) =
      ⨆ n : ℕ, ENNReal.ofReal (φ (TopologicalSpace.denseSeq U n).1) := by
    refine le_antisymm ?_ (iSup_le fun n ↦ le_iSup (fun u : U ↦ ENNReal.ofReal (φ u.1)) _)
    exact iSup_le fun u ↦ (TopologicalSpace.denseRange_denseSeq U).induction_on u
      (isClosed_le hφU continuous_const) fun n ↦
        le_iSup (fun k : ℕ ↦ ENNReal.ofReal (φ (TopologicalSpace.denseSeq U k).1)) n
  rw [← hiSup_eq]
  by_cases hbdd : BddAbove (φ '' U)
  · obtain ⟨B, hB⟩ := hbdd
    have hfin : (⨆ u : U, ENNReal.ofReal (φ u.1)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun u ↦ ENNReal.ofReal_le_ofReal (hB (mem_image_of_mem φ u.2)))
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.Nonempty.image φ hU) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← ENNReal.toReal_ofReal (hnonneg x hx)]
      exact ENNReal.toReal_mono hfin (le_iSup (fun u : U ↦ ENNReal.ofReal (φ u.1)) ⟨x, hx⟩)
    · obtain ⟨x₀, hx₀⟩ := hU
      have hsup_nn := (hnonneg x₀ hx₀).trans (le_csSup ⟨B, hB⟩ (mem_image_of_mem φ hx₀))
      rw [← ENNReal.toReal_ofReal hsup_nn]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (iSup_le fun u ↦ ENNReal.ofReal_le_ofReal (le_csSup ⟨B, hB⟩ (mem_image_of_mem φ u.2)))
  · have htop : (⨆ u : U, ENNReal.ofReal (φ u.1)) = ⊤ := by
      rw [iSup_eq_top]
      intro r hr
      lift r to ℝ≥0 using hr.ne
      have hnot : ¬ (r : ℝ) ∈ upperBounds (φ '' U) := fun h ↦ hbdd ⟨r, h⟩
      rw [mem_upperBounds] at hnot
      push Not at hnot
      obtain ⟨_, ⟨x, hx, rfl⟩, hrx⟩ := hnot
      exact ⟨⟨x, hx⟩, ENNReal.ofReal_coe_nnreal ▸
        (ENNReal.ofReal_lt_ofReal_iff ((NNReal.coe_nonneg r).trans_lt hrx)).mpr hrx⟩
    rw [htop, ENNReal.toReal_top, Real.sSup_of_not_bddAbove hbdd]

private lemma measurable_deriv_complex_at {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {F : Ω → ℂ → Matrix (Fin d) (Fin d) ℂ} {w₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ ω, HasDerivAt (F ω) (deriv (F ω) w₀) w₀)
    (hm : ∀ w ∈ Metric.ball w₀ r, Measurable (fun ω ↦ F ω w)) :
    Measurable (fun ω ↦ deriv (F ω) w₀) := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  let δSeq : ℕ → ℝ := fun k ↦ 1 / ((k + (N + 1) : ℕ) : ℝ)
  have hδ_pos : ∀ k, 0 < δSeq k := fun k ↦ by positivity
  have hw_mem : ∀ k, w₀ + (δSeq k : ℂ) ∈ Metric.ball w₀ r := fun k ↦ by
    rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (hδ_pos k).le]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.le_add_left (N + 1) k)).trans_lt hN
  have htend : Tendsto (fun k : ℕ ↦ (δSeq k : ℂ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ Complex.ofReal_ne_zero.mpr (hδ_pos k).ne'⟩
    have hreal : Tendsto δSeq atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N)).congr
        fun k ↦ by dsimp [δSeq]; congr 2; push_cast; ring
    exact (Complex.continuous_ofReal.tendsto 0).comp hreal
  refine measurable_of_tendsto_metrizable
    (f := fun k ω ↦ ((δSeq k : ℂ))⁻¹ • (F ω (w₀ + (δSeq k : ℂ)) - F ω w₀))
    (fun k ↦ ((hm _ (hw_mem k)).sub (hm w₀ (mem_ball_self hr))).const_smul
      ((δSeq k : ℂ))⁻¹) ?_
  rw [tendsto_pi_nhds]
  exact fun ω ↦ (hd ω).tendsto_slope_zero.comp htend

private lemma toLp_fst_mem_ball {h : ℝ} {z : WithLp 2 (ℂ × ℂ)} {w : ℂ}
    (hw : w ∈ Metric.ball (WithLp.ofLp z).1 (h - ‖z‖)) :
    WithLp.toLp 2 (w, (WithLp.ofLp z).2) ∈ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h := by
  rw [mem_ball, dist_zero_right]
  have hnorm : ‖WithLp.toLp 2 (w, (WithLp.ofLp z).2) - z‖ = ‖w - (WithLp.ofLp z).1‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  have htri := norm_add_le z (WithLp.toLp 2 (w, (WithLp.ofLp z).2) - z)
  rw [add_sub_cancel, hnorm] at htri; rw [mem_ball, dist_eq_norm] at hw; linarith

private lemma toLp_snd_mem_ball {h : ℝ} {z : WithLp 2 (ℂ × ℂ)} {w : ℂ}
    (hw : w ∈ Metric.ball (WithLp.ofLp z).2 (h - ‖z‖)) :
    WithLp.toLp 2 ((WithLp.ofLp z).1, w) ∈ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h := by
  rw [mem_ball, dist_zero_right]
  have hnorm : ‖WithLp.toLp 2 ((WithLp.ofLp z).1, w) - z‖ = ‖w - (WithLp.ofLp z).2‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  have htri := norm_add_le z (WithLp.toLp 2 ((WithLp.ofLp z).1, w) - z)
  rw [add_sub_cancel, hnorm] at htri; rw [mem_ball, dist_eq_norm] at hw; linarith

private lemma sSup_runningMaxFrob_ball_nonneg {Ω : Type*} {d : ℕ}
    {g : Ω → ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ} {t : ℝ≥0} {h : ℝ}
    (hh : 0 < h) (ω : Ω) :
    0 ≤ sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h) := by
  by_cases hbdd : BddAbove (runningMaxFrob (g ω) t '' Metric.ball 0 h)
  · exact (runningMaxFrob_nonneg (g ω) t 0).trans
      (le_csSup hbdd (mem_image_of_mem _ (mem_ball_self hh)))
  · rw [Real.sSup_of_not_bddAbove hbdd]

private lemma lintegral_enorm_rpow_sSup_ball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {g : Ω → ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ} {t : ℝ≥0} {h : ℝ}
    (hh : 0 < h) (n : ℕ) :
    ∫⁻ ω, ‖sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h)‖ₑ ^ (n : ℝ) ∂P =
      ∫⁻ ω, ENNReal.ofReal (sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h) ^ n) ∂P :=
  lintegral_congr fun ω ↦ by
    have hnn := sSup_runningMaxFrob_ball_nonneg (g := g) (t := t) hh ω
    rw [← ofReal_norm, Real.norm_of_nonneg hnn,
      ENNReal.ofReal_rpow_of_nonneg hnn (Nat.cast_nonneg n), Real.rpow_natCast]

section ProbabilisticBound

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {g : Ω → ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ}
  {t : ℝ≥0} {h K₁ K₂ : ℝ}

private lemma measurable_runningMaxFrob_pointwise {z : WithLp 2 (ℂ × ℂ)}
    {f : Ω → ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hcont : ∀ ω, ContinuousOn (fun s ↦ f ω s z) (Set.Icc 0 t))
    (hmeas : ∀ s ∈ Set.Icc 0 t, Measurable (fun ω ↦ f ω s z)) :
    Measurable (fun ω ↦ runningMaxFrob (f ω) t z) := by
  have : Nonempty (Set.Icc (0 : ℝ≥0) t) := (nonempty_Icc.mpr zero_le).to_subtype
  have heq : (fun ω ↦ runningMaxFrob (f ω) t z) = fun ω ↦
      (⨆ n : ℕ, ENNReal.ofReal (Matrix.matrixFrobNorm
        (f ω (TopologicalSpace.denseSeq (Set.Icc (0 : ℝ≥0) t) n).1 z))).toReal := by
    ext ω; rw [runningMaxFrob_def]
    exact sSup_eq_toReal_iSup_denseSeq (nonempty_Icc.mpr zero_le)
      (Matrix.continuous_matrixFrobNorm.comp_continuousOn (hcont ω))
      fun _ _ ↦ Matrix.matrixFrobNorm_nonneg _
  rw [heq]
  exact ENNReal.measurable_toReal.comp (Measurable.iSup fun n ↦
    ENNReal.measurable_ofReal.comp (Matrix.continuous_matrixFrobNorm.measurable.comp
      (hmeas _ (TopologicalSpace.denseSeq (Set.Icc (0 : ℝ≥0) t) n).2)))

/-- Measurability of `ω ↦ sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h)` from sample-path
continuity and pointwise `ω`-measurability. -/
theorem measurable_sSup_runningMaxFrob_ball (hh : 0 < h)
    (hg : ∀ ω, ContinuousOn (Function.uncurry (g ω)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hMeas : ∀ s ∈ Set.Icc 0 t, ∀ z ∈ Metric.ball 0 h, Measurable (fun ω ↦ g ω s z)) :
    Measurable (fun ω ↦ sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h)) := by
  have : Nonempty (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) :=
    (Metric.nonempty_ball.mpr hh).to_subtype
  have heq : (fun ω ↦ sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h)) = fun ω ↦
      (⨆ n : ℕ, ENNReal.ofReal (runningMaxFrob (g ω) t
        (TopologicalSpace.denseSeq (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) n).1)).toReal := by
    ext ω
    exact sSup_eq_toReal_iSup_denseSeq (Metric.nonempty_ball.mpr hh)
      (continuousOn_runningMaxFrob (hg ω)) fun _ _ ↦ runningMaxFrob_nonneg _ _ _
  rw [heq]
  refine ENNReal.measurable_toReal.comp (Measurable.iSup fun n ↦ ?_)
  let zn := TopologicalSpace.denseSeq (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) n
  exact ENNReal.measurable_ofReal.comp (measurable_runningMaxFrob_pointwise
    (fun ω ↦ continuousOn_slice (hg ω) zn.2) fun s hs ↦ hMeas s hs zn.1 zn.2)

private lemma measurable_tonelli_fiber {z : WithLp 2 (ℂ × ℂ)} (hz : z ∈ Metric.ball 0 h)
    (hg : ∀ ω, ContinuousOn (Function.uncurry (g ω)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hdiff : ∀ ω, ∀ s ∈ Set.Icc 0 t, DifferentiableOn ℂ (g ω s) (Metric.ball 0 h))
    (hgEps : ∀ ω, ContinuousOn (Function.uncurry (partialDerivEps (g ω)))
      (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hgDel : ∀ ω, ContinuousOn (Function.uncurry (partialDerivDel (g ω)))
      (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hMeas : ∀ s ∈ Set.Icc 0 t, ∀ w ∈ Metric.ball 0 h, Measurable (fun ω ↦ g ω s w)) :
    Measurable (fun ω ↦ runningMaxFrob (g ω) t z ^ 6 +
      runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
      runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) := by
  have hr : 0 < h - ‖z‖ := sub_pos.mpr (by simpa only [mem_ball, dist_zero_right] using hz)
  have m1 := measurable_runningMaxFrob_pointwise (fun ω ↦ continuousOn_slice (hg ω) hz)
    fun s hs ↦ hMeas s hs z hz
  have m2 := measurable_runningMaxFrob_pointwise (fun ω ↦ continuousOn_slice (hgEps ω) hz)
    fun s hs ↦ by
      simp only [partialDerivEps_def]
      exact measurable_deriv_complex_at hr
        (fun ω ↦ by
          have hd := hasDerivAt_partialDerivEps (hdiff ω s hs) hz
          rwa [hd.deriv])
        fun w hw ↦ hMeas s hs _ (toLp_fst_mem_ball hw)
  have m3 := measurable_runningMaxFrob_pointwise (fun ω ↦ continuousOn_slice (hgDel ω) hz)
    fun s hs ↦ by
      simp only [partialDerivDel_def]
      exact measurable_deriv_complex_at hr
        (fun ω ↦ by
          have hd := hasDerivAt_partialDerivDel (hdiff ω s hs) hz
          rwa [hd.deriv])
        fun w hw ↦ hMeas s hs _ (toLp_snd_mem_ball hw)
  exact ((m1.pow_const 6).add (m2.pow_const 6)).add (m3.pow_const 6)

section ProbabilisticMoments

variable {P : Measure Ω} [IsProbabilityMeasure P]
  (hg : ∀ ω, ContinuousOn (Function.uncurry (g ω)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
  (hdiff : ∀ ω, ∀ s ∈ Set.Icc 0 t, DifferentiableOn ℂ (g ω s) (Metric.ball 0 h))
  (hgEps : ∀ ω, ContinuousOn (Function.uncurry (partialDerivEps (g ω)))
    (Set.Icc 0 t ×ˢ Metric.ball 0 h))
  (hgDel : ∀ ω, ContinuousOn (Function.uncurry (partialDerivDel (g ω)))
    (Set.Icc 0 t ×ˢ Metric.ball 0 h))
  (hMeas : ∀ s ∈ Set.Icc 0 t, ∀ z ∈ Metric.ball 0 h, Measurable (fun ω ↦ g ω s z))
  (hInt₁ : ∀ z ∈ Metric.ball 0 h, Integrable (fun ω ↦ runningMaxFrob (g ω) t z ^ 6) P)
  (hMom₁ : ∀ z ∈ Metric.ball 0 h, ∫ ω, runningMaxFrob (g ω) t z ^ 6 ∂P ≤ K₁ * (t : ℝ) ^ 3)
  (hInt₂ : ∀ z ∈ Metric.ball 0 h, Integrable (fun ω ↦
    runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
      runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) P)
  (hMom₂ : ∀ z ∈ Metric.ball 0 h, ∫ ω, (runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
      runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) ∂P ≤ K₂ * (t : ℝ) ^ 3)

include hg hdiff hgEps hgDel hMeas hInt₁ hMom₁ hInt₂ hMom₂ in
private lemma lintegral_tonelli_ball_le :
    Measurable (fun ω ↦ ∫⁻ z in Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h, ENNReal.ofReal
      (runningMaxFrob (g ω) t z ^ 6 + runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
        runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) ∂volume) ∧
    ∫⁻ ω, (∫⁻ z in Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h, ENNReal.ofReal
      (runningMaxFrob (g ω) t z ^ 6 + runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
        runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) ∂volume) ∂P ≤
      ENNReal.ofReal (volume.real (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) *
        ((max K₁ 0 + max K₂ 0) * (t : ℝ) ^ 3)) := by
  let μB : Measure (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) := Measure.comap Subtype.val volume
  have hμB_univ : μB Set.univ = volume (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) :=
    (comap_subtype_coe_apply isOpen_ball.measurableSet volume Set.univ).trans
      (by rw [Subtype.coe_image_univ])
  have : IsFiniteMeasure μB := ⟨by rw [hμB_univ]; exact measure_ball_lt_top⟩
  have hΨ_cont : ∀ ω, Continuous (fun z : Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h ↦
      runningMaxFrob (g ω) t z.1 ^ 6 + runningMaxFrob (partialDerivEps (g ω)) t z.1 ^ 6 +
        runningMaxFrob (partialDerivDel (g ω)) t z.1 ^ 6) := fun ω ↦ by
    have c1 : Continuous (fun z : Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h ↦
        runningMaxFrob (g ω) t z.1) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_runningMaxFrob (hg ω))
    have c2 : Continuous (fun z : Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h ↦
        runningMaxFrob (partialDerivEps (g ω)) t z.1) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_runningMaxFrob (hgEps ω))
    have c3 : Continuous (fun z : Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h ↦
        runningMaxFrob (partialDerivDel (g ω)) t z.1) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_runningMaxFrob (hgDel ω))
    exact (((continuous_pow 6).comp c1).add ((continuous_pow 6).comp c2)).add
      ((continuous_pow 6).comp c3)
  have hΨ_meas : ∀ z : Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h, Measurable (fun ω ↦
      runningMaxFrob (g ω) t z.1 ^ 6 + runningMaxFrob (partialDerivEps (g ω)) t z.1 ^ 6 +
        runningMaxFrob (partialDerivDel (g ω)) t z.1 ^ 6) := fun z ↦
    measurable_tonelli_fiber z.2 hg hdiff hgEps hgDel hMeas
  have hjoint : Measurable (Function.uncurry
      fun (z : Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) ω ↦ ENNReal.ofReal
        (runningMaxFrob (g ω) t z.1 ^ 6 + runningMaxFrob (partialDerivEps (g ω)) t z.1 ^ 6 +
          runningMaxFrob (partialDerivDel (g ω)) t z.1 ^ 6)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_uncurry_of_continuous_of_measurable hΨ_cont hΨ_meas)
  have hcomap : (fun ω ↦ ∫⁻ z in Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h, ENNReal.ofReal
      (runningMaxFrob (g ω) t z ^ 6 + runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
        runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) ∂volume) =
      fun ω ↦ ∫⁻ z : Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h, ENNReal.ofReal
        (runningMaxFrob (g ω) t z.1 ^ 6 + runningMaxFrob (partialDerivEps (g ω)) t z.1 ^ 6 +
           runningMaxFrob (partialDerivDel (g ω)) t z.1 ^ 6) ∂μB := by
    ext ω; exact (lintegral_subtype_comap isOpen_ball.measurableSet _).symm
  refine ⟨by rw [hcomap]; exact hjoint.lintegral_prod_left', ?_⟩
  rw [hcomap, (lintegral_lintegral_swap hjoint.aemeasurable).symm]
  have hpt : ∀ z : Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h, ∫⁻ ω, ENNReal.ofReal
      (runningMaxFrob (g ω) t z.1 ^ 6 + runningMaxFrob (partialDerivEps (g ω)) t z.1 ^ 6 +
        runningMaxFrob (partialDerivDel (g ω)) t z.1 ^ 6) ∂P ≤
      ENNReal.ofReal ((max K₁ 0 + max K₂ 0) * (t : ℝ) ^ 3) := fun z ↦ by
    have hIntΨ : Integrable (fun ω ↦ runningMaxFrob (g ω) t z.1 ^ 6 +
        runningMaxFrob (partialDerivEps (g ω)) t z.1 ^ 6 +
        runningMaxFrob (partialDerivDel (g ω)) t z.1 ^ 6) P :=
      ((hInt₁ z.1 z.2).add (hInt₂ z.1 z.2)).congr
        (Eventually.of_forall fun ω ↦ (add_assoc _ _ _).symm)
    have hnnΨ : (0 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ runningMaxFrob (g ω) t z.1 ^ 6 +
        runningMaxFrob (partialDerivEps (g ω)) t z.1 ^ 6 +
        runningMaxFrob (partialDerivDel (g ω)) t z.1 ^ 6 :=
      Eventually.of_forall fun ω ↦ add_nonneg
        (add_nonneg (pow_nonneg (runningMaxFrob_nonneg _ _ _) 6)
          (pow_nonneg (runningMaxFrob_nonneg _ _ _) 6))
        (pow_nonneg (runningMaxFrob_nonneg _ _ _) 6)
    rw [← ofReal_integral_eq_lintegral_ofReal hIntΨ hnnΨ]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq_int : (∫ ω, (runningMaxFrob (g ω) t z.1 ^ 6 +
        runningMaxFrob (partialDerivEps (g ω)) t z.1 ^ 6 +
        runningMaxFrob (partialDerivDel (g ω)) t z.1 ^ 6) ∂P) =
        (∫ ω, runningMaxFrob (g ω) t z.1 ^ 6 ∂P) +
          ∫ ω, (runningMaxFrob (partialDerivEps (g ω)) t z.1 ^ 6 +
            runningMaxFrob (partialDerivDel (g ω)) t z.1 ^ 6) ∂P := by
      rw [← integral_add (hInt₁ z.1 z.2) (hInt₂ z.1 z.2)]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ add_assoc _ _ _)
    rw [heq_int]
    linarith [(hMom₁ z.1 z.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left K₁ 0) (by positivity)),
      (hMom₂ z.1 z.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left K₂ 0) (by positivity))]
  calc ∫⁻ z : Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h, _ ∂μB
      ≤ ∫⁻ _ : Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h,
          ENNReal.ofReal ((max K₁ 0 + max K₂ 0) * (t : ℝ) ^ 3) ∂μB := lintegral_mono hpt
    _ = _ := by
        rw [lintegral_const, hμB_univ, mul_comm, ← ofReal_measureReal measure_ball_lt_top.ne,
          ENNReal.ofReal_mul measureReal_nonneg]

variable (hh : 0 < h)
include hh hg hdiff hgEps hgDel hMeas hInt₁ hMom₁ hInt₂ hMom₂

private lemma lintegral_pow_six_sSup_runningMaxFrob_ball_le :
    ∫⁻ ω, ENNReal.ofReal (sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h) ^ 6) ∂P ≤
      ENNReal.ofReal (9 * morreyBallConst 3 h ^ 6 *
        volume.real (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) *
        (max K₁ 0 + max K₂ 0) * (t : ℝ) ^ 3) := by
  obtain ⟨hmeas_int, htonelli⟩ := lintegral_tonelli_ball_le
    hg hdiff hgEps hgDel hMeas hInt₁ hMom₁ hInt₂ hMom₂
  have hae_morrey : ∀ᵐ ω ∂P,
      ENNReal.ofReal (sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h) ^ 6) ≤
        ENNReal.ofReal (9 * morreyBallConst 3 h ^ 6) *
          ∫⁻ z in Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h, ENNReal.ofReal
            (runningMaxFrob (g ω) t z ^ 6 + runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
              runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) ∂volume := by
    filter_upwards [ae_lt_top hmeas_int (htonelli.trans_lt ENNReal.ofReal_lt_top).ne] with ω hω
    have hmem_of_le : ∀ {f : WithLp 2 (ℂ × ℂ) → ℝ},
        ContinuousOn f (Metric.ball 0 h) → (∀ z, 0 ≤ f z) →
        (∀ z ∈ Metric.ball 0 h, f z ^ 6 ≤ runningMaxFrob (g ω) t z ^ 6 +
          runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
          runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) →
        MemLp f ((2 * (3 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) (volume.restrict (Metric.ball 0 h)) := by
      intro f hfc hfnn hfle
      rw [memLp_iff, show ((2 * (3 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = 6 by norm_num,
        eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
          (hfc.aestronglyMeasurable isOpen_ball.measurableSet), ENNReal.toReal_ofNat]
      refine lt_of_le_of_lt (setLIntegral_mono' isOpen_ball.measurableSet fun z hz ↦ ?_) hω
      rw [← ofReal_norm, Real.norm_of_nonneg (hfnn z),
        ENNReal.ofReal_rpow_of_nonneg (hfnn z) (by positivity), Real.rpow_ofNat]
      exact ENNReal.ofReal_le_ofReal (hfle z hz)
    have hMemF := hmem_of_le (continuousOn_runningMaxFrob (hg ω))
      (runningMaxFrob_nonneg (g ω) t) fun z _ ↦ by
        nlinarith [pow_nonneg (runningMaxFrob_nonneg (partialDerivEps (g ω)) t z) 6,
          pow_nonneg (runningMaxFrob_nonneg (partialDerivDel (g ω)) t z) 6]
    have hMemE := hmem_of_le (continuousOn_runningMaxFrob (hgEps ω))
      (runningMaxFrob_nonneg (partialDerivEps (g ω)) t) fun z _ ↦ by
        nlinarith [pow_nonneg (runningMaxFrob_nonneg (g ω) t z) 6,
          pow_nonneg (runningMaxFrob_nonneg (partialDerivDel (g ω)) t z) 6]
    have hMemD := hmem_of_le (continuousOn_runningMaxFrob (hgDel ω))
      (runningMaxFrob_nonneg (partialDerivDel (g ω)) t) fun z _ ↦ by
        nlinarith [pow_nonneg (runningMaxFrob_nonneg (g ω) t z) 6,
          pow_nonneg (runningMaxFrob_nonneg (partialDerivEps (g ω)) t z) 6]
    have hdet := sSup_runningMaxFrob_ball_rpow_le_setIntegral (p := 3)
      hh (by norm_num) (hg ω) (hdiff ω) (hgEps ω) (hgDel ω) hMemF hMemE hMemD
    rw [show (2 * ((3 : ℝ≥0) : ℝ)) = (6 : ℝ) by norm_num,
      show (((3 : ℝ≥0) : ℝ) - 1) = (2 : ℝ) by norm_num,
      Real.rpow_ofNat, Real.rpow_ofNat, show (3 : ℝ) ^ (2 : ℝ) = 9 by norm_num] at hdet
    have h6eq : ((2 * (3 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
    have hint_of : ∀ {f : WithLp 2 (ℂ × ℂ) → ℝ}, (∀ z, 0 ≤ f z) →
        MemLp f ((2 * (3 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) (volume.restrict (Metric.ball 0 h)) →
        Integrable (fun z ↦ f z ^ 6) (volume.restrict (Metric.ball 0 h)) := by
      intro f hfnn hm
      have hm6 : MemLp f 6 (volume.restrict (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h)) := h6eq ▸ hm
      simpa [Real.rpow_ofNat, Real.norm_of_nonneg (hfnn _)] using
        hm6.integrable_norm_rpow (by norm_num) (by norm_num)
    have hint_ω : Integrable (fun z ↦ runningMaxFrob (g ω) t z ^ 6 +
        runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
        runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) (volume.restrict (Metric.ball 0 h)) :=
      ((hint_of (runningMaxFrob_nonneg _ _) hMemF).add
        (hint_of (runningMaxFrob_nonneg _ _) hMemE)).add
        (hint_of (runningMaxFrob_nonneg _ _) hMemD)
    have hdet' : sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h) ^ 6 ≤
        9 * morreyBallConst 3 h ^ 6 * ∫ z in Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h,
          (runningMaxFrob (g ω) t z ^ 6 + runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
            runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) ∂volume := by
      refine hdet.trans_eq ?_
      rw [mul_comm (morreyBallConst 3 h ^ 6) 9]; congr 1
      exact setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by simp [Real.rpow_ofNat]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ω
      (Eventually.of_forall fun z ↦ add_nonneg
        (add_nonneg (pow_nonneg (runningMaxFrob_nonneg _ _ _) 6)
          (pow_nonneg (runningMaxFrob_nonneg _ _ _) 6))
        (pow_nonneg (runningMaxFrob_nonneg _ _ _) 6)),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hdet'
  calc ∫⁻ ω, ENNReal.ofReal (sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h) ^ 6) ∂P
      ≤ ENNReal.ofReal (9 * morreyBallConst 3 h ^ 6) *
          ∫⁻ ω, (∫⁻ z in Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h, ENNReal.ofReal
            (runningMaxFrob (g ω) t z ^ 6 + runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
              runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) ∂volume) ∂P := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono_ae hae_morrey
    _ ≤ ENNReal.ofReal (9 * morreyBallConst 3 h ^ 6) *
          ENNReal.ofReal (volume.real (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) *
            ((max K₁ 0 + max K₂ 0) * (t : ℝ) ^ 3)) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Under uniform 6th-moment bounds on $B_h(0)$, the squared ball supremum
`ω ↦ (sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h)) ^ 2` is Bochner integrable. -/
theorem integrable_sq_sSup_runningMaxFrob_ball :
    Integrable (fun ω ↦ sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h) ^ 2) P := by
  have hM_meas := measurable_sSup_runningMaxFrob_ball hh hg hMeas
  have hM6 : MemLp (fun ω ↦ sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h)) 6 P := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hM_meas.aestronglyMeasurable, ENNReal.toReal_ofNat,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, lintegral_enorm_rpow_sSup_ball hh 6]
    exact (lintegral_pow_six_sSup_runningMaxFrob_ball_le
      hg hdiff hgEps hgDel hMeas hInt₁ hMom₁ hInt₂ hMom₂ hh).trans_lt ENNReal.ofReal_lt_top
  exact (hM6.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 6)).integrable_sq

/-- Probabilistic Tonelli/Fubini and Hölder maximal $L^2$ expectation estimate on $B_h(0)$:
uniform 6th-moment bounds of order $O(t^3)$ on $f_t$ and its partial-derivative suprema imply
`∫ ω, sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h) ^ 2 ∂P ≤
ballExpectationConst h K₁ K₂ * t`. -/
theorem integral_sq_sSup_runningMaxFrob_ball_le :
    ∫ ω, sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h) ^ 2 ∂P ≤
      ballExpectationConst h K₁ K₂ * (t : ℝ) := by
  let M : Ω → ℝ := fun ω ↦ sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h)
  have hM_meas := measurable_sSup_runningMaxFrob_ball hh hg hMeas
  let A : ℝ := 9 * morreyBallConst 3 h ^ 6 *
    volume.real (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) * (max K₁ 0 + max K₂ 0)
  have hA0 : 0 ≤ A :=
    mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (by positivity)
  have heLp_le : eLpNorm M 2 P ≤ eLpNorm M 6 P := by
    simpa [measure_univ] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 6) (μ := P)
      (by norm_num) hM_meas.aestronglyMeasurable
  have heLp6_rpow : eLpNorm M 6 P ^ (6 : ℝ) ≤ ENNReal.ofReal (A * (t : ℝ) ^ 3) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hM_meas.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by norm_num : (6 : ℝ) ≠ 0), ENNReal.rpow_one,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, lintegral_enorm_rpow_sSup_ball hh 6]
    exact lintegral_pow_six_sSup_runningMaxFrob_ball_le
      hg hdiff hgEps hgDel hMeas hInt₁ hMom₁ hInt₂ hMom₂ hh
  have heLp2_sq : ∫⁻ ω, ENNReal.ofReal (M ω ^ 2) ∂P ≤
      ENNReal.ofReal (A ^ (1 / 3 : ℝ) * (t : ℝ)) := by
    have heq2 : ∫⁻ ω, ENNReal.ofReal (M ω ^ 2) ∂P = eLpNorm M 2 P ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hM_meas.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
        one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, lintegral_enorm_rpow_sSup_ball hh 2]
    rw [heq2]
    calc eLpNorm M 2 P ^ (2 : ℝ)
        ≤ eLpNorm M 6 P ^ (2 : ℝ) := ENNReal.rpow_le_rpow heLp_le (by positivity)
      _ = (eLpNorm M 6 P ^ (6 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ (ENNReal.ofReal (A * (t : ℝ) ^ 3)) ^ (1 / 3 : ℝ) :=
          ENNReal.rpow_le_rpow heLp6_rpow (by positivity)
      _ = ENNReal.ofReal (A ^ (1 / 3 : ℝ) * (t : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            Real.mul_rpow hA0 (by positivity), ← Real.rpow_natCast (t : ℝ) 3,
            ← Real.rpow_mul t.coe_nonneg]
          norm_num
  have hint_sq := integrable_sq_sSup_runningMaxFrob_ball
    hg hdiff hgEps hgDel hMeas hInt₁ hMom₁ hInt₂ hMom₂ hh
  have hreal_le : ∫ ω, M ω ^ 2 ∂P ≤ A ^ (1 / 3 : ℝ) * (t : ℝ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hA0 _) t.coe_nonneg),
      ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun ω ↦ sq_nonneg _)]
    exact heLp2_sq
  rw [ballExpectationConst_def]
  have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg
  linarith

end ProbabilisticMoments

end ProbabilisticBound

end Papers.arxiv_2001_01098
