module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranvir Rana, Sreeram Kannan, David Tse,
   Pramod Viswanath, "Free2Shard: Adaptive-adversary-resistant sharding via Dynamic Self
   Allocation", arXiv:2005.09610 (v1), https://arxiv.org/abs/2005.09610. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09610.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import all Papers.arxiv_2005_09610.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Free2Shard Dynamic Self-Allocation Policy and Main Theorem (`thm:tfp`)

Formalizes the Free2Shard dynamic self-allocation (DSA) policy (`eqn:main_policy`), its
hyperplane separation inequality (`eq:hyperplane-sep`), a counterexample refuting the intermediate
bound `‖r(t+1) - π_{C_γ}(t)‖^2 ≤ γ^2 * K` in `dynamicSA.tex:173`, the repaired coordinatewise
Cauchy-Schwarz step bound, and the main theorem `thm:tfp` with its horizon threshold corollaries
(`dynamicSA.tex:88-183`) of `arXiv:2005.09610v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2005_09610.histAvgFrac`, `f2sChoose`, `f2sPolicy`, `f2sPolicy_histAvgFrac_eq`.
- `Papers.arxiv_2005_09610.f2s_hyperplane_sep`, `f2sPolicy_hyperplane_sep`.
- `Papers.arxiv_2005_09610.erratum_tfp_norm_sq_bound_false`.
- `Papers.arxiv_2005_09610.f2s_step_separating_ineq`, `f2s_distSq_step_le`.
- `Papers.arxiv_2005_09610.f2s_sq_mul_distSq_le`, `f2s_distSq_le`, `thm_tfp`,
  `thm_tfp_threshold`, `thm_tfp_threshold_paper`, `f2s_nonempty`.

## Source correspondence & formalization notes

- `dynamicSA.tex:88-121`: `\eqref{eqn:main_policy}`, `thm:tfp`, `\eqref{eq:hyperplane-sep}`.
- `dynamicSA.tex:132-181`: repaired step bound and convergence analysis.
- `dynamicSA.tex:173`: claims `‖r(t+1) - π_{C_γ}(t)‖^2 ≤ γ^2 * K`, which fails already at
  `K = 2, γ = 1/4, β = 3/4, t = 0` against an adversary concentrating on shard `1`, where
  `‖r(1) - π_{C_γ}(0)‖^2 ≥ (1 - 1/4)^2 = 9/16 > 2/16 = γ^2 * K`
  (`erratum_tfp_norm_sq_bound_false`). The bound `(t + 1)^2 d_{t+1}^2 - t^2 d_t^2 ≤ γ^2 * K`
  is repaired in `f2s_distSq_step_le` via `f2s_step_separating_ineq`.
- `dynamicSA.tex:180`: prints `\psi_{f_t^{F2S}}(T) \leq \gamma(1 - \sqrt{K/T})`, a
  typographical reversal of the lower bound proved in `thm:tfp` (`thm_tfp`).
-/

public section

namespace Papers.arxiv_2005_09610

open scoped BigOperators

private theorem playGame_fst {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) : (playGame f a t).1 = gameHonest f a t := rfl

private theorem playGame_snd {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) : (playGame f a t).2 = gameAdv f a t := rfl

/-! ### Free2Shard DSA policy (`eqn:main_policy`) -/

/-- Time-averaged honest fraction of shard `i` computed from a `t`-round history. -/
noncomputable def histAvgFrac {K : ℕ} (t : ℕ)
    (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) (i : Fin K) : ℝ :=
  if t = 0 then 0 else (∑ j : Fin t, honestFrac (hist j).1 (hist j).2 i) / (t : ℝ)

theorem histAvgFrac_def {K : ℕ} (t : ℕ) (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) :
    histAvgFrac t hist = fun i ↦
      if t = 0 then 0 else (∑ j : Fin t, honestFrac (hist j).1 (hist j).2 i) / (t : ℝ) := by
  unfold histAvgFrac; rfl

@[simp]
theorem histAvgFrac_zero {K : ℕ} (hist : Fin 0 → (Fin K → ℝ) × (Fin K → ℝ)) (i : Fin K) :
    histAvgFrac 0 hist i = 0 := by simp [histAvgFrac_def]

theorem histAvgFrac_apply {K : ℕ} (t : ℕ) (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ))
    (i : Fin K) : histAvgFrac t hist i =
      if t = 0 then 0 else (∑ j : Fin t, honestFrac (hist j).1 (hist j).2 i) / (t : ℝ) := by
  unfold histAvgFrac; rfl

theorem histAvgFrac_of_pos {K : ℕ} {t : ℕ} (ht : 0 < t)
    (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) (i : Fin K) :
    histAvgFrac t hist i = (∑ j : Fin t, honestFrac (hist j).1 (hist j).2 i) / (t : ℝ) := by
  rw [histAvgFrac_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ht.ne')]

theorem histAvgFrac_playPrefix_eq {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) :
    histAvgFrac t (playPrefix f a t) = gameAvgFrac f a t := by
  ext i
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [gameAvgFrac_apply]
  · rw [histAvgFrac_of_pos ht, gameAvgFrac_apply, avgHonestFrac_apply]
    congr 1
    have hcongr : (∑ j : Fin t, honestFrac (playPrefix f a t j).1 (playPrefix f a t j).2 i) =
        ∑ j : Fin t, honestFrac (gameHonest f a j.1) (gameAdv f a j.1) i :=
      Finset.sum_congr rfl fun j _ ↦ by rw [playPrefix_eq_playGame, playGame_fst, playGame_snd]
    exact hcongr.trans
      (Fin.sum_univ_eq_sum_range (fun k ↦ honestFrac (gameHonest f a k) (gameAdv f a k) i) t)

/-- Free2Shard DSA allocation rule choosing weights proportional to the target shortfall
`u_i = (γ - r̄_i)^+`, falling back to `uniformAlloc K γ` when every shard meets target `γ`. -/
noncomputable def f2sChoose (K : ℕ) (_hK : 0 < K) (γ : ℝ) (t : ℕ)
    (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) : Fin K → ℝ :=
  let u := shortfallVec γ (histAvgFrac t hist)
  let S := ∑ i : Fin K, u i
  if 0 < S then fun i ↦ γ * (u i / S) else uniformAlloc K γ

theorem f2sChoose_def (K : ℕ) (hK : 0 < K) (γ : ℝ) (t : ℕ)
    (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) :
    f2sChoose K hK γ t hist =
      let u := shortfallVec γ (histAvgFrac t hist)
      let S := ∑ i : Fin K, u i
      if 0 < S then fun i ↦ γ * (u i / S) else uniformAlloc K γ := by
  unfold f2sChoose; rfl

@[simp]
theorem f2sChoose_apply (K : ℕ) (hK : 0 < K) (γ : ℝ) (t : ℕ)
    (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) (i : Fin K) :
    f2sChoose K hK γ t hist i =
      let u := shortfallVec γ (histAvgFrac t hist)
      let S := ∑ j : Fin K, u j
      if 0 < S then γ * (u i / S) else uniformAlloc K γ i := by
  rw [f2sChoose_def]; dsimp only; split_ifs <;> rfl

theorem f2sChoose_of_pos {K : ℕ} (hK : 0 < K) {γ : ℝ} {t : ℕ}
    {hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)}
    (hS : 0 < ∑ i : Fin K, shortfallVec γ (histAvgFrac t hist) i) :
    f2sChoose K hK γ t hist = fun i ↦ γ * (shortfallVec γ (histAvgFrac t hist) i /
      ∑ j : Fin K, shortfallVec γ (histAvgFrac t hist) j) := by
  rw [f2sChoose_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hS h

theorem f2sChoose_of_nonpos {K : ℕ} (hK : 0 < K) {γ : ℝ} {t : ℕ}
    {hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)}
    (hS : ∑ i : Fin K, shortfallVec γ (histAvgFrac t hist) i ≤ 0) :
    f2sChoose K hK γ t hist = uniformAlloc K γ := by
  rw [f2sChoose_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hS.not_gt

/-- Every allocation chosen by `f2sChoose` is a valid honest allocation when `0 ≤ γ`. -/
theorem f2sChoose_valid {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ)
    (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) :
    IsHonestAlloc K γ (f2sChoose K hK γ t hist) := by
  let u := shortfallVec γ (histAvgFrac t hist)
  let S := ∑ i : Fin K, u i
  by_cases hS : 0 < S
  · rw [f2sChoose_of_pos hK hS, isHonestAlloc_iff]
    refine ⟨fun i ↦ mul_nonneg hγ (div_nonneg (shortfallVec_nonneg γ _ i) hS.le), ?_⟩
    have hsum : ∑ i : Fin K, γ * (u i / S) = (γ / S) * ∑ i : Fin K, u i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    exact hsum.trans (div_mul_cancel₀ γ hS.ne')
  · rw [f2sChoose_of_nonpos hK (not_lt.mp hS)]; exact isHonestAlloc_uniformAlloc hK hγ

/-- The Free2Shard DSA honest policy (`eqn:main_policy`) packaged as an `HonestPolicy K γ`. -/
noncomputable def f2sPolicy (K : ℕ) (hK : 0 < K) (γ : ℝ) (hγ : 0 ≤ γ) : HonestPolicy K γ where
  choose := f2sChoose K hK γ
  valid := f2sChoose_valid hK hγ

@[simp]
theorem f2sPolicy_choose (K : ℕ) (hK : 0 < K) (γ : ℝ) (hγ : 0 ≤ γ) (t : ℕ)
    (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) :
    (f2sPolicy K hK γ hγ).choose t hist = f2sChoose K hK γ t hist := by
  unfold f2sPolicy; rfl

theorem f2sPolicy_histAvgFrac_eq {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 ≤ γ)
    (a : AdvStrategy K β) (t : ℕ) :
    histAvgFrac t (playPrefix (f2sPolicy K hK γ hγ) a t) =
      gameAvgFrac (f2sPolicy K hK γ hγ) a t :=
  histAvgFrac_playPrefix_eq (f2sPolicy K hK γ hγ) a t

theorem f2sPolicy_gameHonest_eq_of_pos {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 ≤ γ)
    (a : AdvStrategy K β) (t : ℕ)
    (hS : 0 < ∑ i : Fin K, shortfallVec γ (gameAvgFrac (f2sPolicy K hK γ hγ) a t) i) :
    let f := f2sPolicy K hK γ hγ
    let u := shortfallVec γ (gameAvgFrac f a t)
    gameHonest f a t = fun i ↦ γ * (u i / ∑ j : Fin K, u j) := by
  intro f u
  have hS' : 0 < ∑ i : Fin K, shortfallVec γ (histAvgFrac t (playPrefix f a t)) i := by
    dsimp only [f]; rwa [f2sPolicy_histAvgFrac_eq]
  dsimp only [f, u]
  rw [gameHonest_eq, f2sPolicy_choose, f2sChoose_of_pos hK hS', f2sPolicy_histAvgFrac_eq]

/-! ### Hyperplane separation (`eq:hyperplane-sep`) -/

/-- Blackwell hyperplane separation inequality (`eq:hyperplane-sep`): for any nonnegative vector
`u` and sub-adversarial allocation `b` with `γ + β ≤ 1`, `γ * ∑ u_i ≤ ∑ u_i * r_i`. -/
theorem f2s_hyperplane_sep {K : ℕ} {γ β : ℝ} (hγ : 0 < γ) (hsum : γ + β ≤ 1)
    (u : Fin K → ℝ) (hu : ∀ i, 0 ≤ u i) {b : Fin K → ℝ} (hb : IsSubAdvAlloc K β b) :
    let S := ∑ i : Fin K, u i
    let g := if 0 < S then fun i ↦ γ * (u i / S) else uniformAlloc K γ
    γ * S ≤ ∑ i : Fin K, u i * honestFrac g b i := by
  intro S g
  by_cases hS : 0 < S
  · have hg_eq : g = fun i ↦ γ * (u i / S) := ite_eq_left_iff.mpr fun h ↦ absurd hS h
    have hg_nonneg : ∀ i, 0 ≤ g i := fun i ↦ by
      rw [hg_eq]; exact mul_nonneg hγ.le (div_nonneg (hu i) hS.le)
    have hg_sum : ∑ i : Fin K, g i = γ := by
      rw [hg_eq]
      have h : ∑ i : Fin K, γ * (u i / S) = (γ / S) * ∑ i : Fin K, u i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      exact h.trans (div_mul_cancel₀ γ hS.ne')
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
      (fun i ↦ √(u i * honestFrac g b i)) (fun i ↦ √(g i + b i))
    have hprod_eq : ∀ i : Fin K,
        √(u i * honestFrac g b i) * √(g i + b i) = √(γ / S) * u i := fun i ↦ by
      rw [← Real.sqrt_mul (mul_nonneg (hu i) (honestFrac_nonneg (hg_nonneg i) (hb.nonneg i)))]
      rcases eq_or_lt_of_le (hu i) with hui0 | huipos
      · simp [← hui0]
      · have hgi_pos : 0 < g i := by rw [hg_eq]; positivity
        have hden_ne : g i + b i ≠ 0 := (add_pos_of_pos_of_nonneg hgi_pos (hb.nonneg i)).ne'
        rw [honestFrac_apply, mul_assoc, div_mul_cancel₀ _ hden_ne, hg_eq]
        rw [show u i * (γ * (u i / S)) = (γ / S) * (u i) ^ 2 by ring,
          Real.sqrt_mul (div_nonneg hγ.le hS.le), Real.sqrt_sq (hu i)]
    have hlhs : (∑ i : Fin K, √(u i * honestFrac g b i) * √(g i + b i)) ^ 2 = γ * S := by
      simp_rw [hprod_eq, ← Finset.mul_sum]
      change (√(γ / S) * S) ^ 2 = γ * S
      rw [mul_pow, Real.sq_sqrt (div_nonneg hγ.le hS.le)]; field_simp [hS.ne']
    have hsum1 : ∑ i : Fin K, (√(u i * honestFrac g b i)) ^ 2 =
        ∑ i : Fin K, u i * honestFrac g b i := Finset.sum_congr rfl fun i _ ↦
      Real.sq_sqrt (mul_nonneg (hu i) (honestFrac_nonneg (hg_nonneg i) (hb.nonneg i)))
    have hsum2 : ∑ i : Fin K, (√(g i + b i)) ^ 2 ≤ 1 := by
      have hsq : ∑ i : Fin K, (√(g i + b i)) ^ 2 = ∑ i : Fin K, (g i + b i) :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (add_nonneg (hg_nonneg i) (hb.nonneg i))
      rw [hsq, Finset.sum_add_distrib, hg_sum]; linarith [hb.sum_le]
    have hnonneg1 : 0 ≤ ∑ i : Fin K, u i * honestFrac g b i := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hu i) (honestFrac_nonneg (hg_nonneg i) (hb.nonneg i))
    rw [hlhs, hsum1] at hcs
    exact hcs.trans ((mul_le_mul_of_nonneg_left hsum2 hnonneg1).trans_eq (mul_one _))
  · have hS0 : S = 0 := le_antisymm (not_lt.mp hS) (Finset.sum_nonneg fun i _ ↦ hu i)
    have hu0 : ∀ i : Fin K, u i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hu j).mp hS0 i (Finset.mem_univ i)
    simp [hS0, hu0]

/-- Hyperplane separation specialized to a round of `f2sPolicy`. -/
theorem f2sPolicy_hyperplane_sep {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ)
    (hsum : γ + β ≤ 1) (a : AdvStrategy K β) (t : ℕ) :
    let f := f2sPolicy K hK γ hγ.le
    let u := shortfallVec γ (gameAvgFrac f a t)
    γ * ∑ i : Fin K, u i ≤
      ∑ i : Fin K, u i * honestFrac (gameHonest f a t) (gameAdv f a t) i := by
  intro f u
  have hsep := f2s_hyperplane_sep hγ hsum u (shortfallVec_nonneg γ _)
    (gameAdv_valid f a t).isSubAdvAlloc
  have hgh : gameHonest f a t =
      if 0 < ∑ i : Fin K, u i then fun i ↦ γ * (u i / ∑ j : Fin K, u j)
      else uniformAlloc K γ := by
    rw [gameHonest_eq, f2sPolicy_choose, f2sChoose_def, f2sPolicy_histAvgFrac_eq]
  rwa [hgh]

/-! ### Counterexample to `dynamicSA.tex:173` -/

/-- Counterexample refuting the intermediate bound `‖r(t+1) - π_{C_γ}(t)‖^2 ≤ γ^2 * K`:
at `K = 2, γ = 1/4, β = 3/4, t = 0` against an adversary concentrating all power on shard `1`,
shard `0` has `r_0(1) = 1`, yielding `‖r(1) - π_{C_γ}(0)‖^2 > (1/4)^2 * 2`. -/
theorem erratum_tfp_norm_sq_bound_false :
    ∃ a : AdvStrategy 2 (3 / 4),
      let f := f2sPolicy 2 (by decide) (1 / 4) (by norm_num)
      let r1 := WithLp.toLp 2 (fun i ↦ honestFrac (gameHonest f a 0) (gameAdv f a 0) i)
      let pi0 := projTargetSet 2 (1 / 4) (WithLp.toLp 2 (gameAvgFrac f a 0))
      gameAvgFrac f a 0 = (fun _ ↦ 0) ∧
        (∀ i : Fin 2, pi0 i = 1 / 4) ∧
        honestFrac (gameHonest f a 0) (gameAdv f a 0) 0 = 1 ∧
        (1 / 4 : ℝ) ^ 2 * 2 < ‖r1 - pi0‖ ^ 2 := by
  let a : AdvStrategy 2 (3 / 4) :=
    { choose := fun _ _ _ i ↦ if i = 1 then 3 / 4 else 0
      valid := fun _ _ _ ↦ by
        rw [isAdvAlloc_iff]; exact ⟨fun i ↦ by fin_cases i <;> norm_num, by simp⟩ }
  refine ⟨a, ?_⟩
  dsimp only
  let f := f2sPolicy 2 (by decide) (1 / 4) (by norm_num)
  let r1 := WithLp.toLp 2 (fun i ↦ honestFrac (gameHonest f a 0) (gameAdv f a 0) i)
  let pi0 := projTargetSet 2 (1 / 4) (WithLp.toLp 2 (gameAvgFrac f a 0))
  have havg0 : gameAvgFrac f a 0 = fun _ ↦ 0 := by ext i; simp [gameAvgFrac_apply]
  have hpi0 : ∀ i : Fin 2, pi0 i = 1 / 4 := fun i ↦ by
    simp only [pi0, projTargetSet_apply, havg0]; norm_num
  have hu0 : ∀ i : Fin 2, shortfallVec (1 / 4) (gameAvgFrac f a 0) i = 1 / 4 := fun i ↦ by
    simp [shortfallVec_apply, havg0]
  have hS0 : (∑ i : Fin 2, shortfallVec (1 / 4) (gameAvgFrac f a 0) i) = 1 / 2 := by
    rw [Fin.sum_univ_two, hu0 0, hu0 1]; norm_num
  have hg0 : gameHonest f a 0 0 = 1 / 8 := by
    rw [f2sPolicy_gameHonest_eq_of_pos (by decide) (by norm_num) a 0 (by rw [hS0]; norm_num)]
    dsimp only; rw [hu0 0, hS0]; norm_num
  have hb0 : gameAdv f a 0 0 = 0 := by rw [gameAdv_eq]; simp [a]
  have hr10 : honestFrac (gameHonest f a 0) (gameAdv f a 0) 0 = 1 := by
    rw [honestFrac_apply, hg0, hb0]; norm_num
  refine ⟨havg0, hpi0, hr10, ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm0 : (9 / 16 : ℝ) ≤ (r1 0 - pi0 0) ^ 2 := by
    have hr1_0 : r1 0 = 1 := hr10
    rw [hr1_0, hpi0 0]; norm_num
  have hle : (r1 0 - pi0 0) ^ 2 ≤ ∑ i : Fin 2, (r1 i - pi0 i) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (r1 i - pi0 i)) (Finset.mem_univ (0 : Fin 2))
  have hsum_eq :
      ∑ i : Fin 2, ((WithLp.toLp 2 (fun j ↦ honestFrac (gameHonest f a 0) (gameAdv f a 0) j) -
        projTargetSet 2 (1 / 4) (WithLp.toLp 2 (gameAvgFrac f a 0))) i) ^ 2 =
      ∑ i : Fin 2, (r1 i - pi0 i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [PiLp.sub_apply, r1, pi0, f]
  linarith

/-! ### Repaired coordinatewise + Cauchy-Schwarz step bound -/

/-- Repaired separating inequality on positive-shortfall shards:
`∑_{r_i ≤ γ, u_i > 0} u_i (γ - r_i) ≤ ∑_{r_j > γ, u_j > 0} u_j min(r_j - γ, γ(1 - γ))`. -/
theorem f2s_step_separating_ineq {K : ℕ} {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (_hβ : 0 ≤ β) (hsum : γ + β ≤ 1) (u : Fin K → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hS : 0 < ∑ i : Fin K, u i) {b : Fin K → ℝ} (hb : IsSubAdvAlloc K β b) :
    let S := ∑ i : Fin K, u i
    let g := fun i ↦ γ * (u i / S)
    let r := fun i ↦ honestFrac g b i
    ∑ i ∈ Finset.univ.filter (fun i ↦ r i ≤ γ ∧ 0 < u i), u i * (γ - r i) ≤
      ∑ j ∈ Finset.univ.filter (fun j ↦ γ < r j ∧ 0 < u j),
        u j * min (r j - γ) (γ * (1 - γ)) := by
  intro S g r
  have hg_nonneg : ∀ i, 0 ≤ g i := fun i ↦ mul_nonneg hγ.le (div_nonneg (hu i) hS.le)
  have hg_pos : ∀ {i}, 0 < u i → 0 < g i := fun hui ↦ by dsimp [g]; positivity
  have hg_sum : ∑ i : Fin K, g i = γ := by
    have h : ∑ i : Fin K, g i = (γ / S) * ∑ i : Fin K, u i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by dsimp [g]; ring
    exact h.trans (div_mul_cancel₀ γ hS.ne')
  let U := Finset.univ.filter (fun i : Fin K ↦ 0 < u i)
  let T := U.filter (fun i ↦ r i - γ ≤ γ * (1 - γ))
  let B := U.filter (fun i ↦ γ * (1 - γ) < r i - γ)
  have hTB_eq_U : ∀ φ : Fin K → ℝ, ∑ i ∈ T, φ i + ∑ i ∈ B, φ i = ∑ i ∈ U, φ i := fun φ ↦ by
    have hB : B = U.filter (fun i ↦ ¬ (r i - γ ≤ γ * (1 - γ))) :=
      Finset.filter_congr fun i _ ↦ not_le.symm
    rw [hB]; exact Finset.sum_filter_add_sum_filter_not U (fun i ↦ r i - γ ≤ γ * (1 - γ)) φ
  have hg_U : ∑ i ∈ U, g i = γ := by
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ ¬ (0 < u i)), g i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [g, le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hu i)]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K))
      (fun i ↦ 0 < u i) g
    change ∑ i ∈ U, g i + ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (0 < u i)), g i =
      ∑ i : Fin K, g i at hsplit
    linarith [hsplit, hg_sum, hzero]
  let G_T := ∑ i ∈ T, g i
  let G_B := ∑ i ∈ B, g i
  have hG_TB : G_T + G_B = γ := (hTB_eq_U g).trans hg_U
  have hG_T_nonneg : 0 ≤ G_T := Finset.sum_nonneg fun i _ ↦ hg_nonneg i
  have hG_B_nonneg : 0 ≤ G_B := Finset.sum_nonneg fun i _ ↦ hg_nonneg i
  have hG_T_le : G_T ≤ γ := by linarith
  have h1mγ : 0 ≤ γ * (1 - γ) := mul_nonneg hγ.le (sub_nonneg.mpr hγ1)
  have hT_ineq : ∑ i ∈ T, g i * (γ - r i) ≤ γ * (1 - γ) * G_B := by
    by_cases hT_empty : T = ∅
    · simp only [hT_empty, Finset.sum_empty]; exact mul_nonneg h1mγ hG_B_nonneg
    · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hT_empty
      have hi0_U : 0 < u i0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi0).1).2
      have hG_T_pos : 0 < G_T :=
        lt_of_lt_of_le (hg_pos hi0_U) (Finset.single_le_sum (fun i _ ↦ hg_nonneg i) hi0)
      have hden_pos : 0 < G_T + (1 - γ) := by linarith
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun i ↦ √(g i * r i)) (fun i ↦ √(g i + b i))
      have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦ honestFrac_nonneg (hg_nonneg i) (hb.nonneg i)
      have hprod : ∀ i ∈ T, √(g i * r i) * √(g i + b i) = g i := fun i hi ↦ by
        have hui : 0 < u i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hden : g i + b i ≠ 0 := (add_pos_of_pos_of_nonneg (hg_pos hui) (hb.nonneg i)).ne'
        rw [← Real.sqrt_mul (mul_nonneg (hg_nonneg i) (hr_nonneg i))]
        have hgr : g i * r i * (g i + b i) = (g i) ^ 2 := by
          dsimp [r]; rw [honestFrac_apply, mul_assoc, div_mul_cancel₀ _ hden, sq]
        rw [hgr, Real.sqrt_sq (hg_nonneg i)]
      have hcs_lhs : (∑ i ∈ T, √(g i * r i) * √(g i + b i)) ^ 2 = G_T ^ 2 := by
        congr 1; exact Finset.sum_congr rfl hprod
      have hcs_r1 : ∑ i ∈ T, (√(g i * r i)) ^ 2 = ∑ i ∈ T, g i * r i :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (mul_nonneg (hg_nonneg i) (hr_nonneg i))
      have hcs_r2 : ∑ i ∈ T, (√(g i + b i)) ^ 2 ≤ G_T + (1 - γ) := by
        have hsq : ∑ i ∈ T, (√(g i + b i)) ^ 2 = ∑ i ∈ T, (g i + b i) :=
          Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (add_nonneg (hg_nonneg i) (hb.nonneg i))
        have hb_T : ∑ i ∈ T, b i ≤ β :=
          (Finset.sum_le_univ_sum_of_nonneg hb.nonneg).trans hb.sum_le
        rw [hsq, Finset.sum_add_distrib]; linarith
      have hgr_nonneg : 0 ≤ ∑ i ∈ T, g i * r i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg_nonneg i) (hr_nonneg i)
      rw [hcs_lhs, hcs_r1] at hcs
      have hGT_sq : G_T ^ 2 ≤ (∑ i ∈ T, g i * r i) * (G_T + (1 - γ)) :=
        hcs.trans (mul_le_mul_of_nonneg_left hcs_r2 hgr_nonneg)
      have hsum_split : ∑ i ∈ T, g i * (γ - r i) = γ * G_T - ∑ i ∈ T, g i * r i := by
        dsimp [G_T]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hkey : (G_T + (1 - γ)) * ∑ i ∈ T, g i * (γ - r i) ≤
          (G_T + (1 - γ)) * (γ * (1 - γ) * G_B) := by
        have h1 : (G_T + (1 - γ)) * (γ * G_T - ∑ i ∈ T, g i * r i) ≤
            (G_T + (1 - γ)) * (γ * G_T) - G_T ^ 2 := by nlinarith
        have h2 : (G_T + (1 - γ)) * (γ * G_T) - G_T ^ 2 = G_T * (1 - γ) * G_B := by
          rw [show G_B = γ - G_T by linarith]; ring
        have h3 : G_T * (1 - γ) * G_B ≤ (γ * (G_T + (1 - γ))) * (1 - γ) * G_B := by
          have hGT_le : G_T ≤ γ * (G_T + (1 - γ)) := by nlinarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hGT_le (sub_nonneg.mpr hγ1)) hG_B_nonneg
        rw [hsum_split]; linarith
      exact le_of_mul_le_mul_left hkey hden_pos
  have hT_split :
      ∑ i ∈ T, g i * (γ - r i) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ r i ≤ γ ∧ 0 < u i), g i * (γ - r i) -
          ∑ j ∈ U.filter (fun j ↦ γ < r j ∧ r j - γ ≤ γ * (1 - γ)), g j * (r j - γ) := by
    have hSplus : T.filter (fun i ↦ r i ≤ γ) =
        Finset.univ.filter (fun i ↦ r i ≤ γ ∧ 0 < u i) := by
      ext i; simp only [T, U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hu_i, _⟩, hr_i⟩ ↦ ⟨hr_i, hu_i⟩, fun ⟨hr_i, hu_i⟩ ↦ ⟨⟨hu_i, by linarith⟩, hr_i⟩⟩
    have hA : T.filter (fun i ↦ ¬ (r i ≤ γ)) =
        U.filter (fun j ↦ γ < r j ∧ r j - γ ≤ γ * (1 - γ)) := by
      ext i; simp only [T, U, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; tauto
    have hsplit := Finset.sum_filter_add_sum_filter_not T (fun i ↦ r i ≤ γ)
      (fun i ↦ g i * (γ - r i))
    rw [hSplus, hA] at hsplit
    have hneg : ∑ j ∈ U.filter (fun j ↦ γ < r j ∧ r j - γ ≤ γ * (1 - γ)), g j * (γ - r j) =
        - ∑ j ∈ U.filter (fun j ↦ γ < r j ∧ r j - γ ≤ γ * (1 - γ)), g j * (r j - γ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hg_ineq :
      ∑ i ∈ Finset.univ.filter (fun i ↦ r i ≤ γ ∧ 0 < u i), g i * (γ - r i) ≤
        ∑ j ∈ Finset.univ.filter (fun j ↦ γ < r j ∧ 0 < u j),
          g j * min (r j - γ) (γ * (1 - γ)) := by
    have hA_eq :
        ∑ j ∈ U.filter (fun j ↦ γ < r j ∧ r j - γ ≤ γ * (1 - γ)), g j * (r j - γ) =
          ∑ j ∈ U.filter (fun j ↦ γ < r j ∧ r j - γ ≤ γ * (1 - γ)),
            g j * min (r j - γ) (γ * (1 - γ)) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [min_eq_left (Finset.mem_filter.mp hj).2.2]
    have hB_eq : ∑ j ∈ B, g j * (γ * (1 - γ)) =
        ∑ j ∈ B, g j * min (r j - γ) (γ * (1 - γ)) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [min_eq_right (Finset.mem_filter.mp hj).2.le]
    have hAB_eq :
        ∑ j ∈ U.filter (fun j ↦ γ < r j ∧ r j - γ ≤ γ * (1 - γ)),
            g j * min (r j - γ) (γ * (1 - γ)) +
          ∑ j ∈ B, g j * min (r j - γ) (γ * (1 - γ)) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ γ < r j ∧ 0 < u j),
          g j * min (r j - γ) (γ * (1 - γ)) := by
      let Ugt := U.filter (fun j ↦ γ < r j)
      have hUgt1 : Ugt.filter (fun j ↦ r j - γ ≤ γ * (1 - γ)) =
          U.filter (fun j ↦ γ < r j ∧ r j - γ ≤ γ * (1 - γ)) := by
        dsimp only [Ugt]; rw [Finset.filter_filter]
      have hUgt2 : Ugt.filter (fun j ↦ ¬ (r j - γ ≤ γ * (1 - γ))) = B := by
        ext j; simp only [Ugt, B, U, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact ⟨fun ⟨⟨hu_j, _⟩, hlt⟩ ↦ ⟨hu_j, hlt⟩, fun ⟨hu_j, hlt⟩ ↦ ⟨⟨hu_j, by linarith⟩, hlt⟩⟩
      have hUgt3 : Ugt = Finset.univ.filter (fun j ↦ γ < r j ∧ 0 < u j) := by
        ext j; simp only [Ugt, U, Finset.mem_filter, Finset.mem_univ, true_and]; exact And.comm
      rw [← hUgt1, ← hUgt2, ← hUgt3]
      exact Finset.sum_filter_add_sum_filter_not Ugt (fun j ↦ r j - γ ≤ γ * (1 - γ))
        (fun j ↦ g j * min (r j - γ) (γ * (1 - γ)))
    have hGB_mul : γ * (1 - γ) * G_B = ∑ j ∈ B, g j * (γ * (1 - γ)) := by
      dsimp [G_B]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith [hT_ineq, hT_split, hA_eq, hB_eq, hAB_eq, hGB_mul]
  have hmul := mul_le_mul_of_nonneg_left hg_ineq (div_nonneg hS.le hγ.le)
  change (S / γ) * _ ≤ (S / γ) * _ at hmul
  have hscale : ∀ (s : Finset (Fin K)) (φ : Fin K → ℝ),
      (S / γ) * ∑ i ∈ s, g i * φ i = ∑ i ∈ s, u i * φ i := fun s φ ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hS_ne : S ≠ 0 := hS.ne'; dsimp [g, S] at hS_ne ⊢; field_simp [hγ.ne', hS_ne]
  rwa [hscale, hscale] at hmul

private theorem coord_step_zero {γ rbar_t rbar_next r : ℝ} {t : ℕ}
    (hγ : 0 ≤ γ) (ht : ((t + 1 : ℕ) : ℝ) * rbar_next = (t : ℝ) * rbar_t + r)
    (hr : 0 ≤ r) (hu0 : max (γ - rbar_t) 0 = 0) :
    ((t + 1 : ℝ) * max (γ - rbar_next) 0) ^ 2 - ((t : ℝ) * max (γ - rbar_t) 0) ^ 2 ≤ γ ^ 2 := by
  have hrbar : γ - rbar_t ≤ 0 := max_eq_right_iff.mp hu0
  have hnext : (t + 1 : ℝ) * (γ - rbar_next) = (t : ℝ) * (γ - rbar_t) + (γ - r) := by
    push_cast at ht ⊢; linarith
  have hle_γ : (t + 1 : ℝ) * (γ - rbar_next) ≤ γ := by
    have h1 : (t : ℝ) * (γ - rbar_t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg t) hrbar
    linarith
  have hnext_le : (t + 1 : ℝ) * max (γ - rbar_next) 0 ≤ γ := by
    rw [mul_max_of_nonneg (γ - rbar_next) 0 (by positivity), mul_zero]
    exact max_le hle_γ hγ
  have hnext_nonneg : 0 ≤ (t + 1 : ℝ) * max (γ - rbar_next) 0 := by positivity
  rw [hu0, mul_zero]
  have hsq : ((t + 1 : ℝ) * max (γ - rbar_next) 0) ^ 2 ≤ γ ^ 2 := sq_le_sq' (by linarith) hnext_le
  linarith

private theorem coord_step_le {γ rbar_t rbar_next r : ℝ} {t : ℕ}
    (ht : ((t + 1 : ℕ) : ℝ) * rbar_next = (t : ℝ) * rbar_t + r)
    (hr0 : 0 ≤ r) (hrγ : r ≤ γ) (hu_pos : 0 < max (γ - rbar_t) 0) :
    ((t + 1 : ℝ) * max (γ - rbar_next) 0) ^ 2 - ((t : ℝ) * max (γ - rbar_t) 0) ^ 2 ≤
      2 * (t : ℝ) * max (γ - rbar_t) 0 * (γ - r) + γ ^ 2 := by
  have hu_eq : max (γ - rbar_t) 0 = γ - rbar_t := max_eq_left (by
    by_contra hlt; rw [max_eq_right (le_of_not_ge hlt)] at hu_pos; exact lt_irrefl 0 hu_pos)
  have hnext_eq : (t + 1 : ℝ) * (γ - rbar_next) = (t : ℝ) * max (γ - rbar_t) 0 + (γ - r) := by
    rw [hu_eq]; push_cast at ht ⊢; linarith
  have hnext_nonneg : 0 ≤ (t + 1 : ℝ) * (γ - rbar_next) := by
    rw [hnext_eq]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg t) hu_pos.le) (sub_nonneg.mpr hrγ)
  have hmax : (t + 1 : ℝ) * max (γ - rbar_next) 0 = (t : ℝ) * max (γ - rbar_t) 0 + (γ - r) := by
    rw [mul_max_of_nonneg (γ - rbar_next) 0 (by positivity), mul_zero,
      max_eq_left hnext_nonneg, hnext_eq]
  have hsq : (γ - r) ^ 2 ≤ γ ^ 2 := sq_le_sq' (by linarith) (by linarith)
  rw [hmax]
  have hring : ((t : ℝ) * max (γ - rbar_t) 0 + (γ - r)) ^ 2 -
      ((t : ℝ) * max (γ - rbar_t) 0) ^ 2 =
      2 * (t : ℝ) * max (γ - rbar_t) 0 * (γ - r) + (γ - r) ^ 2 := by ring
  linarith

private theorem coord_step_gt {γ rbar_t rbar_next r : ℝ} {t : ℕ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : ((t + 1 : ℕ) : ℝ) * rbar_next = (t : ℝ) * rbar_t + r)
    (hγr : γ < r) (hu_pos : 0 < max (γ - rbar_t) 0) :
    ((t + 1 : ℝ) * max (γ - rbar_next) 0) ^ 2 - ((t : ℝ) * max (γ - rbar_t) 0) ^ 2 ≤
      -2 * (t : ℝ) * max (γ - rbar_t) 0 * min (r - γ) (γ * (1 - γ)) + γ ^ 2 := by
  have hu_eq : max (γ - rbar_t) 0 = γ - rbar_t := max_eq_left (by
    by_contra hlt; rw [max_eq_right (le_of_not_ge hlt)] at hu_pos; exact lt_irrefl 0 hu_pos)
  let z := (t : ℝ) * max (γ - rbar_t) 0
  let d := r - γ
  let m := min d (γ * (1 - γ))
  have hz : 0 ≤ z := mul_nonneg (Nat.cast_nonneg t) hu_pos.le
  have hm0 : 0 ≤ m := le_min (sub_nonneg.mpr hγr.le) (mul_nonneg hγ (sub_nonneg.mpr hγ1))
  have hmd : m ≤ d := min_le_left _ _
  have hmγ : m ≤ γ := (min_le_right _ _).trans (mul_le_of_le_one_right hγ (by linarith))
  have hnext_eq : (t + 1 : ℝ) * (γ - rbar_next) = z - d := by
    dsimp [z, d]; rw [hu_eq]; push_cast at ht ⊢; linarith
  rw [mul_max_of_nonneg (γ - rbar_next) 0 (by positivity), mul_zero, hnext_eq]
  have hbound : (max (z - d) 0) ^ 2 - z ^ 2 ≤ -2 * z * m + γ ^ 2 := by
    by_cases hzd : 0 ≤ z - d
    · rw [max_eq_left hzd]
      have hsq1 : (z - d) ^ 2 ≤ (z - m) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have hsq2 : m ^ 2 ≤ γ ^ 2 := sq_le_sq' (by linarith) hmγ
      nlinarith
    · rw [max_eq_right (not_le.mp hzd).le]
      have h2 : 2 * z * m ≤ 2 * z * γ := mul_le_mul_of_nonneg_left hmγ (by linarith)
      have hsq : 0 ≤ (z - γ) ^ 2 := sq_nonneg _
      nlinarith
  have hzm : -2 * z * m = -2 * (t : ℝ) * max (γ - rbar_t) 0 * min (r - γ) (γ * (1 - γ)) := by
    dsimp [z, m]; ring
  have hzz : ((t : ℝ) * max (γ - rbar_t) 0) ^ 2 = z ^ 2 := rfl
  linarith

/-- Repaired squared-distance step inequality:
`(t + 1)^2 d_{t+1}^2 - t^2 d_t^2 ≤ γ^2 * K`. -/
theorem f2s_distSq_step_le {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : 0 ≤ β) (hsum : γ + β ≤ 1) (t : ℕ) (a : AdvStrategy K β) :
    let f := f2sPolicy K hK γ hγ.le
    ((t + 1 : ℝ) ^ 2) * distSqTargetSet K γ (gameAvgFrac f a (t + 1)) -
        (t : ℝ) ^ 2 * distSqTargetSet K γ (gameAvgFrac f a t) ≤
      γ ^ 2 * (K : ℝ) := by
  intro f
  let rbar_t := gameAvgFrac f a t
  let rbar_next := gameAvgFrac f a (t + 1)
  let u := shortfallVec γ rbar_t
  let u_next := shortfallVec γ rbar_next
  let r := fun i ↦ honestFrac (gameHonest f a t) (gameAdv f a t) i
  have hrbar_t_le : ∀ i, rbar_t i ≤ 1 := fun i ↦
    avgHonestFrac_le_one (fun j ↦ (gameHonest_valid f a j).nonneg i)
      (fun j ↦ (gameAdv_valid f a j).nonneg i) t
  have hrbar_next_le : ∀ i, rbar_next i ≤ 1 := fun i ↦
    avgHonestFrac_le_one (fun j ↦ (gameHonest_valid f a j).nonneg i)
      (fun j ↦ (gameAdv_valid f a j).nonneg i) (t + 1)
  rw [distSqTargetSet_eq_sum_sq_shortfall hγ1 hrbar_next_le,
    distSqTargetSet_eq_sum_sq_shortfall hγ1 hrbar_t_le, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hsum_eq : ∑ i : Fin K, ((t + 1 : ℝ) ^ 2 * (u_next i) ^ 2 - (t : ℝ) ^ 2 * (u i) ^ 2) =
      ∑ i : Fin K, (((t + 1 : ℝ) * u_next i) ^ 2 - ((t : ℝ) * u i) ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  change ∑ i : Fin K, ((t + 1 : ℝ) ^ 2 * (u_next i) ^ 2 - (t : ℝ) ^ 2 * (u i) ^ 2) ≤
    γ ^ 2 * (K : ℝ)
  rw [hsum_eq]
  have hrec : ∀ i : Fin K, ((t + 1 : ℕ) : ℝ) * rbar_next i = (t : ℝ) * rbar_t i + r i := fun i ↦
    avgHonestFrac_succ_rec (gameHonest f a) (gameAdv f a) t i
  have hr_nonneg : ∀ i : Fin K, 0 ≤ r i := fun i ↦
    honestFrac_nonneg ((gameHonest_valid f a t).nonneg i) ((gameAdv_valid f a t).nonneg i)
  let S := ∑ i : Fin K, u i
  by_cases hS : 0 < S
  · have hg_eq : gameHonest f a t = fun i ↦ γ * (u i / S) :=
      f2sPolicy_gameHonest_eq_of_pos hK hγ.le a t hS
    have hsep := f2s_step_separating_ineq hγ hγ1 hβ hsum u (shortfallVec_nonneg γ rbar_t) hS
      (gameAdv_valid f a t).isSubAdvAlloc
    have hr_i :
        ∀ i, honestFrac (fun j ↦ γ * (u j / ∑ k : Fin K, u k)) (gameAdv f a t) i = r i :=
      fun i ↦ by dsimp only [r]; rw [hg_eq]
    dsimp only at hsep; simp only [hr_i] at hsep
    let Z := Finset.univ.filter (fun i : Fin K ↦ u i = 0)
    let U := Finset.univ.filter (fun i : Fin K ↦ 0 < u i)
    let Splus := Finset.univ.filter (fun i : Fin K ↦ r i ≤ γ ∧ 0 < u i)
    let Sminus := Finset.univ.filter (fun j : Fin K ↦ γ < r j ∧ 0 < u j)
    have hU_eq : Finset.univ.filter (fun i : Fin K ↦ ¬ (u i = 0)) = U :=
      Finset.filter_congr fun i _ ↦
        ⟨fun h ↦ lt_of_le_of_ne (shortfallVec_nonneg γ rbar_t i) (Ne.symm h), fun h ↦ h.ne'⟩
    have hZ_le : ∑ i ∈ Z, (((t + 1 : ℝ) * u_next i) ^ 2 - ((t : ℝ) * u i) ^ 2) ≤
        ∑ _i ∈ Z, γ ^ 2 := Finset.sum_le_sum fun i hi ↦
      coord_step_zero hγ.le (hrec i) (hr_nonneg i) (Finset.mem_filter.mp hi).2
    have hSp_le : ∑ i ∈ Splus, (((t + 1 : ℝ) * u_next i) ^ 2 - ((t : ℝ) * u i) ^ 2) ≤
        2 * (t : ℝ) * ∑ i ∈ Splus, u i * (γ - r i) + ∑ _i ∈ Splus, γ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hcoord : ((t + 1 : ℝ) * u_next i) ^ 2 - ((t : ℝ) * u i) ^ 2 ≤
          2 * (t : ℝ) * u i * (γ - r i) + γ ^ 2 := by
        simpa only [u, u_next, shortfallVec_apply] using
          coord_step_le (hrec i) (hr_nonneg i) hi'.1 hi'.2
      linarith [show 2 * (t : ℝ) * (u i * (γ - r i)) = 2 * (t : ℝ) * u i * (γ - r i) by ring]
    have hSm_le : ∑ j ∈ Sminus, (((t + 1 : ℝ) * u_next j) ^ 2 - ((t : ℝ) * u j) ^ 2) ≤
        -2 * (t : ℝ) * ∑ j ∈ Sminus, u j * min (r j - γ) (γ * (1 - γ)) +
          ∑ _j ∈ Sminus, γ ^ 2 := by
      have hneg_mul : -2 * (t : ℝ) * ∑ j ∈ Sminus, u j * min (r j - γ) (γ * (1 - γ)) =
          ∑ j ∈ Sminus, -2 * (t : ℝ) * u j * min (r j - γ) (γ * (1 - γ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hneg_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).2
      exact coord_step_gt hγ.le hγ1 (hrec j) hj'.1 hj'.2
    have hU_split : ∀ φ : Fin K → ℝ, ∑ i ∈ Splus, φ i + ∑ j ∈ Sminus, φ j = ∑ i ∈ U, φ i :=
      fun φ ↦ by
        have h1 : U.filter (fun i ↦ r i ≤ γ) = Splus := by
          dsimp only [U, Splus]; rw [Finset.filter_filter]; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
        have h2 : U.filter (fun i ↦ ¬ (r i ≤ γ)) = Sminus := by
          dsimp only [U, Sminus]; rw [Finset.filter_filter]; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, and_comm]
        rw [← h1, ← h2]; exact Finset.sum_filter_add_sum_filter_not U (fun i ↦ r i ≤ γ) φ
    have hAll_split : ∀ φ : Fin K → ℝ,
        ∑ i ∈ Z, φ i + (∑ i ∈ Splus, φ i + ∑ j ∈ Sminus, φ j) = ∑ i : Fin K, φ i := fun φ ↦ by
      rw [hU_split, ← hU_eq]; exact Finset.sum_filter_add_sum_filter_not Finset.univ _ φ
    have hLHS_eq := hAll_split (fun i ↦ ((t + 1 : ℝ) * u_next i) ^ 2 - ((t : ℝ) * u i) ^ 2)
    have hRHS_eq := hAll_split (fun _ ↦ γ ^ 2)
    have hγK : ∑ _i : Fin K, γ ^ 2 = γ ^ 2 * (K : ℝ) := by simp [mul_comm]
    have h2t_nonneg : 0 ≤ 2 * (t : ℝ) := by positivity
    have hcancel : 2 * (t : ℝ) * ∑ i ∈ Splus, u i * (γ - r i) +
        -2 * (t : ℝ) * ∑ j ∈ Sminus, u j * min (r j - γ) (γ * (1 - γ)) ≤ 0 := by nlinarith
    linarith
  · have hS0 : S = 0 :=
      le_antisymm (not_lt.mp hS) (Finset.sum_nonneg fun i _ ↦ shortfallVec_nonneg γ rbar_t i)
    have hu0 : ∀ i : Fin K, u i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ shortfallVec_nonneg γ rbar_t j).mp hS0 i
        (Finset.mem_univ i)
    have hsum_le : ∑ i : Fin K, (((t + 1 : ℝ) * u_next i) ^ 2 - ((t : ℝ) * u i) ^ 2) ≤
        ∑ _i : Fin K, γ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ coord_step_zero hγ.le (hrec i) (hr_nonneg i) (hu0 i)
    exact hsum_le.trans_eq (by simp [mul_comm])

/-! ### Main theorem `thm:tfp` and threshold corollaries (`dynamicSA.tex:97-105`) -/

/-- Telescoped squared-distance bound for `f2sPolicy` over `T` rounds. -/
theorem f2s_sq_mul_distSq_le {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : 0 ≤ β) (hsum : γ + β ≤ 1) (T : ℕ) (a : AdvStrategy K β) :
    let f := f2sPolicy K hK γ hγ.le
    ((T : ℝ) ^ 2) * distSqTargetSet K γ (gameAvgFrac f a T) ≤ γ ^ 2 * (K : ℝ) * (T : ℝ) := by
  induction T with
  | zero => simp
  | succ t ih =>
    have hstep := f2s_distSq_step_le hK hγ hγ1 hβ hsum t a
    rw [show ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 by push_cast; rfl]; linarith

/-- Distance-squared convergence rate `d_T^2 ≤ γ^2 * K / T` for `f2sPolicy`. -/
theorem f2s_distSq_le {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : 0 ≤ β) (hsum : γ + β ≤ 1) {T : ℕ} (hT : 0 < T) (a : AdvStrategy K β) :
    let f := f2sPolicy K hK γ hγ.le
    distSqTargetSet K γ (gameAvgFrac f a T) ≤ γ ^ 2 * (K : ℝ) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [le_div_iff₀ hTpos]
  have hmul := f2s_sq_mul_distSq_le hK hγ hγ1 hβ hsum T a
  have h1 : distSqTargetSet K γ (gameAvgFrac (f2sPolicy K hK γ hγ.le) a T) * (T : ℝ) * (T : ℝ) ≤
      γ ^ 2 * (K : ℝ) * (T : ℝ) := by
    linarith [show distSqTargetSet K γ (gameAvgFrac (f2sPolicy K hK γ hγ.le) a T) * (T : ℝ) *
      (T : ℝ) = ((T : ℝ) ^ 2) * distSqTargetSet K γ (gameAvgFrac (f2sPolicy K hK γ hγ.le) a T) by
        ring]
  exact le_of_mul_le_mul_right h1 hTpos

/-- Main theorem `thm:tfp`: against any adaptive adversary `AdvStrategy`,
`f2sPolicy` guarantees `ψ_{f_t^{F2S}}(T) ≥ γ * (1 - √(K / T))`. -/
theorem thm_tfp {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : 0 ≤ β) (hsum : γ + β ≤ 1) {T : ℕ} (hT : 0 < T) :
    γ * (1 - √((K : ℝ) / (T : ℝ))) ≤
      policyWorstCaseValue hK β (f2sPolicy K hK γ hγ.le) T := by
  let f := f2sPolicy K hK γ hγ.le
  rw [le_policyWorstCaseValue_iff hK hβ f T]; intro a
  have hr_le : ∀ i, gameAvgFrac f a T i ≤ 1 := fun i ↦ avgHonestFrac_le_one
    (fun j ↦ (gameHonest_valid f a j).nonneg i) (fun j ↦ (gameAdv_valid f a j).nonneg i) T
  have hshort := shortfall_le_sqrt_distSq hK hγ1 hr_le
  have hdist := Real.sqrt_le_sqrt (f2s_distSq_le hK hγ hγ1 hβ hsum hT a)
  have hsqrt_eq : √(γ ^ 2 * (K : ℝ) / (T : ℝ)) = γ * √((K : ℝ) / (T : ℝ)) := by
    rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le]
  have hle : γ - gameWorstAvgFrac hK f a T ≤ γ * √((K : ℝ) / (T : ℝ)) := by
    rw [← hsqrt_eq]; exact hshort.trans hdist
  linarith

/-- Sharp horizon threshold corollary: `T ≥ K / (1 - c)^2` suffices for `ψ_{f_t^{F2S}}(T) ≥ c * γ`
for every `c < 1`. -/
theorem thm_tfp_threshold {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : 0 ≤ β) (hsum : γ + β ≤ 1) {c : ℝ} (hc : c < 1) {T : ℕ}
    (hT_bound : (K : ℝ) / (1 - c) ^ 2 ≤ (T : ℝ)) :
    c * γ ≤ policyWorstCaseValue hK β (f2sPolicy K hK γ hγ.le) T := by
  have h1mc : 0 < 1 - c := sub_pos.mpr hc
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hTr_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_bound
  have hT : 0 < T := Nat.cast_pos.mp hTr_pos
  have hKT_le : (K : ℝ) / (T : ℝ) ≤ (1 - c) ^ 2 := by
    rw [div_le_iff₀ hTr_pos]
    linarith [(div_le_iff₀ (sq_pos_of_pos h1mc)).mp hT_bound]
  have hsqrt_le : √((K : ℝ) / (T : ℝ)) ≤ 1 - c :=
    (Real.sqrt_le_sqrt hKT_le).trans_eq (Real.sqrt_sq h1mc.le)
  have htfp := thm_tfp hK hγ hγ1 hβ hsum hT
  have hmul : c * γ ≤ γ * (1 - √((K : ℝ) / (T : ℝ))) := by
    rw [mul_comm γ]; exact mul_le_mul_of_nonneg_right (by linarith) hγ.le
  exact hmul.trans htfp

/-- Paper-statement horizon threshold corollary: when
`T > K / ((1 - c)^2 * γ^2)`, `ψ_{f_t^{F2S}}(T) ≥ c * γ`. -/
theorem thm_tfp_threshold_paper {K : ℕ} (hK : 0 < K) {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : 0 ≤ β) (hsum : γ + β ≤ 1) {c : ℝ} (hc : c < 1) {T : ℕ}
    (hT_bound : (K : ℝ) / ((1 - c) ^ 2 * γ ^ 2) < (T : ℝ)) :
    c * γ ≤ policyWorstCaseValue hK β (f2sPolicy K hK γ hγ.le) T := by
  have h1mc : 0 < 1 - c := sub_pos.mpr hc
  have hden_le : (1 - c) ^ 2 * γ ^ 2 ≤ (1 - c) ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  have hle : (K : ℝ) / (1 - c) ^ 2 ≤ (K : ℝ) / ((1 - c) ^ 2 * γ ^ 2) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg K)
      (mul_pos (sq_pos_of_pos h1mc) (sq_pos_of_pos hγ)) hden_le
  exact thm_tfp_threshold hK hγ hγ1 hβ hsum hc (hle.trans hT_bound.le)

/-! ### Non-vacuity witness -/

/-- Joint non-vacuity witness for `f2sPolicy` and `thm_tfp` at `(K = 2, γ = 1/2, β = 1/2, T = 9)`:
all standing hypotheses hold and `0 < policyWorstCaseValue ≤ gameWorstAvgFrac < 1`. -/
theorem f2s_nonempty :
    ∃ (K T : ℕ) (hK : 0 < K) (γ β : ℝ) (hγ : 0 ≤ γ) (f : HonestPolicy K γ)
      (a : AdvStrategy K β),
      0 < γ ∧ γ ≤ 1 ∧ 0 < β ∧ γ + β = 1 ∧ 0 < T ∧
      f = f2sPolicy K hK γ hγ ∧
      0 < policyWorstCaseValue hK β f T ∧
      policyWorstCaseValue hK β f T ≤ gameWorstAvgFrac hK f a T ∧
      gameWorstAvgFrac hK f a T < 1 := by
  have hK : 0 < (2 : ℕ) := by decide
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  let f := f2sPolicy 2 hK (1 / 2) hγ.le
  let a := uniformAdvStrategy 2 hK (1 / 2) hβ.le
  refine ⟨2, 9, hK, 1 / 2, 1 / 2, hγ.le, f, a, hγ, by norm_num, hβ, by norm_num, by decide, rfl,
    ?_, policyWorstCaseValue_le_game hK f a 9, ?_⟩
  · have htfp := thm_tfp hK hγ (by norm_num) hβ.le (by norm_num) (T := 9) (by decide)
    have hsqrt : √((2 : ℝ) / (9 : ℕ)) < 1 / 2 := by
      rw [show ((9 : ℕ) : ℝ) = 9 by norm_num]
      exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact (by nlinarith : (0 : ℝ) < (1 / 2 : ℝ) * (1 - √((2 : ℝ) / (9 : ℕ)))).trans_le htfp
  · exact (gameWorstAvgFrac_le_one hK f a 9).lt_of_ne (by
      have h0 : honestFrac (gameHonest f a 0) (gameAdv f a 0) 0 = 1 / 2 := by
        have havg0 : gameAvgFrac f a 0 = fun _ ↦ 0 := by ext i; simp [gameAvgFrac_apply]
        have hu0 : ∀ i : Fin 2, shortfallVec (1 / 2) (gameAvgFrac f a 0) i = 1 / 2 := fun i ↦ by
          simp [shortfallVec_apply, havg0]
        have hS0 : 0 < ∑ i : Fin 2, shortfallVec (1 / 2) (gameAvgFrac f a 0) i := by
          rw [Fin.sum_univ_two, hu0 0, hu0 1]; norm_num
        have hg0 : gameHonest f a 0 0 = 1 / 4 := by
          rw [f2sPolicy_gameHonest_eq_of_pos hK hγ.le a 0 hS0]
          dsimp only; rw [Fin.sum_univ_two, hu0 0, hu0 1]; norm_num
        have hb0 : gameAdv f a 0 0 = 1 / 4 := by rw [gameAdv_eq]; simp [a]; norm_num
        rw [honestFrac_apply, hg0, hb0]; norm_num
      have hr_le : ∀ t, honestFrac (gameHonest f a t) (gameAdv f a t) 0 ≤ 1 := fun t ↦
        honestFrac_le_one ((gameHonest_valid f a t).nonneg 0) ((gameAdv_valid f a t).nonneg 0)
      have hsum_lt :
          ∑ t ∈ Finset.range 9, honestFrac (gameHonest f a t) (gameAdv f a t) 0 < 9 := by
        have hsplit : ∑ t ∈ Finset.range 9, honestFrac (gameHonest f a t) (gameAdv f a t) 0 =
            honestFrac (gameHonest f a 0) (gameAdv f a 0) 0 + ∑ k ∈ Finset.range 8,
              honestFrac (gameHonest f a (1 + k)) (gameAdv f a (1 + k)) 0 := by
          rw [show (9 : ℕ) = 1 + 8 by decide, Finset.sum_range_add, Finset.sum_range_one]
        have htail : ∑ k ∈ Finset.range 8,
            honestFrac (gameHonest f a (1 + k)) (gameAdv f a (1 + k)) 0 ≤ 8 :=
          (Finset.sum_le_sum fun k _ ↦ hr_le (1 + k)).trans_eq (by simp)
        linarith
      have havg_lt : gameAvgFrac f a 9 0 < 1 := by
        rw [gameAvgFrac_apply, avgHonestFrac_apply, show ((9 : ℕ) : ℝ) = 9 by norm_num,
          div_lt_one (by norm_num)]
        exact hsum_lt
      exact ((worstAvgFrac_le hK (gameAvgFrac f a 9) 0).trans_lt havg_lt).ne)

end Papers.arxiv_2005_09610
