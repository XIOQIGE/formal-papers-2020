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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import all Papers.arxiv_2005_09610.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple Dynamic Self-Allocation Policy and Performance Bounds (`thm:dsa1`)

Formalizes the simple dynamic self-allocation (DSA) policy from Section 3.1 (`dynamicSA.tex`) and
its lower and upper bounds from Appendix A (`proofs.tex`) of `arXiv:2005.09610v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Policy and envelope**: `simpleDSAChoose`, `simpleDSAPolicy` (`eq:simpledynamic`),
  `dsaLower` ($\gamma/(2K)$), and `dsaUpper` ($\gamma/2 + \gamma/(2K)$).
- **Lower bound (`thm:dsa1`)**: `simpleDSA_bad_run_bound`, `dsaGoodBlockLen`,
  `simpleDSA_lower_bound_finite`, `simpleDSA_lower_bound_log_finite`, `simpleDSA_lower_bound_half`
  ($0.14 / \log_2(3K)$), and `simpleDSA_lower_bound_asymptotic` ($\Omega(1 / \log K)$).
- **Upper bound (`thm:dsa1`, repaired)**: `cyclicShardZeroAdv`, `simpleDSA_upper_bound_finite`,
  and `simpleDSA_upper_bound_asymptotic` ($O(\log \log K / \log K)$).
- **Discrepancy witnesses and non-vacuity**: `erratum_dsa1_comparison_false` (`proofs.tex:41`),
  `erratum_dsa1_reset_zero_false` (`proofs.tex:49`), and `simpleDSA_nonempty`.

## Main declarations

- `Papers.arxiv_2005_09610.dsaLower`, `dsaUpper`, `simpleDSAChoose`, `simpleDSAPolicy`.
- `Papers.arxiv_2005_09610.simpleDSA_lower_bound_finite`, `simpleDSA_lower_bound_half`,
  `simpleDSA_lower_bound_asymptotic`.
- `Papers.arxiv_2005_09610.cyclicShardZeroAdv`, `simpleDSA_upper_bound_finite`,
  `simpleDSA_upper_bound_asymptotic`.
- `Papers.arxiv_2005_09610.erratum_dsa1_comparison_false`, `erratum_dsa1_reset_zero_false`,
  `simpleDSA_nonempty`.

## Source correspondence & formalization notes

- Source: `dynamicSA.tex:59-72`, `eq:simpledynamic`, `thm:dsa1`; `proofs.tex:5-61`.
- `proofs.tex:41`: `(γ/(6β)) a_{t-1} + γ/(6K) + (γ a_t)/(3β) + γ/(3K) ≤ b_{t-1} + a_t` fails when
  `γ > 3β`; witnessed at `γ = 9/10, β = 1/10, K = 3, a_{t-1} = 0, a_t = 1/10`.
- `proofs.tex:49`: lists `0` as the reset value of `b_t`, whereas `dsaLower K γ ≤ b_t` holds.
-/

public section

namespace Papers.arxiv_2005_09610

open scoped BigOperators

private theorem playGame_snd {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) : (playGame f a t).2 = gameAdv f a t :=
  rfl

/-! ### Simple DSA policy and pointwise envelope (`eq:simpledynamic`) -/

/-- Lower envelope `l = γ / (2K)` of the simple DSA honest allocation per shard. -/
noncomputable def dsaLower (K : ℕ) (γ : ℝ) : ℝ := γ / (2 * (K : ℝ))

theorem dsaLower_def (K : ℕ) (γ : ℝ) : dsaLower K γ = γ / (2 * (K : ℝ)) := by
  unfold dsaLower; rfl

theorem dsaLower_nonneg (K : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ dsaLower K γ := by
  rw [dsaLower_def]; positivity

theorem dsaLower_pos {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ) : 0 < dsaLower K γ := by
  rw [dsaLower_def]; positivity

/-- Upper envelope `u = γ / 2 + γ / (2K)` of the simple DSA honest allocation per shard. -/
noncomputable def dsaUpper (K : ℕ) (γ : ℝ) : ℝ := γ / 2 + γ / (2 * (K : ℝ))

theorem dsaUpper_def (K : ℕ) (γ : ℝ) : dsaUpper K γ = γ / 2 + γ / (2 * (K : ℝ)) := by
  unfold dsaUpper; rfl

theorem dsaLower_le_uniform {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ) :
    dsaLower K γ ≤ γ / (K : ℝ) := by
  rw [dsaLower_def]
  exact div_le_div_of_nonneg_left hγ (Nat.cast_pos.mpr hK) (by linarith)

theorem uniform_le_dsaUpper {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ) :
    γ / (K : ℝ) ≤ dsaUpper K γ := by
  rw [dsaUpper_def]; have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hhalf := div_le_div_of_nonneg_left hγ zero_lt_two (by linarith : (2 : ℝ) ≤ 2 * (K : ℝ))
  linarith [show γ / (K : ℝ) = γ / (2 * (K : ℝ)) + γ / (2 * (K : ℝ)) by ring]

theorem dsaUpper_div_dsaLower {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ) :
    dsaUpper K γ / dsaLower K γ = (K : ℝ) + 1 := by
  rw [dsaUpper_def, dsaLower_def]
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'; have hγ0 := hγ.ne'; field_simp

/-- Next-round allocation map for the simple DSA policy (`eq:simpledynamic`), falling back to
`uniformAlloc K γ` off the adversarial simplex so validity holds universally. -/
noncomputable def simpleDSAChoose (K : ℕ) (γ β : ℝ) :
    (t : ℕ) → (Fin t → (Fin K → ℝ) × (Fin K → ℝ)) → (Fin K → ℝ)
  | 0, _ => uniformAlloc K γ
  | k + 1, hist =>
    let b_prev := (hist (Fin.last k)).2
    @ite _ (IsAdvAlloc K β b_prev) (Classical.propDecidable _)
      (fun i ↦ (γ / (2 * β)) * b_prev i + γ / (2 * (K : ℝ))) (uniformAlloc K γ)

@[simp]
theorem simpleDSAChoose_zero (K : ℕ) (γ β : ℝ)
    (hist : Fin 0 → (Fin K → ℝ) × (Fin K → ℝ)) :
    simpleDSAChoose K γ β 0 hist = uniformAlloc K γ := by unfold simpleDSAChoose; rfl

theorem simpleDSAChoose_succ_of_valid {K : ℕ} {γ β : ℝ} {k : ℕ}
    {hist : Fin (k + 1) → (Fin K → ℝ) × (Fin K → ℝ)}
    (hb : IsAdvAlloc K β (hist (Fin.last k)).2) :
    simpleDSAChoose K γ β (k + 1) hist =
      fun i ↦ (γ / (2 * β)) * (hist (Fin.last k)).2 i + γ / (2 * (K : ℝ)) := by
  classical
  unfold simpleDSAChoose
  change (if IsAdvAlloc K β (hist (Fin.last k)).2 then _ else _) = _
  exact ite_eq_left_iff.mpr fun h ↦ absurd hb h

theorem simpleDSAChoose_succ_of_not_valid {K : ℕ} {γ β : ℝ} {k : ℕ}
    {hist : Fin (k + 1) → (Fin K → ℝ) × (Fin K → ℝ)}
    (hb : ¬ IsAdvAlloc K β (hist (Fin.last k)).2) :
    simpleDSAChoose K γ β (k + 1) hist = uniformAlloc K γ := by
  classical
  unfold simpleDSAChoose
  change (if IsAdvAlloc K β (hist (Fin.last k)).2 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hb

private theorem isHonestAlloc_simpleDSAChoose {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ)
    {β : ℝ} (hβ : 0 < β) (t : ℕ) (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) :
    IsHonestAlloc K γ (simpleDSAChoose K γ β t hist) := by
  classical
  cases t with
  | zero => rw [simpleDSAChoose_zero]; exact isHonestAlloc_uniformAlloc hK hγ
  | succ k =>
    by_cases hb : IsAdvAlloc K β (hist (Fin.last k)).2
    · rw [simpleDSAChoose_succ_of_valid hb]
      refine ⟨fun i ↦ by have := hb.nonneg i; positivity, ?_⟩
      have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'; have hβ0 := hβ.ne'
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hb.sum_eq, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      field_simp; ring
    · rw [simpleDSAChoose_succ_of_not_valid hb]; exact isHonestAlloc_uniformAlloc hK hγ

/-- The simple DSA honest policy (`eq:simpledynamic`) packaged as an `HonestPolicy K γ`. -/
noncomputable def simpleDSAPolicy (K : ℕ) (hK : 0 < K) (γ : ℝ) (hγ : 0 ≤ γ)
    (β : ℝ) (hβ : 0 < β) : HonestPolicy K γ where
  choose := simpleDSAChoose K γ β
  valid := isHonestAlloc_simpleDSAChoose hK hγ hβ

@[simp]
theorem simpleDSAPolicy_choose (K : ℕ) (hK : 0 < K) (γ : ℝ) (hγ : 0 ≤ γ)
    (β : ℝ) (hβ : 0 < β) (t : ℕ) (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) :
    (simpleDSAPolicy K hK γ hγ β hβ).choose t hist = simpleDSAChoose K γ β t hist := by
  unfold simpleDSAPolicy; rfl

theorem simpleDSA_gameHonest_zero {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ)
    {β : ℝ} (hβ : 0 < β) (a : AdvStrategy K β) :
    gameHonest (simpleDSAPolicy K hK γ hγ β hβ) a 0 = uniformAlloc K γ := by
  rw [gameHonest_eq, simpleDSAPolicy_choose, simpleDSAChoose_zero]

theorem simpleDSA_gameHonest_succ {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ)
    {β : ℝ} (hβ : 0 < β) (a : AdvStrategy K β) (t : ℕ) (i : Fin K) :
    gameHonest (simpleDSAPolicy K hK γ hγ β hβ) a (t + 1) i =
      (γ / (2 * β)) * gameAdv (simpleDSAPolicy K hK γ hγ β hβ) a t i + γ / (2 * (K : ℝ)) := by
  let f := simpleDSAPolicy K hK γ hγ β hβ
  have hlast : (playPrefix f a (t + 1) (Fin.last t)).2 = gameAdv f a t := by
    rw [playPrefix_succ_last, playGame_snd]
  have hval : IsAdvAlloc K β (playPrefix f a (t + 1) (Fin.last t)).2 :=
    hlast ▸ gameAdv_valid f a t
  rw [gameHonest_eq, simpleDSAPolicy_choose, simpleDSAChoose_succ_of_valid hval, hlast]

theorem simpleDSA_dsaLower_le_gameHonest {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ)
    {β : ℝ} (hβ : 0 < β) (a : AdvStrategy K β) (t : ℕ) (i : Fin K) :
    dsaLower K γ ≤ gameHonest (simpleDSAPolicy K hK γ hγ β hβ) a t i := by
  cases t with
  | zero => rw [simpleDSA_gameHonest_zero, uniformAlloc_apply]; exact dsaLower_le_uniform hK hγ
  | succ k =>
    rw [simpleDSA_gameHonest_succ, dsaLower_def]
    have ha := (gameAdv_valid (simpleDSAPolicy K hK γ hγ β hβ) a k).nonneg i
    linarith [show 0 ≤ (γ / (2 * β)) * gameAdv (simpleDSAPolicy K hK γ hγ β hβ) a k i by
      positivity]

theorem simpleDSA_gameHonest_le_dsaUpper {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ)
    {β : ℝ} (hβ : 0 < β) (a : AdvStrategy K β) (t : ℕ) (i : Fin K) :
    gameHonest (simpleDSAPolicy K hK γ hγ β hβ) a t i ≤ dsaUpper K γ := by
  cases t with
  | zero => rw [simpleDSA_gameHonest_zero, uniformAlloc_apply]; exact uniform_le_dsaUpper hK hγ
  | succ k =>
    rw [simpleDSA_gameHonest_succ, dsaUpper_def]
    have ha := (gameAdv_valid (simpleDSAPolicy K hK γ hγ β hβ) a k).le_total i
    have hmul := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ γ / (2 * β))
    have hsimp : (γ / (2 * β)) * β = γ / 2 := by have := hβ.ne'; field_simp
    linarith

/-! ### Lower bound of `thm:dsa1` (`proofs.tex:8-34`) -/

private theorem simpleDSA_adv_eq_sub {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) (a : AdvStrategy K β) (t : ℕ) (i : Fin K) :
    gameAdv (simpleDSAPolicy K hK γ hγ.le β hβ) a t i =
      (2 * β / γ) * gameHonest (simpleDSAPolicy K hK γ hγ.le β hβ) a (t + 1) i -
        β / (K : ℝ) := by
  rw [simpleDSA_gameHonest_succ]
  have hγ0 := hγ.ne'; have hβ0 := hβ.ne'
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'; field_simp; ring

theorem simpleDSA_honestFrac_ge {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) (a : AdvStrategy K β) (t : ℕ) (i : Fin K) :
    let f := simpleDSAPolicy K hK γ hγ.le β hβ
    let b := fun s ↦ gameHonest f a s i
    let ω := 2 * β / γ
    b t / (b t + ω * b (t + 1)) ≤ honestFrac (gameHonest f a t) (gameAdv f a t) i := by
  intro f b ω; rw [honestFrac_apply]
  have ha_le : gameAdv f a t i ≤ ω * b (t + 1) := by
    rw [simpleDSA_adv_eq_sub hK hγ hβ a t i]; linarith [show 0 ≤ β / (K : ℝ) by positivity]
  exact honestFrac_antitone_right ((gameHonest_valid f a t).nonneg i)
    ((gameAdv_valid f a t).nonneg i) ha_le

private theorem simpleDSA_bad_step_growth {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) (a : AdvStrategy K β) {g : ℝ} (hg0 : 0 < g) {t : ℕ} {i : Fin K}
    (hbad : honestFrac (gameHonest (simpleDSAPolicy K hK γ hγ.le β hβ) a t)
      (gameAdv (simpleDSAPolicy K hK γ hγ.le β hβ) a t) i < g) :
    ((1 - g) / ((2 * β / γ) * g)) * gameHonest (simpleDSAPolicy K hK γ hγ.le β hβ) a t i ≤
      gameHonest (simpleDSAPolicy K hK γ hγ.le β hβ) a (t + 1) i := by
  let f := simpleDSAPolicy K hK γ hγ.le β hβ
  have hlt := ((simpleDSA_honestFrac_ge hK hγ hβ a t i).trans_lt hbad).le
  have hb0 := (dsaLower_pos hK hγ).trans_le (simpleDSA_dsaLower_le_gameHonest hK hγ.le hβ a t i)
  have hb1 := (gameHonest_valid f a (t + 1)).nonneg i
  rw [div_le_iff₀ (by positivity)] at hlt
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

theorem simpleDSA_bad_run_bound {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) (a : AdvStrategy K β) {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    {t₀ τ : ℕ} {i : Fin K}
    (hrun : ∀ m < τ, honestFrac (gameHonest (simpleDSAPolicy K hK γ hγ.le β hβ) a (t₀ + m))
      (gameAdv (simpleDSAPolicy K hK γ hγ.le β hβ) a (t₀ + m)) i < g) :
    ((1 - g) / ((2 * β / γ) * g)) ^ τ ≤ (K : ℝ) + 1 := by
  let f := simpleDSAPolicy K hK γ hγ.le β hβ
  let r := (1 - g) / ((2 * β / γ) * g)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hg1.le) (by positivity)
  have hstep : ∀ k ≤ τ, r ^ k * gameHonest f a t₀ i ≤ gameHonest f a (t₀ + k) i := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hgrow := simpleDSA_bad_step_growth hK hγ hβ a hg0 (hrun k (Nat.lt_of_succ_le hk))
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) hr0).trans
        (by simpa [Nat.add_assoc] using hgrow)
  have hprod : r ^ τ * dsaLower K γ ≤ dsaUpper K γ :=
    (mul_le_mul_of_nonneg_left (simpleDSA_dsaLower_le_gameHonest hK hγ.le hβ a t₀ i)
      (pow_nonneg hr0 τ)).trans
      ((hstep τ le_rfl).trans (simpleDSA_gameHonest_le_dsaUpper hK hγ.le hβ a (t₀ + τ) i))
  rw [← dsaUpper_div_dsaLower hK hγ]; exact (le_div_iff₀ (dsaLower_pos hK hγ)).mpr hprod

/-- Block length `M = ⌊log(K + 1) / log r⌋ + 1` guaranteeing at least one `g`-good round per
block of `M` consecutive rounds whenever `1 < r`. -/
noncomputable def dsaGoodBlockLen (K : ℕ) (r : ℝ) : ℕ :=
  Nat.floor (Real.log ((K : ℝ) + 1) / Real.log r) + 1

theorem dsaGoodBlockLen_def (K : ℕ) (r : ℝ) :
    dsaGoodBlockLen K r = Nat.floor (Real.log ((K : ℝ) + 1) / Real.log r) + 1 := by
  unfold dsaGoodBlockLen; rfl

theorem dsaGoodBlockLen_pos (K : ℕ) (r : ℝ) : 0 < dsaGoodBlockLen K r := by
  rw [dsaGoodBlockLen_def]; omega

theorem lt_pow_dsaGoodBlockLen {K : ℕ} (hK : 0 < K) {r : ℝ} (hr : 1 < r) :
    (K : ℝ) + 1 < r ^ dsaGoodBlockLen K r := by
  rw [dsaGoodBlockLen_def]
  have hlt : Real.log ((K : ℝ) + 1) / Real.log r <
      ((Nat.floor (Real.log ((K : ℝ) + 1) / Real.log r) + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hmul := (div_lt_iff₀ (Real.log_pos hr)).mp hlt; rw [← Real.log_pow] at hmul
  exact (Real.log_lt_log_iff (by positivity) (pow_pos (zero_lt_one.trans hr) _)).mp hmul

private theorem ratio_gt_one_of_lt {ω g : ℝ} (hω : 0 < ω) (hg0 : 0 < g)
    (hg : g < 1 / (1 + ω)) : 1 < (1 - g) / (ω * g) := by
  rw [one_lt_div (mul_pos hω hg0)]; linarith [(lt_div_iff₀ (by linarith : 0 < 1 + ω)).mp hg]

theorem simpleDSA_exists_good_in_block {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) (a : AdvStrategy K β) {g : ℝ} (hg0 : 0 < g)
    (hg : g < 1 / (1 + 2 * β / γ)) (t₀ : ℕ) (i : Fin K) :
    let r := (1 - g) / ((2 * β / γ) * g)
    ∃ m < dsaGoodBlockLen K r,
      g ≤ honestFrac (gameHonest (simpleDSAPolicy K hK γ hγ.le β hβ) a (t₀ + m))
        (gameAdv (simpleDSAPolicy K hK γ hγ.le β hβ) a (t₀ + m)) i := by
  intro r; by_contra hnone; push Not at hnone
  have hω : 0 < 2 * β / γ := by positivity
  have hr1 := ratio_gt_one_of_lt hω hg0 hg
  have hg1 : g < 1 := hg.trans_le (div_le_self zero_le_one (by linarith))
  linarith [simpleDSA_bad_run_bound hK hγ hβ a hg0 hg1 hnone, lt_pow_dsaGoodBlockLen hK hr1]

theorem simpleDSA_lower_bound_finite {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) {g : ℝ} (hg0 : 0 < g) (hg : g < 1 / (1 + 2 * β / γ)) (T : ℕ) :
    let M := dsaGoodBlockLen K ((1 - g) / ((2 * β / γ) * g))
    ((T / M : ℕ) : ℝ) * g / (T : ℝ) ≤
      policyWorstCaseValue hK β (simpleDSAPolicy K hK γ hγ.le β hβ) T := by
  intro M; let f := simpleDSAPolicy K hK γ hγ.le β hβ
  rw [le_policyWorstCaseValue_iff hK hβ.le f T]; intro a
  rw [gameWorstAvgFrac_def, le_worstAvgFrac_iff]; intro i
  rw [gameAvgFrac_apply, avgHonestFrac_apply]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg T)
  have hsplit : ∀ k, ∑ t ∈ Finset.range (k * M), honestFrac (gameHonest f a t) (gameAdv f a t) i =
      ∑ j ∈ Finset.range k, ∑ m ∈ Finset.range M,
        honestFrac (gameHonest f a (j * M + m)) (gameAdv f a (j * M + m)) i := fun k ↦ by
    induction k with
    | zero => simp
    | succ k' ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have hblock : ∀ j ∈ Finset.range (T / M), g ≤ ∑ m ∈ Finset.range M,
      honestFrac (gameHonest f a (j * M + m)) (gameAdv f a (j * M + m)) i := fun j _ ↦ by
    obtain ⟨m, hm, hgood⟩ := simpleDSA_exists_good_in_block hK hγ hβ a hg0 hg (j * M) i
    exact hgood.trans (Finset.single_le_sum
      (fun m' _ ↦ honestFrac_nonneg ((gameHonest_valid f a (j * M + m')).nonneg i)
        ((gameAdv_valid f a (j * M + m')).nonneg i)) (Finset.mem_range.mpr hm))
  have h1 : ((T / M : ℕ) : ℝ) * g ≤ ∑ t ∈ Finset.range ((T / M) * M),
      honestFrac (gameHonest f a t) (gameAdv f a t) i := by
    rw [hsplit (T / M)]
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hblock
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.div_mul_le_self T M))
    fun t _ _ ↦ honestFrac_nonneg ((gameHonest_valid f a t).nonneg i)
      ((gameAdv_valid f a t).nonneg i)
  exact h1.trans h2

private theorem div_mul_ge_succ (q : ℕ) {T M : ℕ} (hM : 0 < M) (hqM : (q + 1) * M ≤ T) :
    (q : ℝ) / (((q + 1 : ℕ) : ℝ) * (M : ℝ)) ≤ ((T / M : ℕ) : ℝ) / (T : ℝ) := by
  have hTr : (0 : ℝ) < (T : ℝ) := by exact_mod_cast lt_of_lt_of_le (Nat.mul_pos (by omega) hM) hqM
  rw [div_le_div_iff₀ (by positivity) hTr]
  have hq_le : q + 1 ≤ T / M := (Nat.le_div_iff_mul_le hM).mpr hqM
  have hrem := Nat.mod_lt T hM; have hdiv := (Nat.div_add_mod' T M).symm
  exact_mod_cast (by nlinarith : q * T ≤ (T / M) * ((q + 1) * M))

private theorem inv_dsaGoodBlockLen_ge {K : ℕ} (hK : 0 < K) {r B : ℝ} (hr : 1 < r)
    (hB : r * ((K : ℝ) + 1) ≤ B) :
    Real.log r / Real.log B ≤ 1 / (dsaGoodBlockLen K r : ℝ) := by
  have hlogr := Real.log_pos hr; have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogB : 0 < Real.log B := Real.log_pos (by nlinarith)
  have hM_le : (dsaGoodBlockLen K r : ℝ) ≤ Real.log B / Real.log r := by
    rw [dsaGoodBlockLen_def]; push_cast
    have hfl := Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (K : ℝ) + 1))
      hlogr.le)
    have hmul := Real.log_mul (zero_lt_one.trans hr).ne' (by linarith : (K : ℝ) + 1 ≠ 0)
    have hlog_le := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hB) hlogr.le
    rw [hmul, add_div, div_self hlogr.ne', add_comm] at hlog_le
    linarith
  rw [div_le_div_iff₀ hlogB (Nat.cast_pos.mpr (dsaGoodBlockLen_pos K r)), one_mul]
  exact (mul_le_mul_of_nonneg_left hM_le hlogr.le).trans_eq (mul_div_cancel₀ _ hlogr.ne')

theorem simpleDSA_lower_bound_log_finite {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) {g : ℝ} (hg0 : 0 < g) (hg : g < 1 / (1 + 2 * β / γ))
    {T : ℕ} (hTM : 2 * dsaGoodBlockLen K ((1 - g) / ((2 * β / γ) * g)) ≤ T) :
    let r := (1 - g) / ((2 * β / γ) * g)
    (1 / 2) * (g * Real.log r / Real.log (r * ((K : ℝ) + 1))) ≤
      policyWorstCaseValue hK β (simpleDSAPolicy K hK γ hγ.le β hβ) T := by
  intro r; let M := dsaGoodBlockLen K r
  have hr1 := ratio_gt_one_of_lt (by positivity : 0 < 2 * β / γ) hg0 hg
  have hinv := inv_dsaGoodBlockLen_ge hK hr1 (le_refl (r * ((K : ℝ) + 1)))
  have hhalf := div_mul_ge_succ 1 (dsaGoodBlockLen_pos K r) hTM; push_cast at hhalf
  have h1 := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ g / 2)
  have h2 := mul_le_mul_of_nonneg_left hhalf hg0.le
  have hfin := simpleDSA_lower_bound_finite hK hγ hβ hg0 hg T
  linarith [show (1 / 2 : ℝ) * (g * Real.log r / Real.log (r * ((K : ℝ) + 1))) =
      (g / 2) * (Real.log r / Real.log (r * ((K : ℝ) + 1))) by ring,
    show (g / 2) * (1 / (M : ℝ)) = g * (1 / (2 * (M : ℝ))) by ring,
    show g * (((T / M : ℕ) : ℝ) / (T : ℝ)) = ((T / M : ℕ) : ℝ) * g / (T : ℝ) by ring]

/-- Paper instantiation (`proofs.tex:30-34`): at `β = 1/2, γ = 1/2, g = 1/4`, the guaranteed
honest fraction is at least `0.14 / log_2(3K)` for `T ≥ 25 * dsaGoodBlockLen K (3 / 2)`. -/
theorem simpleDSA_lower_bound_half {K : ℕ} (hK : 0 < K)
    {T : ℕ} (hTM : 25 * dsaGoodBlockLen K (3 / 2) ≤ T) :
    (0.14 : ℝ) / (Real.log (3 * (K : ℝ)) / Real.log 2) ≤
      policyWorstCaseValue hK (1 / 2)
        (simpleDSAPolicy K hK (1 / 2) (by norm_num) (1 / 2) (by norm_num)) T := by
  let M := dsaGoodBlockLen K (3 / 2)
  have hfin := simpleDSA_lower_bound_finite hK (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) T
  rw [show (1 - (1 / 4 : ℝ)) / ((2 * (1 / 2 : ℝ) / (1 / 2 : ℝ)) * (1 / 4 : ℝ)) = 3 / 2 by
    norm_num] at hfin
  have hfrac := div_mul_ge_succ 24 (dsaGoodBlockLen_pos K (3 / 2)) hTM; push_cast at hfrac
  have hlog2 := Real.log_pos one_lt_two; have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog3K : 0 < Real.log (3 * (K : ℝ)) := Real.log_pos (by linarith)
  have hlog_32 : (7 / 12 : ℝ) < Real.log (3 / 2 : ℝ) / Real.log 2 := by
    rw [lt_div_iff₀ hlog2]
    have hlp := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 7 < (3 / 2 : ℝ) ^ 12)
    rw [Real.log_pow, Real.log_pow] at hlp; push_cast at hlp; linarith
  have hinv_M := inv_dsaGoodBlockLen_ge hK (by norm_num : (1 : ℝ) < 3 / 2)
    (by linarith : (3 / 2 : ℝ) * ((K : ℝ) + 1) ≤ 3 * (K : ℝ))
  have hratio : (7 / 12 : ℝ) / (Real.log (3 * (K : ℝ)) / Real.log 2) ≤ 1 / (M : ℝ) :=
    (div_le_div_of_nonneg_right hlog_32.le (div_nonneg hlog3K.le hlog2.le)).trans
      ((by field_simp : (Real.log (3 / 2 : ℝ) / Real.log 2) /
        (Real.log (3 * (K : ℝ)) / Real.log 2) = Real.log (3 / 2 : ℝ) / Real.log (3 * (K : ℝ)))
        ▸ hinv_M)
  have h1 := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 1 / 4 * (24 / 25))
  have h2 := mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 1 / 4)
  linarith [show (0.14 : ℝ) / (Real.log (3 * (K : ℝ)) / Real.log 2) =
      ((1 / 4 : ℝ) * (24 / 25 : ℝ)) * ((7 / 12 : ℝ) / (Real.log (3 * (K : ℝ)) / Real.log 2)) by
      ring,
    show ((1 / 4 : ℝ) * (24 / 25 : ℝ)) * (1 / (M : ℝ)) = (1 / 4 : ℝ) * (24 / (25 * (M : ℝ))) by
      ring,
    show (1 / 4 : ℝ) * (((T / M : ℕ) : ℝ) / (T : ℝ)) = ((T / M : ℕ) : ℝ) * (1 / 4) / (T : ℝ) by
      ring]

/-- Asymptotic `Ω(1 / log K)` lower bound of `thm:dsa1` (`dynamicSA.tex:67`, `proofs.tex:28`). -/
theorem simpleDSA_lower_bound_asymptotic {γ : ℝ} (hγ : 0 < γ) {β : ℝ} (hβ : 0 < β) :
    ∃ c > 0, ∀ (K : ℕ) (hK : 2 ≤ K), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      c / Real.log (K : ℝ) ≤
        policyWorstCaseValue (by omega) β (simpleDSAPolicy K (by omega) γ hγ.le β hβ) T := by
  let ω := 2 * β / γ; let g := 1 / (2 * (1 + ω))
  have hω : 0 < ω := by positivity
  have hg0 : 0 < g := by positivity
  have hlog2 := Real.log_pos one_lt_two
  refine ⟨g * Real.log 2 / 6, by positivity, fun K hK ↦ ?_⟩
  let r := (1 - g) / (ω * g); let M := dsaGoodBlockLen K r
  refine ⟨2 * M, fun T hTM ↦ ?_⟩
  have hKpos : 0 < K := by omega
  have hg : g < 1 / (1 + ω) := by
    dsimp [g]; rw [div_lt_div_iff₀ (by positivity) (by linarith)]; linarith
  have hfin := simpleDSA_lower_bound_finite hKpos hγ hβ hg0 hg T
  have hhalf := div_mul_ge_succ 1 (dsaGoodBlockLen_pos K r) hTM; push_cast at hhalf
  have hr2 : 2 < r := by
    have h1ω : 1 + ω ≠ 0 := by linarith
    have hω0 := hω.ne'; dsimp [r, g]
    rw [show (1 - 1 / (2 * (1 + ω))) / (ω * (1 / (2 * (1 + ω)))) = 2 + 1 / ω by field_simp; ring]
    linarith [one_div_pos.mpr hω]
  have hlogK := Real.log_le_log zero_lt_two (by exact_mod_cast hK : (2 : ℝ) ≤ (K : ℝ))
  have hlogK_pos := hlog2.trans_le hlogK
  have hlogK1_le : Real.log ((K : ℝ) + 1) ≤ 2 * Real.log (K : ℝ) := by
    have hKr : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hle := Real.log_le_log (by positivity) (by nlinarith : (K : ℝ) + 1 ≤ (K : ℝ) ^ 2)
    rw [Real.log_pow] at hle; simpa using hle
  have hM_le : (M : ℝ) ≤ (3 / Real.log 2) * Real.log (K : ℝ) := by
    rw [show (M : ℝ) = (dsaGoodBlockLen K r : ℝ) from rfl, dsaGoodBlockLen_def]; push_cast
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
    have hfl := Nat.floor_le (div_nonneg (Real.log_nonneg hK1)
      (Real.log_pos (one_lt_two.trans hr2)).le)
    have hdiv1 := div_le_div₀ (by positivity) hlogK1_le hlog2 (Real.log_le_log zero_lt_two hr2.le)
    have hdiv2 : (1 : ℝ) ≤ Real.log (K : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogK
    rw [show (3 / Real.log 2) * Real.log (K : ℝ) =
      2 * Real.log (K : ℝ) / Real.log 2 + Real.log (K : ℝ) / Real.log 2 by ring]; linarith
  have hMpos : 0 < (M : ℝ) := Nat.cast_pos.mpr (dsaGoodBlockLen_pos K r)
  have hinv_le : Real.log 2 / (6 * Real.log (K : ℝ)) ≤ 1 / (2 * (M : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_left (by linarith : 2 * (M : ℝ) ≤
      2 * ((3 / Real.log 2) * Real.log (K : ℝ))) hlog2.le).trans_eq
      (by rw [← mul_assoc]; field_simp; ring)
  have h1 := mul_le_mul_of_nonneg_left hinv_le hg0.le
  have h2 := mul_le_mul_of_nonneg_left hhalf hg0.le
  linarith [show (g * Real.log 2 / 6) / Real.log (K : ℝ) =
      g * (Real.log 2 / (6 * Real.log (K : ℝ))) by ring,
    show g * (((T / M : ℕ) : ℝ) / (T : ℝ)) = ((T / M : ℕ) : ℝ) * g / (T : ℝ) by ring]

/-! ### Upper bound of `thm:dsa1` (`proofs.tex:36-61`, repaired) -/

/-- Explicit cyclic shard-`0` adversarial allocation vector at round `t`: resets shard `0` to `0`
(putting `β` on shard `1`) at `t = 0` or `(t - 1) % (τ + 1) = τ`, and otherwise allocates
`(2β/γ)(l * r^(k+1) - l)` to shard `0` and the remainder to shard `1`. -/
noncomputable def cyclicShardZeroStep (K : ℕ) (γ β r : ℝ) (τ t : ℕ) : Fin K → ℝ :=
  match t with
  | 0 => fun i ↦ if i.1 = 1 then β else 0
  | n + 1 =>
    let k := n % (τ + 1)
    if k < τ then
      let x := (2 * β / γ) * (dsaLower K γ * r ^ (k + 1) - dsaLower K γ)
      fun i ↦ if i.1 = 0 then x else if i.1 = 1 then β - x else 0
    else fun i ↦ if i.1 = 1 then β else 0

theorem cyclicShardZeroStep_def (K : ℕ) (γ β r : ℝ) (τ t : ℕ) :
    cyclicShardZeroStep K γ β r τ t =
      match t with
      | 0 => fun i ↦ if i.1 = 1 then β else 0
      | n + 1 =>
        let k := n % (τ + 1)
        if k < τ then
          let x := (2 * β / γ) * (dsaLower K γ * r ^ (k + 1) - dsaLower K γ)
          fun i ↦ if i.1 = 0 then x else if i.1 = 1 then β - x else 0
        else fun i ↦ if i.1 = 1 then β else 0 := by unfold cyclicShardZeroStep; rfl

private theorem sum_ite_val_eq {K k : ℕ} (hk : k < K) (c : ℝ) :
    (∑ i : Fin K, if i.1 = k then c else 0) = c := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro b _ hb; simp [show b.1 ≠ k from fun h ↦ hb (Fin.ext h)]
  · simp

private theorem sum_ite_zero_one_eq {K : ℕ} (hK : 2 ≤ K) (x y : ℝ) :
    (∑ i : Fin K, if i.1 = 0 then x else if i.1 = 1 then y else 0) = x + y := by
  have heq : ∀ i : Fin K, (if i.1 = 0 then x else if i.1 = 1 then y else 0) =
      (if i.1 = 0 then x else 0) + (if i.1 = 1 then y else 0) := fun i ↦ by
    by_cases h0 : i.1 = 0 <;> simp [h0]
  simp_rw [heq, Finset.sum_add_distrib, sum_ite_val_eq (by omega : 0 < K),
    sum_ite_val_eq (by omega : 1 < K)]

theorem isAdvAlloc_cyclicShardZeroStep {K : ℕ} (hK : 2 ≤ K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) {r : ℝ} (hr : 1 ≤ r) {τ : ℕ}
    (hτ : dsaLower K γ * r ^ τ ≤ dsaUpper K γ) (t : ℕ) :
    IsAdvAlloc K β (cyclicShardZeroStep K γ β r τ t) := by
  rw [cyclicShardZeroStep_def]
  cases t with
  | zero => exact ⟨fun i ↦ by dsimp only; split_ifs <;> linarith, sum_ite_val_eq (by omega) β⟩
  | succ n =>
    dsimp only; split_ifs with hk
    · have hl := dsaLower_pos (by omega : 0 < K) hγ
      have hpow1 : 1 ≤ r ^ (n % (τ + 1) + 1) := one_le_pow₀ hr
      have hx0 : 0 ≤ (2 * β / γ) * (dsaLower K γ * r ^ (n % (τ + 1) + 1) - dsaLower K γ) :=
        mul_nonneg (by positivity) (by nlinarith)
      have hxβ : (2 * β / γ) * (dsaLower K γ * r ^ (n % (τ + 1) + 1) - dsaLower K γ) ≤ β := by
        have hle_u := (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hr (by omega : n % (τ + 1) + 1 ≤ τ)) hl.le).trans hτ
        rw [dsaUpper_def, dsaLower_def] at hle_u
        have hmul := mul_le_mul_of_nonneg_left (by rw [dsaLower_def]; linarith :
          dsaLower K γ * r ^ (n % (τ + 1) + 1) - dsaLower K γ ≤ γ / 2)
          (by positivity : 0 ≤ 2 * β / γ)
        have hsimp : (2 * β / γ) * (γ / 2) = β := by have := hγ.ne'; field_simp
        linarith
      refine ⟨fun i ↦ by dsimp only; split_ifs <;> linarith, ?_⟩
      rw [sum_ite_zero_one_eq hK]; ring
    · exact ⟨fun i ↦ by dsimp only; split_ifs <;> linarith, sum_ite_val_eq (by omega) β⟩

/-- Valid cyclic shard-`0` adversarial strategy witnessing the `thm:dsa1` upper bound. -/
noncomputable def cyclicShardZeroAdv (K : ℕ) (hK : 2 ≤ K) (γ : ℝ) (hγ : 0 < γ)
    (β : ℝ) (hβ : 0 < β) (r : ℝ) (hr : 1 ≤ r) (τ : ℕ)
    (hτ : dsaLower K γ * r ^ τ ≤ dsaUpper K γ) : AdvStrategy K β where
  choose t _ _ := cyclicShardZeroStep K γ β r τ t
  valid t _ _ := isAdvAlloc_cyclicShardZeroStep hK hγ hβ hr hτ t

@[simp]
theorem cyclicShardZeroAdv_choose (K : ℕ) (hK : 2 ≤ K) (γ : ℝ) (hγ : 0 < γ)
    (β : ℝ) (hβ : 0 < β) (r : ℝ) (hr : 1 ≤ r) (τ : ℕ)
    (hτ : dsaLower K γ * r ^ τ ≤ dsaUpper K γ)
    (t : ℕ) (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) (g : Fin K → ℝ) :
    (cyclicShardZeroAdv K hK γ hγ β hβ r hr τ hτ).choose t hist g =
      cyclicShardZeroStep K γ β r τ t := by unfold cyclicShardZeroAdv; rfl

private theorem cyclicShardZero_gameHonest_succ {K : ℕ} (hK : 2 ≤ K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) {r : ℝ} (hr : 1 ≤ r) {τ : ℕ}
    (hτ : dsaLower K γ * r ^ τ ≤ dsaUpper K γ) (n : ℕ) :
    let f := simpleDSAPolicy K (by omega) γ hγ.le β hβ
    let a := cyclicShardZeroAdv K hK γ hγ β hβ r hr τ hτ
    gameHonest f a (n + 1) ⟨0, by omega⟩ = dsaLower K γ * r ^ (n % (τ + 1)) := by
  intro f a; let i0 : Fin K := ⟨0, by omega⟩
  have hadv : ∀ t, gameAdv f a t i0 = cyclicShardZeroStep K γ β r τ t i0 := fun t ↦ by
    rw [gameAdv_eq, cyclicShardZeroAdv_choose]
  have hγ0 := hγ.ne'; have hβ0 := hβ.ne'
  cases n with
  | zero =>
    rw [simpleDSA_gameHonest_succ, hadv 0, cyclicShardZeroStep_def]; simp [i0, dsaLower_def]
  | succ m =>
    rw [simpleDSA_gameHonest_succ, hadv (m + 1), cyclicShardZeroStep_def]; dsimp only
    by_cases hk : m % (τ + 1) < τ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]; simp only [i0, ite_true]
      have hmod : (m + 1) % (τ + 1) = m % (τ + 1) + 1 := by
        rw [← Nat.mod_add_mod]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, ← dsaLower_def]; field_simp; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      simp only [i0, Nat.zero_ne_add_one, ite_false, mul_zero, zero_add]
      have hmeq : m % (τ + 1) = τ := by have := Nat.mod_lt m (by omega : 0 < τ + 1); omega
      rw [show (m + 1) % (τ + 1) = 0 by rw [← Nat.mod_add_mod, hmeq, Nat.mod_self], pow_zero,
        mul_one, dsaLower_def]

private theorem cyclicShardZero_honestFrac_lt {K : ℕ} (hK : 2 ≤ K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) {r : ℝ} (hr : 1 ≤ r) {τ : ℕ}
    (hτ : dsaLower K γ * r ^ τ ≤ dsaUpper K γ) {n : ℕ} (hn : n % (τ + 1) < τ) :
    let f := simpleDSAPolicy K (by omega) γ hγ.le β hβ
    let a := cyclicShardZeroAdv K hK γ hγ β hβ r hr τ hτ
    honestFrac (gameHonest f a (n + 1)) (gameAdv f a (n + 1)) ⟨0, by omega⟩ ≤
      1 / (1 + (2 * β / γ) * (r - 1)) := by
  intro f a; let i0 : Fin K := ⟨0, by omega⟩
  have hg_eq := cyclicShardZero_gameHonest_succ hK hγ hβ hr hτ n
  have ha_eq : gameAdv f a (n + 1) i0 =
      (2 * β / γ) * (dsaLower K γ * r ^ (n % (τ + 1) + 1) - dsaLower K γ) := by
    rw [gameAdv_eq, cyclicShardZeroAdv_choose, cyclicShardZeroStep_def]
    dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]; simp [i0]
  have hl := dsaLower_pos (by omega : 0 < K) hγ
  have hpow : 1 ≤ r ^ (n % (τ + 1)) := one_le_pow₀ hr
  have hg_pos : 0 < gameHonest f a (n + 1) i0 := hg_eq ▸ mul_pos hl (by positivity)
  have hdiff_ge : (r - 1) * gameHonest f a (n + 1) i0 ≤
      dsaLower K γ * r ^ (n % (τ + 1) + 1) - dsaLower K γ := by
    rw [hg_eq, pow_succ']
    linarith [show dsaLower K γ ≤ dsaLower K γ * r ^ (n % (τ + 1)) by
      simpa using mul_le_mul_of_nonneg_left hpow hl.le]
  have ha_ge : ((2 * β / γ) * (r - 1)) * gameHonest f a (n + 1) i0 ≤ gameAdv f a (n + 1) i0 := by
    rw [ha_eq, mul_assoc]; exact mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
  have hB0 : 0 ≤ ((2 * β / γ) * (r - 1)) * gameHonest f a (n + 1) i0 := by
    have : 0 ≤ r - 1 := sub_nonneg.mpr hr; positivity
  rw [honestFrac_apply]
  refine (honestFrac_antitone_right hg_pos.le hB0 ha_ge).trans_eq ?_
  have hg0 := hg_pos.ne'; have hden : 1 + (2 * β / γ) * (r - 1) ≠ 0 := by
    have : 0 ≤ r - 1 := sub_nonneg.mpr hr; positivity
  field_simp

private theorem card_range_filter_mod_eq (N τ : ℕ) :
    ((Finset.range N).filter (fun n ↦ n % (τ + 1) = τ)).card ≤ N / (τ + 1) + 1 := by
  refine (Finset.card_le_card_of_injOn (fun n ↦ n / (τ + 1)) (fun n hn ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp
      (Finset.mem_filter.mp hn).1).le))) fun a ha b hb hab ↦ ?_).trans_eq (Finset.card_range _)
  have ha' : a % (τ + 1) = τ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
  have hb' : b % (τ + 1) = τ := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
  dsimp only at hab; rw [← Nat.div_add_mod a (τ + 1), ← Nat.div_add_mod b (τ + 1), hab, ha', hb']

/-- Finite-horizon upper bound for `simpleDSAPolicy` against `cyclicShardZeroAdv`, fixing
the proof discrepancy in `proofs.tex:41, 49`. -/
theorem simpleDSA_upper_bound_finite {K : ℕ} (hK : 2 ≤ K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) {r : ℝ} (hr : 1 ≤ r) {τ : ℕ}
    (hτ : dsaLower K γ * r ^ τ ≤ dsaUpper K γ) {T : ℕ} (hT : 0 < T) :
    policyWorstCaseValue (by omega) β (simpleDSAPolicy K (by omega) γ hγ.le β hβ) T ≤
      1 / (1 + (2 * β / γ) * (r - 1)) + 1 / ((τ : ℝ) + 1) + 2 / (T : ℝ) := by
  let f := simpleDSAPolicy K (by omega) γ hγ.le β hβ
  let a := cyclicShardZeroAdv K hK γ hγ β hβ r hr τ hτ
  let i0 : Fin K := ⟨0, by omega⟩; let α := 1 / (1 + (2 * β / γ) * (r - 1))
  have hα0 : 0 ≤ α := by have : 0 ≤ r - 1 := sub_nonneg.mpr hr; positivity
  refine ((policyWorstCaseValue_le_game (by omega) f a T).trans
    (worstAvgFrac_le (by omega) (gameAvgFrac f a T) i0)).trans ?_
  rw [gameAvgFrac_apply, avgHonestFrac_apply, div_le_iff₀ (Nat.cast_pos.mpr hT)]
  have hsum_split : ∑ t ∈ Finset.range T, honestFrac (gameHonest f a t) (gameAdv f a t) i0 =
      honestFrac (gameHonest f a 0) (gameAdv f a 0) i0 + ∑ n ∈ Finset.range (T - 1),
        honestFrac (gameHonest f a (n + 1)) (gameAdv f a (n + 1)) i0 := by
    conv_lhs => rw [show T = 1 + (T - 1) by omega, Finset.sum_range_add]
    simp [add_comm]
  have h0_le := honestFrac_le_one ((gameHonest_valid f a 0).nonneg i0)
    ((gameAdv_valid f a 0).nonneg i0)
  have hstep_le : ∀ n : ℕ, honestFrac (gameHonest f a (n + 1)) (gameAdv f a (n + 1)) i0 ≤
      α + if n % (τ + 1) = τ then (1 : ℝ) else 0 := fun n ↦ by
    by_cases hlt : n % (τ + 1) < τ
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      simpa [α, add_zero] using cyclicShardZero_honestFrac_lt hK hγ hβ hr hτ hlt
    · have heq : n % (τ + 1) = τ := by have := Nat.mod_lt n (by omega : 0 < τ + 1); omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
      linarith [honestFrac_le_one ((gameHonest_valid f a (n + 1)).nonneg i0)
        ((gameAdv_valid f a (n + 1)).nonneg i0)]
  have hsum_step : ∑ n ∈ Finset.range (T - 1),
      honestFrac (gameHonest f a (n + 1)) (gameAdv f a (n + 1)) i0 ≤ ((T - 1 : ℕ) : ℝ) * α +
        (((Finset.range (T - 1)).filter (fun n ↦ n % (τ + 1) = τ)).card : ℝ) :=
    (Finset.sum_le_sum fun n _ ↦ hstep_le n).trans_eq (by simp [Finset.sum_add_distrib])
  have h1 : (((Finset.range (T - 1)).filter (fun n ↦ n % (τ + 1) = τ)).card : ℝ) ≤
      (((T - 1) / (τ + 1) : ℕ) : ℝ) + 1 := by
    exact_mod_cast card_range_filter_mod_eq (T - 1) τ
  have h2 : (((T - 1) / (τ + 1) : ℕ) : ℝ) ≤ (T : ℝ) / ((τ : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_mul_le_self (T - 1) (τ + 1)).trans (Nat.sub_le T 1)
  have hT1_le := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T 1 :
    ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ)) hα0
  have hTr0 : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have hτ0 : (τ : ℝ) + 1 ≠ 0 := by positivity
  rw [hsum_split, show (α + 1 / ((τ : ℝ) + 1) + 2 / (T : ℝ)) * (T : ℝ) =
    (T : ℝ) * α + (T : ℝ) / ((τ : ℝ) + 1) + 2 by field_simp]
  linarith

/-- Asymptotic `O(log log K / log K)` upper bound of `thm:dsa1` (`dynamicSA.tex:67`,
`proofs.tex:58-60`), proved directly without the flawed comparison in `proofs.tex:41, 49`. -/
theorem simpleDSA_upper_bound_asymptotic {γ : ℝ} (hγ : 0 < γ) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ (K : ℕ) (hK : 9 ≤ K), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      policyWorstCaseValue (by omega) β (simpleDSAPolicy K (by omega) γ hγ.le β hβ) T ≤
        C * (Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ)) := by
  have hlog2 := Real.log_pos one_lt_two
  refine ⟨γ / (β * Real.log 2) + 2, by positivity, fun K hK ↦ ?_⟩
  let r := Real.log (K : ℝ)
  have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hr2 : 2 < r := by
    have hKr : (9 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hlt := Real.log_lt_log (pow_pos (Real.exp_pos 1) 2)
      (by nlinarith [Real.exp_pos 1] : (Real.exp 1) ^ 2 < (K : ℝ))
    rw [Real.log_pow, Real.log_exp] at hlt; simpa [r] using hlt
  have hr1 := one_lt_two.trans hr2; have hlogr2 := Real.log_le_log zero_lt_two hr2.le
  have hlogr_pos := hlog2.trans_le hlogr2
  let τ := Nat.floor (Real.log ((K : ℝ) + 1) / Real.log r); have hKpos : 0 < K := by omega
  have hτ_bound : dsaLower K γ * r ^ τ ≤ dsaUpper K γ := by
    have hmul := (le_div_iff₀ hlogr_pos).mp (Nat.floor_le (div_nonneg (Real.log_nonneg
      (by linarith [show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hKpos] :
        (1 : ℝ) ≤ (K : ℝ) + 1)) hlogr_pos.le))
    rw [← Real.log_pow] at hmul
    have hpow := (Real.log_le_log_iff (pow_pos (zero_lt_one.trans hr1) τ)
      (by positivity)).mp hmul
    rw [← dsaUpper_div_dsaLower hKpos hγ] at hpow
    linarith [(le_div_iff₀ (dsaLower_pos hKpos hγ)).mp hpow]
  refine ⟨Nat.ceil (2 * r / Real.log r) + 1, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := by omega
  have hfin := simpleDSA_upper_bound_finite (by omega) hγ hβ hr1.le hτ_bound hTpos
  have hterm1 : 1 / (1 + (2 * β / γ) * (r - 1)) ≤
      (γ / (β * Real.log 2)) * (Real.log r / r) := by
    have hden1 : (β / γ) * r ≤ 1 + (2 * β / γ) * (r - 1) := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith : r / 2 ≤ r - 1)
        (by positivity : 0 ≤ 2 * β / γ)
      linarith [show (β / γ) * r = (2 * β / γ) * (r / 2) by ring]
    have hγ0 := hγ.ne'; have hβ0 := hβ.ne'; have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
    have hinv1 := (one_div_le_one_div_of_le (by positivity) hden1).trans_eq
      (by field_simp : 1 / ((β / γ) * r) = γ / (β * r))
    have hmul := mul_le_mul_of_nonneg_left ((one_le_div hlog2).mpr hlogr2)
      (by positivity : 0 ≤ γ / (β * r))
    exact hinv1.trans ((by simpa using hmul : γ / (β * r) ≤
      (γ / (β * r)) * (Real.log r / Real.log 2)).trans_eq (by ring))
  have hterm2 : 1 / ((τ : ℝ) + 1) ≤ Real.log r / r := by
    have hlt : r / Real.log r < (τ : ℝ) + 1 :=
      (div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by linarith)) hlogr_pos).trans
        (Nat.lt_floor_add_one _)
    simpa [one_div_div] using one_div_le_one_div_of_le (by positivity) hlt.le
  have hterm3 : 2 / (T : ℝ) ≤ Real.log r / r := by
    have hceil : 2 * r / Real.log r ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * r / Real.log r) ≤ T))
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hTpos) (by positivity)]
    linarith [(div_le_iff₀ hlogr_pos).mp hceil]
  dsimp [r] at hterm1 hterm2 hterm3 ⊢
  linarith [show (γ / (β * Real.log 2) + 2) * (Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ)) =
    (γ / (β * Real.log 2)) * (Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ)) +
      Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) +
      Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) by ring]

/-! ### Case-1 discrepancy witnesses (`proofs.tex:41, 49`) and non-vacuity -/

/-- Counterexample witnessing that the comparison inequality in `proofs.tex:41` fails when
`γ > 3β`: at `K = 3, γ = 9/10, β = 1/10, aPrev = ![0, 1/10, 0], aCurr = ![1/10, 0, 0]`,
the left-hand side equals `9/20` while the right-hand side equals `5/20`. -/
theorem erratum_dsa1_comparison_false :
    ∃ (K : ℕ) (hK : 2 ≤ K) (γ β : ℝ) (aPrev aCurr : Fin K → ℝ),
      0 < γ ∧ 0 < β ∧ γ + β = 1 ∧ IsAdvAlloc K β aPrev ∧ IsAdvAlloc K β aCurr ∧
      ((γ / (2 * β)) * aPrev ⟨0, by omega⟩ + γ / (2 * (K : ℝ))) + aCurr ⟨0, by omega⟩ <
        (γ / (6 * β)) * aPrev ⟨0, by omega⟩ + γ / (6 * (K : ℝ)) +
          (γ * aCurr ⟨0, by omega⟩) / (3 * β) + γ / (3 * (K : ℝ)) := by
  refine ⟨3, by decide, 9 / 10, 1 / 10, fun i ↦ if i.1 = 1 then 1 / 10 else 0,
    fun i ↦ if i.1 = 0 then 1 / 10 else 0, by norm_num, by norm_num, by norm_num,
    ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩,
    ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩, by norm_num⟩ <;>
    simp [Fin.sum_univ_three]

/-- Witness that `b_t = 0` in the cyclic sequence of `proofs.tex:49` cannot occur whenever
`γ > 0`: every shard's honest allocation under `simpleDSAPolicy` is bounded below by
`dsaLower K γ > 0`. -/
theorem erratum_dsa1_reset_zero_false {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ : 0 < β) (a : AdvStrategy K β) (t : ℕ) (i : Fin K) :
    0 < dsaLower K γ ∧
      dsaLower K γ ≤ gameHonest (simpleDSAPolicy K hK γ hγ.le β hβ) a t i ∧
      gameHonest (simpleDSAPolicy K hK γ hγ.le β hβ) a t i ≠ 0 := by
  have hpos := dsaLower_pos hK hγ
  have hle := simpleDSA_dsaLower_le_gameHonest hK hγ.le hβ a t i
  exact ⟨hpos, hle, (hpos.trans_le hle).ne'⟩

/-- Non-vacuity witness for the simple DSA policy and its finite-horizon lower/upper bounds at
`(K = 3, γ = 1/2, β = 1/2)`. -/
theorem simpleDSA_nonempty :
    ∃ (K T : ℕ) (hK : 0 < K) (γ β : ℝ) (f : HonestPolicy K γ) (a : AdvStrategy K β),
      2 ≤ K ∧ 0 < γ ∧ 0 < β ∧ γ + β = 1 ∧ 0 < T ∧
      0 < policyWorstCaseValue hK β f T ∧
      policyWorstCaseValue hK β f T ≤ gameAvgFrac f a T ⟨0, hK⟩ ∧
      policyWorstCaseValue hK β f T < 1 := by
  let f := simpleDSAPolicy 3 (by decide) (1 / 2) (by norm_num) (1 / 2) (by norm_num)
  have hτ : dsaLower 3 (1 / 2) * (3 / 2 : ℝ) ^ 2 ≤ dsaUpper 3 (1 / 2) := by
    rw [dsaLower_def, dsaUpper_def]; norm_num
  let a := cyclicShardZeroAdv 3 (by decide) (1 / 2) (by norm_num) (1 / 2) (by norm_num)
    (3 / 2) (by norm_num) 2 hτ
  let T := 25 * dsaGoodBlockLen 3 (3 / 2); have hM := dsaGoodBlockLen_pos 3 (3 / 2)
  have hTpos : 0 < T := by omega
  have hlow := simpleDSA_lower_bound_half (by decide : 0 < 3) (T := T) le_rfl
  have hup := simpleDSA_upper_bound_finite (by decide : 2 ≤ 3) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) ≤ 3 / 2) hτ hTpos
  have hlow_pos : 0 < (0.14 : ℝ) / (Real.log (3 * (3 : ℝ)) / Real.log 2) :=
    div_pos (by norm_num) (div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two))
  have h2T : 2 / (T : ℝ) ≤ 2 / 25 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 25 ≤ T))
  have hup_lt1 : 1 / (1 + (2 * (1 / 2 : ℝ) / (1 / 2 : ℝ)) * (3 / 2 - 1)) +
      1 / ((2 : ℝ) + 1) + 2 / (T : ℝ) < 1 := by linarith
  refine ⟨3, T, by decide, 1 / 2, 1 / 2, f, a, by decide, by norm_num, by norm_num, by norm_num,
    hTpos, hlow_pos.trans_le hlow, (policyWorstCaseValue_le_game (by decide) f a T).trans
      (worstAvgFrac_le (by decide) (gameAvgFrac f a T) ⟨0, by decide⟩), hup.trans_lt hup_lt1⟩

end Papers.arxiv_2005_09610
